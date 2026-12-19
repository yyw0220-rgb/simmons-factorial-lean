#!/usr/bin/env python3
"""Lean 4.34.1 원본 검증 및 재빌드. README.md 참조. Python 3.10 이상."""
import argparse, hashlib, json, os, re, shutil, subprocess, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

BASE = Path(__file__).resolve().parent
PINS = json.loads((BASE/'pins.json').read_text(encoding='utf-8'))
IMPORT = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z0-9._]+)', re.M)

def require(ok, what):
    if not ok:
        raise RuntimeError(what)

def check(file, digest):
    require(file.is_file(), f'파일 없음 {file}')
    require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f'해시 불일치 {file}')

def check_axioms(log):
    # 최종 정리의 공리 목록을 각각 검사한다. 비표준 의존성은 19개 native_decide뿐이다.
    for name in ['extended','original','no_high_power','non_integral_ratio','bounds']:
        query = r"'Simmons\." + name + r"' depends on axioms:\s*\[([^\]]+)\]"
        m = re.search(query, log)
        require(m is not None, '공리 출력 누락 '+name)
        deps = {t.strip() for t in m.group(1).split(',')}
        std = {'propext','Classical.choice','Quot.sound'}
        expected = {f'part{i:02d}' for i in range(18)} | {'primLoop_verified'}
        require(std <= deps, '표준 공리 확인 실패 '+name)
        native = deps - std
        require(len(native)==19 and
                {x.split('._native.native_decide.ax_')[0].split('.')[-1]
                 for x in native if '._native.native_decide.ax_' in x}==expected,
                '예상 밖의 공리 '+name+' '+str(native))

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--oai', type=Path, required=True, help='openai/math의 lean 디렉터리')
    cli.add_argument('--brocard', type=Path, required=True, help='Tariolle 저장소의 lean 디렉터리')
    cli.add_argument('--mathlib', type=Path, required=True, help='빌드 또는 캐시가 갖춰진 mathlib4')
    cli.add_argument('--out', type=Path, default=Path('replay-out'), help='새로 만들 빌드 경로')
    cli.add_argument('--jobs', type=int, default=2)
    cli.add_argument('--check', action='store_true', help='입력, 의존관계, 버전, 캐시만 검사')
    a=cli.parse_args()
    require(a.jobs>=1,'--jobs는 양수여야 합니다.')
    lib=a.mathlib.resolve()
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    print(version,flush=True)
    require('4.34.1' in version and PINS['commits']['lean'] in version,'Lean 빌드 버전을 확인하세요.')
    for key,sha in PINS['mathlib'].items():
        check(lib/key,sha)
    if (lib/'.git').exists():
        tag=subprocess.check_output(['git','-C',str(lib),'rev-parse','HEAD'],text=True).strip()
        require(tag==PINS['commits']['mathlib'], 'mathlib 커밋 불일치')
    files={}
    for name,digest in {**PINS['upstream'],**PINS['sources']}.items():
        folder=BASE if name in PINS['sources'] else a.oai if name.startswith('OAI.') else a.brocard
        path=folder/(name.replace('.','/')+'.lean')
        check(path,digest)
        files[name]=path.resolve()
    deps={m:set(IMPORT.findall(f.read_text(encoding='utf-8'))) for m,f in files.items()}
    foreign=set().union(*deps.values())-set(files)
    require(all(i.startswith(('Mathlib.','Lean.')) for i in foreign), '미확인 외부 모듈')
    required={m for m in foreign if m.startswith('Mathlib.')}
    require(required==set((BASE/'mathlib-roots.txt').read_text().split()), 'mathlib 목록 불일치')
    for m in required:
        f=lib/'.lake/build/lib/lean'/(m.replace('.','/')+'.olean')
        require(f.is_file(),f'mathlib 캐시 없음 {f}')
    dag={m:ds & set(files) for m,ds in deps.items()}
    plan=[]
    def visit(m, stack):
        require(m not in stack,'순환 의존관계 '+m)
        if m not in plan:
            for d in sorted(dag[m]):visit(d,stack|{m})
            plan.append(m)
    visit('Audit',set())
    require(set(plan)==set(files),'불필요한 파일 또는 누락된 모듈')
    print(f"입력 검사 성공. 외부 {len(PINS['upstream'])}, 자체 {len(PINS['sources'])}, mathlib 직접 import {len(required)}",flush=True)
    if a.check:return
    out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    (out/'logs').mkdir()
    for m,f in files.items():
        file=out/(m.replace('.','/')+'.lean')
        file.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(f,file)
    env=os.environ.copy()
    paths=[lib]+sorted(f for f in (lib/'.lake/packages').iterdir() if f.is_dir())
    env['LEAN_PATH']=os.pathsep.join([str(out)]+[str(p/'.lake/build/lib/lean') for p in paths])
    env['LEAN_SRC_PATH']=os.pathsep.join(map(str,[out]+paths))
    env['LEAN_NUM_THREADS']='2'
    def build(m):
        stem=m.replace('.','/')
        external=m in PINS['upstream']
        opts=['-j2','-DautoImplicit=false'] if external else ['-j1']
        cmd=['lean',*opts,'-s65536','-o',stem+'.olean',stem+'.lean']
        p=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (out/'logs'/(m+'.log')).write_text(p.stdout,encoding='utf-8')
        require(p.returncode==0 and 'sorryAx' not in p.stdout and 'declaration uses ' + chr(39)+'sorry' not in p.stdout,
                f'컴파일 또는 검증 실패 {m}\n'+p.stdout[-1800:])
        if m=='Simmons':check_axioms(p.stdout)
    start=time.monotonic()
    pending=plan[:]
    active={}
    done=set()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while pending or active:
            for name in pending[:]:
                if len(active)>=a.jobs: break
                if dag[name]<=done:
                    active[pool.submit(build,name)]=name
                    pending.remove(name)
            require(active,'빌드 순서 오류')
            for future in wait(active,return_when=FIRST_COMPLETED)[0]:
                m=active.pop(future)
                future.result()
                done.add(m)
                print(f'{len(done)}/{len(plan)} {m} ({time.monotonic()-start:.1f}s)',flush=True)
    print('재빌드 완료. 최종 공리와 정리 문장은 logs/Simmons.log 및 logs/Audit.log에 있습니다.')

if __name__=='__main__':
    main()
