#!/usr/bin/env python3
"""1 ≤ n < 128. Python 정수 이분법으로 직접 해 목록을 구한다.

x^k ≤ 2 n! 이므로 k의 범위가 유한하다. 각 k,r 및 부호에 대하여
x^k ± x^r는 x ≥ 2에서 엄밀히 증가한다. 아래에서는 거듭제곱의
양쪽 후보만 뽑는다. x^r < (x+1)^k - x^k 이고
x^r ≤ x^(k-1) < x^k-(x-1)^k 이므로 반드시 둘 중 하나이다.
차를 해당 밑으로 계속 나누어 순수 거듭제곱인지 검사한다.
"""
import json
def lower(f,k):
    a,b=1,1 << ((f.bit_length()+k-1)//k)
    while a+1 < b:
        mid=(a+b)//2
        if mid**k <= f:a=mid
        else:b=mid
    if not a**k<=f<(a+1)**k: raise ArithmeticError('근의 범위')
    return a

def compute():
    f=1
    count=0
    sols=[]
    for n in range(1,128):
        f*=n
        for k in range(2,(2*f).bit_length()):
            count+=1
            y=lower(f,k)
            for x,sign in [(y,1),(y+1,-1)]:
                if x<2:continue
                a=sign*(f-x**k)
                if a<=0:continue
                r=0
                while a%x==0:
                    a//=x
                    r+=1
                if a==1 and r>=1 and 2*r<=k:
                    if x**k+sign*x**r!=f: raise ArithmeticError('대입 오류')
                    sols.append([n,x,k,r,sign])
    expected=[[2,2,2,1,-1],[3,3,2,1,-1],[3,2,3,1,-1],[4,3,3,1,-1],
              [5,5,3,1,-1],[6,9,3,1,-1],[3,2,2,1,1],[5,2,7,3,-1],[6,3,6,2,-1]]
    if sorted(sols)!=sorted(expected): raise ArithmeticError(sols)
    return dict(passed=True,first_n=1,last_n=127,n_k_pairs=count,
                columns=['n','x','k','r','sign'],solutions=sorted(sols),
                original_count=sum(r==1 and sign==-1 for n,x,k,r,sign in sols))
if __name__=='__main__':print(json.dumps(compute(),indent=2))
