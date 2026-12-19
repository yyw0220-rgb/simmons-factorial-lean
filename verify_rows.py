#!/usr/bin/env python3
"""128 ≤ n < 32768에 대한 Simmons.row의 독립 정수 검산.

python verify_rows.py             # 전체 검산, gmpy2 필요
python verify_rows.py --jobs 4    # 같은 검산을 네 프로세스로 분할
python verify_rows.py --counts-only  # 지수별 건수만 산출, 거듭제곱 검산 생략

Lean의 피벗과 실행 결과는 읽지 않는다. GMP의 정수근을 사용한 뒤 각
부등식을 양쪽에서 검사한다. 여기서 다루는 구간 밖의 증명은 Lean에 있다.
"""

import argparse
import json
import math
from collections import Counter
from concurrent.futures import ProcessPoolExecutor


LO, HI = 128, 32768
CAP = 256


def prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


SMALL = [p for p in range(2, 44) if prime(p)]
TEST = [p for p in range(3, CAP) if p == 4 or prime(p)]


def vp_factorial(n, p):
    """르장드르 공식으로 v_p(n!)을 계산한다."""
    e = 0
    while n:
        n //= p
        e += n
    return e


def remaining(n):
    """각 소수의 조건이 처음 성립하는 정수 t부터 gcd와 최댓값을 갱신한다."""
    b = 1 + n * n.bit_length()
    penalty = (4 * b).bit_length()
    pending = []
    for p in SMALL:
        e = vp_factorial(n, p)
        w = e * (p.bit_length() - 1)
        if w > penalty:
            # t * (w - penalty) > b * max(1, (p-1)//2)
            first = b * max(1, (p - 1) // 2) // (w - penalty) + 1
            pending.append((first, e, w))
    pending.sort(reverse=True)
    g = weight = 0
    result = []
    for t in TEST + [CAP]:
        while pending and pending[-1][0] <= t:
            _, e, w = pending.pop()
            g = math.gcd(g, e)
            weight = max(weight, w)
        blocked = g > 0 and b * g < t * weight
        if not blocked:
            if t == CAP:
                raise ArithmeticError(f"blocked(n, 256) 실패, n={n}")
            result.append(t)
    return result


def check_interval(args):
    lo, hi, counts_only = args
    if not counts_only:
        import gmpy2 as gmp
        f = gmp.fac(lo - 1)
    histogram = Counter()
    square_checks = rad_checks = max_per_row = 0
    for n in range(lo, hi):
        targets = remaining(n)
        histogram.update(targets)
        max_per_row = max(max_per_row, len(targets))
        if counts_only:
            continue

        f *= n
        y = gmp.isqrt(f)
        if not (y * y <= f < (y + 1) ** 2 and y * y + y != f):
            raise ArithmeticError(f"squareTest 실패, n={n}")
        square_checks += 1

        # floor(log2 f) + 3 = bit_length(f) + 2.
        margin = gmp.mpz(1) << ((f.bit_length() + 2) // 2)
        lower, upper = f - margin, f + margin
        for p in targets:
            z, _ = gmp.iroot(f, p)
            if not (z ** p < lower and upper < (z + 1) ** p):
                raise ArithmeticError(f"radCheck 실패, n={n}, p={p}")
            rad_checks += 1
    return hi - lo, histogram, square_checks, rad_checks, max_per_row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="병렬 프로세스 수")
    parser.add_argument("--counts-only", action="store_true",
                        help="거듭제곱 검산 없이 소수 조건과 건수만 확인")
    opts = parser.parse_args()
    if opts.jobs < 1:
        parser.error("--jobs에는 양의 정수를 지정하세요.")
    if any(not any(k % p == 0 for p in TEST) for k in range(3, CAP)):
        raise ArithmeticError("검사 지수 목록이 불완전합니다.")
    if not opts.counts_only:
        import gmpy2 as gmp

    if opts.jobs == 1:
        results = [check_interval((LO, HI, opts.counts_only))]
    else:
        # 큰 n의 비용이 높으므로 여러 구간으로 나눠 큰 쪽부터 처리한다.
        parts = 8 * opts.jobs
        size = (HI - LO + parts - 1) // parts
        chunks = [(lo, min(lo + size, HI), opts.counts_only)
                  for lo in range(LO, HI, size)]
        with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
            results = list(pool.map(check_interval, reversed(chunks)))

    rows = squares = rad = maximum = 0
    hist = Counter()
    for length, partial_hist, sq, r, mx in results:
        rows += length
        hist.update(partial_hist)
        squares += sq
        rad += r
        maximum = max(maximum, mx)
    pairs = rows * len(TEST)
    required = sum(hist.values())
    blocked = pairs - required
    observed = (rows, len(TEST), pairs, blocked, required)
    expected = (32640, 54, 1762560, 1397794, 364766)
    if observed != expected:
        raise ArithmeticError(f"본문과 집계 불일치, 관측값 {observed}, 기댓값 {expected}")
    if not opts.counts_only and (squares, rad) != (rows, required):
        raise ArithmeticError("거듭제곱 검산 건수가 일치하지 않습니다.")

    print(json.dumps({
        "mode": "counts_only" if opts.counts_only else "full",
        "full_verification_passed": not opts.counts_only,
        "gmpy2_version": None if opts.counts_only else gmp.version(),
        "n_min": LO,
        "n_max": HI - 1,
        "rows": rows,
        "blocked_at_256": rows,
        "test_exponents": len(TEST),
        "exponent_pairs": pairs,
        "blocked_pairs": blocked,
        "radCheck_required": required,
        "radCheck_passed": rad,
        "squareTest_passed": squares,
        "power_checks_passed": squares + rad,
        "max_radCheck_per_row": maximum,
        "max_required_exponent": max(hist),
        "radCheck_required_by_exponent": {p: hist[p] for p in TEST},
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
