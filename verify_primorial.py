#!/usr/bin/env python3
"""SimPrim.lean의 primLoop 부등식을 파이썬 표준 라이브러리로 재검산한다.

python verify_primorial.py > verify_primorial.json

에라토스테네스의 체로 생성한 소수만 사용한다. 로그는 부동소수점으로
근사하지 않고 누적 곱의 이진 자릿수에서 1을 뺀 정숫값으로 계산한다.
"""

import json
from math import isqrt

START, STOP = 4096, 1_000_000


def eratosthenes(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0] = prime[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            first = p * p
            prime[first::p] = bytes(1 + (limit - first) // p)
    return prime


def verify():
    prime = eratosthenes(STOP)
    product = 1
    prime_count = checked = 0
    min_lower = min_upper = None
    lower_rows, upper_rows = [], []
    endpoints = []
    for n in range(1, STOP + 1):
        if prime[n]:
            product *= n
            prime_count += 1
        if n < START:
            continue
        log2 = product.bit_length() - 1
        lo = 1400 * n // 1000
        hi = 1442 * n // 1000
        if not lo <= log2 < hi:
            raise ArithmeticError(f"n={n}, {lo} <= {log2} < {hi} 실패")
        checked += 1
        dl, du = log2 - lo, hi - log2
        if min_lower is None or dl < min_lower:
            min_lower = dl
            lower_rows.clear()
        if min_upper is None or du < min_upper:
            min_upper = du
            upper_rows.clear()
        if dl == min_lower:
            lower_rows.append(n)
        if du == min_upper:
            upper_rows.append(n)
        if n in (START, STOP):
            endpoints.append({
                "n": n,
                "prime_count": prime_count,
                "primorial_bit_length": log2 + 1,
                "floor_log2": log2,
                "lower_exponent": lo,
                "upper_exponent": hi,
            })

    if checked != STOP - START + 1 or prime_count != prime.count(1):
        raise ArithmeticError("검사 구간 또는 소수의 개수 불일치")
    return {
        "passed": True,
        "n_min": START,
        "n_max": STOP,
        "rows_checked": checked,
        "inequalities_checked": 2 * checked,
        "prime_count": prime_count,
        "condition": "floor(1400*n/1000) <= floor(log2(primorial(n))) < floor(1442*n/1000)",
        "min_floor_log2_minus_lower_exponent": min_lower,
        "lower_minimum_at_n": lower_rows,
        "min_upper_exponent_minus_floor_log2": min_upper,
        "min_upper_exponent_minus_bit_length": min_upper - 1,
        "upper_minimum_at_n": upper_rows,
        "endpoints": endpoints,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, ensure_ascii=False))
