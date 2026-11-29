"""Check the remaining rows emitted by progression_sieve; print each witness."""
import itertools
import subprocess
import sys
from collections import Counter
from functools import lru_cache
from math import prod

MODULUS = 210**7
PRIME_BOUND = 318665857834031151167461
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

@lru_cache(maxsize=100000)
def prime(n):
    if not 1 < n < PRIME_BOUND:
        raise ValueError(f"Primality argument outside bound: {n}")
    if n in BASES:
        return True
    if any(n % b == 0 for b in BASES):
        return False
    odd = n - 1
    twos = 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    for b in BASES:
        value = pow(b, odd, n)
        if value in (1, n - 1):
            continue
        for _ in range(twos - 1):
            value = value * value % n
            if value == n - 1:
                break
        else:
            return False
    return True

def factorial_valuation(n, p):
    value = 0
    while n:
        n //= p
        value += n
    return value

def factor_many(values):
    output = subprocess.run(["factor"], input="\n".join(map(str, values))+"\n",
                            text=True, capture_output=True, check=True).stdout.splitlines()
    assert len(output) == len(values)
    for value, line in zip(values, output):
        before, after = line.split(":")
        factors = [int(part) for part in after.split()]
        assert int(before) == value == prod(factors)
        assert all(prime(p) for p in factors)
        yield Counter(factors)

def scan(items):
    candidates = [(t, sorted(values, reverse=True)) for t, values in items]
    while candidates:
        for t, values in candidates:
            if not values:
                print(t, MODULUS*t-1)
        candidates = [(t, values) for t, values in candidates if values]
        if not candidates:
            break
        values = [parts[0] for _, parts in candidates]
        keep = []
        for (t, parts), counts in zip(candidates, factor_many(values)):
            n = MODULUS*t-1
            if all(e <= factorial_valuation(2*n,p) - 2*factorial_valuation(n,p)
                   for p,e in counts.items()):
                keep.append((t, parts[1:]))
        candidates = keep

def main():
    rows = (list(map(int, line.split())) for line in sys.stdin)
    while block := list(itertools.islice(rows, 300)):
        scan([(row[0], row[1:]) for row in block])

if __name__ == "__main__":
    main()
