"""Verify a lower bound on the number of extra simple primes for the fixed
odd powerful core 3^7*139^2 in the Erdos 1052 event. Python standard library.
See the accompanying derivation for the integer bounds in search().
"""
from math import isqrt
from sys import argv

FORCED = (5, 19, 23, 137, 151, 547, 4831, 9661)
EXCLUDED = frozenset(FORCED) | {2, 3, 139}


def prime(n):
    return n >= 2 and (n == 2 or n % 2 == 1 and all(n % j for j in range(3, isqrt(n) + 1, 2)))


def prime_candidate(p):
    # Every prime > 2 passes. Retaining composites only enlarges this search.
    return p == 2 or p > 2 and p % 2 == 1 and pow(2, p-1, p) == 1


def candidates(low, high, factors):
    if high - low <= 12000:
        yield from range(low | 1, high + 1, 2)
        return
    divisors = [1]
    for q, e in factors.items():
        old = divisors.copy()
        for j in range(1, e + 1):
            power = q**j
            divisors.extend(x*power for x in old if 2*x*power <= high+1)
    for d in divisors:
        shift = 1 << max(1, ((low+d)//d - 1).bit_length())
        while shift*d <= high+1:
            yield shift*d - 1
            shift *= 2


def odd_part(n):
    return n // (n & -n)


def verify_start():
    assert all(prime(p) for p in EXCLUDED)
    leftover = (3**7 + 1) * (139**2 + 1)
    for p in (9661, 547, 4831, 151, 19, 5, 137, 23):
        assert leftover % p == 0
        leftover = leftover // p * (p + 1)
    assert leftover == 2**21 * 3**3
    assert (3**7 * 139**2) // 3**3 == 1565001


def verify_size(m):
    nodes = [0] * (m + 1)
    def search(remaining, last, M, v, factors):
        nodes[m - remaining] += 1
        gap = M - 2**v
        if gap <= 0:
            return
        if remaining == 0:
            assert gap != 1, "Candidate completion found"
            return
        if remaining == 1:
            # M' = 2^s M - M/d; the final gap must equal one.
            shift = 2
            while shift * gap - 1 <= M:
                q = shift * gap - 1
                if M % q == 0:
                    d = M // q
                    p = shift * d - 1
                    if p > last and p not in EXCLUDED and prime_candidate(p):
                        raise ValueError(f"Candidate completion ending in {p}")
                shift *= 2
            return
        scale = 2**remaining
        low = max(last + 1, 2**v // gap + 1)
        high = remaining * scale * M // (scale * gap - 1)
        for p in candidates(low, high, factors):
            d = odd_part(p + 1)
            if M % d == 0 and p not in EXCLUDED and prime_candidate(p):
                s = ((p + 1) // d).bit_length() - 1
                new_factors = factors.copy()
                divisor = d
                for q in factors:
                    while divisor % q == 0 and new_factors[q] > 0:
                        divisor //= q
                        new_factors[q] -= 1
                if divisor == 1:
                    new_factors[p] = 1
                    search(remaining - 1, p, M // d * p, v + s, new_factors)
    search(m, 2, 1565001, 20, {3:4, 139:2})
    return nodes


if __name__ == "__main__":
    verify_start()
    for m in range(int(argv[1]) + 1 if len(argv) > 1 else 17):
        print(m, sum(verify_size(m)), flush=True)
