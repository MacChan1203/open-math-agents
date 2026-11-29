"""Verify the aligned k=6 witness by exact trial division and Legendre sums."""
from collections import Counter
from math import isqrt, prod

ENDPOINT = 43_430_692_620_486_779_999_999
MULTIPLIER = 2_411_358
ROWS = [
    [4241, 117990599, 86792275961],
    [2, 101, 746719711, 287930565709],
    [3, 71, 24103, 48603791, 174050753],
    [2, 2, 11, 17, 5209, 40357, 259339, 1065011],
    [5, 100907, 383321, 224565400517],
    [2, 3, 167, 7723, 149341, 37580620279],
    [7, 23, 23, 31, 149273149, 2534542949],
]


def prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def carries(n, p):
    count = incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (2 * digit + incoming) // p
        count += incoming
    return count


if __name__ == "__main__":
    assert ENDPOINT + 1 == 210**7 * MULTIPLIER
    demand = Counter()
    for i, factors in enumerate(ROWS):
        assert prod(factors) == ENDPOINT - i
        demand.update(factors)
    print("prime demand available")
    for p, needed in sorted(demand.items()):
        assert prime(p), p
        available = factorial_valuation(2 * ENDPOINT, p) - 2*factorial_valuation(ENDPOINT, p)
        assert available == carries(ENDPOINT, p) and available >= needed, (p, needed, available)
        print(p, needed, available)
    print(f"Verified all seven factors and {len(demand)} distinct primes.")
