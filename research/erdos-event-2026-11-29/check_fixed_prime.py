"""Replay exact fixed-prime counts using only the Python standard library."""

from math import comb, factorial, prod


def valuation(n, p):
    assert n > 0
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def carries(n, p):
    count = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = (2 * digit + carry) // p
        count += carry
    return count


def counts_from_fraction(p, k, length):
    if p == 2:
        assert k == 0
        numerator, denominator = {3: 1}, [1, -2, 0, 1]
    else:
        assert p > 2 * k
        h = (p - 1) // 2
        numerator = {2: (k+1)*h, 3: 2*(k+1)*h}
        denominator = [1, -1-h, h-p, p]
    coefficients = []
    for n in range(length + 1):
        terms = (denominator[j] * coefficients[n-j]
                 for j in range(1, min(n+1, len(denominator))))
        coefficients.append(numerator.get(n, 0) - sum(terms))
    return coefficients


def replay(p, max_n):
    lengths = []
    cutoff = 1
    while cutoff <= max_n:
        lengths.append(cutoff)
        cutoff *= p
    largest = lengths[-1]
    central = [valuation(comb(2*n, n), p) for n in range(largest)]
    assert all(v == carries(n, p) for n, v in enumerate(central))
    for k in range(1 if p == 2 else (p+1)//2):
        failures = [n for n in range(k+1, largest)
                    if central[n] < valuation(prod(range(n-k, n+1)), p)]
        counted = [sum(n < cutoff for n in failures) for cutoff in lengths]
        assert counted == counts_from_fraction(p, k, len(lengths)-1), (p, k, counted)
        if p == 3 and k == 1:
            assert [n for n in failures if n < 27] == [3, 4, 9, 10, 12, 13, 18, 19]
        print(f"p={p:2d}, k={k}: {counted}")


def check_residue_bijection(p, k, L):
    d = 1
    while p**d <= 2*k:
        d += 1
    assert L > d
    for i in range(k+1):
        beta = valuation(factorial(i) * factorial(k-i), p)
        shift = d + beta - carries(i, p)
        for m in range(1, p**(L-d)):
            n, image = i+p**d*m, p**shift*m
            failing = carries(n, p) < valuation(prod(range(n-k, n+1)), p)
            image_fails = carries(image, p) < valuation(image, p)
            assert failing == image_fails


if __name__ == "__main__":
    for prime in (2, 3, 5, 7, 11, 13, 17):
        replay(prime, 2500)
    for p, k, digits in ((2, 7, 10), (3, 8, 7), (5, 14, 5), (7, 9, 4)):
        check_residue_bijection(p, k, digits)
    print("All comparisons passed.")
