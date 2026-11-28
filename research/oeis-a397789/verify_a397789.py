"""Reproduce the bounded computation for OEIS A397789.

Needs Python 3.10+, SymPy, and pdftotext (Poppler). Run with:
    python3 verify_a397789.py /path/to/cache

Use the ten negative-k tables of M. Bennett and A. Ghadermarzi (2015):
https://personal.math.ubc.ca/~bennett/BeGa-data.html
The completeness of the point lists is the published result. This script
verifies each row, cross-checks the counts, and tests the prime-gap claim.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import quote

from sympy import isprime, prevprime

SOURCE = "https://personal.math.ubc.ca/~bennett/"
NEGATIVE_FILES = [
    "0-10^6.pdf", "10^6-2*10^6.pdf", "2*10^6-3*10^6.pdf",
    "3*10^6-4*10^6.pdf", "4*10^6-5*10^6.pdf", "5*10^6-6*10^6.pdf",
    "6*10^6-7*10^6.pdf", "7*10^6-8*10^6.pdf", "8*10^6-9*10^6.pdf",
    "9*10^6-10^7.pdf",
]
EXPECTED_HASHES = [
    "5ad1afe4b3f64fbebfc8939e297782392c0b04d544d51d2a50f97732b44ab903",
    "835829d38083550f3072c4f3eb4dac469e1ac45a104b18b475798aa78c1522ee",
    "d6e6b55efd94880266ecf029637f0a4a851b3b92f391e238fbee0f71d141869b",
    "3bbe72532eb392245934337bd9f06b4ea1a0fc68a3deb8010a889a068f21346b",
    "dff4d04f3522bb00490a112119e2f1e79ef70a346b218ee2200a8215e20bd642",
    "8d1253476a7fa9c3ed1b6039d4e9d94203bc2af35fe33b56a9bd8d7ea0fb579e",
    "f757392a2d51469e2cf99244ff2c6c3ba4ee1af4d94aea551dbe151b2993e0da",
    "ac6040e4144d5b51dca8b7c9cac48f87976dbda5978211f425e38d7054ffc257",
    "6f2b3c427adec1fe814406fa30360856eebb4db4ecc410cb21fc10ec613fc778",
    "c46be49768fb5cf49897695dc923e11665e24130a2fa806ef1266d7b20b11f1a",
]
# Table 2 of the paper, omitting the 9,165,396 curves with no points.
HISTOGRAM = {
    1: 167, 2: 729968, 3: 23, 4: 67639, 5: 10, 6: 23531, 7: 3,
    8: 7318, 9: 6, 10: 2912, 11: 4, 12: 1351, 14: 655, 16: 340,
    18: 238, 20: 160, 22: 107, 24: 71, 26: 37, 28: 20, 30: 15,
    32: 8, 34: 8, 36: 2, 38: 1, 40: 1, 42: 1, 44: 2, 46: 2,
    48: 1, 50: 2, 66: 1,
}
HEADER = re.compile(r"^\s*-(\d+)\s+(\d+)\s+(?=\[)", re.MULTILINE)
POINT = re.compile(r"\[\s*(-?\d+)\s*,\s*(-?\d+)\s*\]")
prime = lru_cache(maxsize=20000)(isprime)


def audit(cache):
    cache.mkdir(parents=True, exist_ok=True)
    histogram = Counter()
    prime_points = 0
    for idx, (name, digest) in enumerate(zip(NEGATIVE_FILES, EXPECTED_HASHES)):
        pdf = cache / f"{idx}.pdf"
        if not pdf.exists():
            subprocess.run(["curl", "-fLsS", "--retry", "2", SOURCE + quote(name),
                            "-o", str(pdf)], check=True)
        if sha256(pdf.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected source digest: {pdf}")
        data = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"],
                                       text=True).replace("\f", "\n")
        headers = list(HEADER.finditer(data))
        last_D = 10**6 * idx
        for j, header in enumerate(headers):
            D, count = map(int, header.groups())
            assert last_D < D <= 10**6 * (idx+1)
            last_D = D
            end = headers[j+1].start() if j+1 < len(headers) else len(data)
            points = [tuple(map(int, pair)) for pair in POINT.findall(data, header.end(), end)]
            assert len(points) == len(set(points)) == count
            histogram[count] += 1
            for q, midpoint in points:
                assert q**3 - midpoint**2 == D
                assert 0 < q < 2**64  # SymPy isprime is deterministic here.
                if midpoint < 0 or not prime(q):
                    continue
                prime_points += 1
                if midpoint <= 2:
                    continue  # Midpoint of a pair of distinct odd primes >= 4.
                assert midpoint < 2**64
                # A prime in [midpoint-sqrt(D), midpoint] rules out any
                # consecutive-prime interval centered here with h**2 > D.
                blocker = midpoint if prime(midpoint) else int(prevprime(midpoint))
                assert prime(blocker) and (midpoint - blocker)**2 <= D, (q, midpoint, D)
        print(f"Verified {idx+1} of 10 tables.", flush=True)
    assert dict(histogram) == HISTOGRAM
    assert prime_points == 154129
    # The only consecutive-prime pair with an even endpoint is (2,3).
    # It would require the integer 4*q**3 to lie strictly between 25 and 26.
    print(f"Nonempty curves: {sum(histogram.values()):,}")
    print(f"Signed integral points: {sum(k*v for k,v in histogram.items()):,}")
    print(f"Nonnegative midpoints with prime q: {prime_points:,}")
    print("No counterexample with D <= 10,000,000, or with prime gap <= 6,324.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without python -O so the verification assertions execute.")
    audit(Path(sys.argv[1]) if len(sys.argv) > 1 else Path("mordell_a397789_cache"))
