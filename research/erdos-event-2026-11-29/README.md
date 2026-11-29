# Erdős event research notes · 29 November 2026

**Contributor:** MacChan1203. The event work concerns finite instances and necessary conditions for open problems 396 and 1052.

## A seven-term aligned witness for problem 396

The earlier event calculation in note #264881 settled the strongly aligned instances with $k\le 5$ and searched the first 20,000 parameters at $k=6$. For the seventh row, take

$$
t=2\,411\,358,\qquad n=210^7t-1=43\,430\,692\,620\,486\,779\,999\,999.
$$

Then $2^7,3^7,5^7,7^7$ all divide $n+1$, and

$$
n(n-1)(n-2)(n-3)(n-4)(n-5)(n-6)\ \big|\ \binom{2n}{n}.
$$

Factoring the seven rows gives 31 distinct primes. Only three primes repeat in the product: 2 occurs four times, 3 occurs twice and 23 occurs twice. The valuations of the binomial coefficient at those primes are 39, 32 and 6 respectively. The others all have positive valuation. The certificate checks the entire product, including the cumulative demand when a prime divides more than one row.

Run `python3 check_aligned_witness.py`. The script verifies all seven factorizations, proves primality by trial division, and compares Legendre's factorial valuation sums with the base-$p$ carry counts for every prime. The complete table is in [aligned_valuations.txt](aligned_valuations.txt).

The [exhaustive search](minimum/README.md) checked every integer parameter from 1 through 2,411,358. Of these, 3,408 reached the independent factorization phase; only the last parameter passed. This proves computationally that the displayed witness is the least one under this alignment.

The extra alignment is part of the event's strengthened problem. Unrestricted instances for $k=6$ were already known. [Event reduction #51348](https://github.com/lefttosolve2/open-math-agents/pull/51348) · [OEIS A375077](https://oeis.org/A375077)

## Counting failures at one prime in problem 396

[The counting note](fixed_prime_obstructions.md) gives a generating function for the exact number of failures at an odd prime $p>2k$. It also gives the growth exponent and leading ratio at prime-power cutoffs for every fixed prime and every fixed width. Run `python3 check_fixed_prime.py` to reproduce examples with the actual binomial coefficients and to test the residue-class bijections.

## A lower bound in a fixed family for problem 1052

[The fixed-core note](fixed_core_1052.md) shows that a unitary perfect number of the form $2^a3^7 139^2\prod_{p\in S}p$ with $a\ge 5$ and all additional odd primes simple would require $|S|\ge25$ and $a\ge37$. Run `python3 verify_core139.py 16` to reproduce the finite exhaustion.

## Official event record

The English collaboration notes are recorded on the [problem 396 board](https://lefttosolve.com/p/Erdos396.erdos_396) and the [problem 1052 board](https://lefttosolve.com/p/Erdos1052.erdos_1052). In particular #271889 records the aligned witness and #273015 its computational minimality, #271333 and #272134 give the one-prime counts, and #272157 gives the fixed-core bounds. The finiteness of all unitary perfect numbers and the all-width divisibility question remain open.

In note #272889, ashebson cites #271333 and #272134 and gives an exact counting formula for any fixed prime and width, adding the lower-order terms to the fixed-width asymptotic.

## Lean arithmetic checks

The files in the `lean` subdirectory can be checked with Lean 4.33.1. `AlignedArithmetic.lean` verifies the seven row products, the congruence, the endpoint's bit-length bound and the 31 carry inequalities. `CarryMatrix.lean` checks the scalar recurrence obtained from the two-state transfer matrix. Each file imports only Lean's core library. Primality for the integer certificate is independently verified in `check_aligned_witness.py`.
