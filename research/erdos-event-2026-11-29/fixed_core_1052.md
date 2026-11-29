# An exact search for the fixed odd core 3⁷ · 139²

For Erdős problem 1052, event step `Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2`.

**Claim.** Suppose that a unitary perfect number has the form
`n = 2^a · 3^7 · 139^2 · ∏(p in S) p`, where $a≥5$ and $S$ consists of distinct primes different from 2, 3 and 139. Then $S$ has at least **25 primes**, and $a≥37$. The computation below excludes 0 through 16 primes beyond eight forced ones. It uses no restriction on $a$ modulo 6.

## Removing the forced primes

Write $\sigma^*$ for the sum of the unitary divisors. Its value on a prime power is $1+p^e$, and it is multiplicative on coprime factors. Thus $\sigma^*(n)=2n$ forces the prime factors 547 and 9661 from $3^7+1=4·547$ and $139^2+1=2·9661$. These primes occur simply, and the same equation forces each successive prime divisor of the shifted factors below.

| Prime | Factorization of the successor |
|---:|---|
| 9661 | 2 · 4831 |
| 4831 | 2⁵ · 151 |
| 151 | 2³ · 19 |
| 19 | 2² · 5 |
| 5 | 2 · 3 |
| 547 | 2² · 137 |
| 137 | 2 · 3 · 23 |
| 23 | 2³ · 3 |

Let $T$ be the eight primes in the table and $U=S∖T$. Direct cancellation gives
$$
\frac{(3^7+1)(139^2+1)}{3^7\,139^2}
\prod_{p\in T}\frac{p+1}{p}
=\frac{2^{21}}{3^4\,139^2}.
$$
Write $M_0=3^4·139^2=1,565,001$ and $v_0=20$. For $p∈U$ write $p+1=2^s d$ with $d$ odd. The powers of 2 and the odd parts in $\sigma^*(n)=2n$ give
$$
a=20+\sum_{p\in U}s,\qquad (2^a+1)\prod_{p\in U}d=M_0\prod_{p\in U}p.
$$

## A finite search for every specified number of primes

Process $U$ in increasing order. At any prefix let $M$ be the remaining denominator and $v$ its power-of-two parameter. Initially $(M,v)=(M_0,20)$. For the next prime $p$, every prime factor of $d=(p+1)/2^s$ is strictly smaller than $p$. No remaining prime in $U$ can supply it. The odd-part equation therefore forces $d∣M$, and the successor state is
$$
 (M',v')=(Mp/d, v+s).
$$
The final condition is $M=2^v+1$. The current product of odd abundancy factors is $2^{v+1}/M$. It is strictly less than 2 at every prefix of a solution because the final binary factor $1+2^{-a}$ is greater than one. Hence $E=M-2^v$ is a positive integer.

If $k≥1$ primes remain, the first of them satisfies
$$
 \frac{2^v}{E}<p\le \frac{k2^kM}{2^k E-1}.
$$
For the lower bound, apply the same strict inequality to the product after adding $p$. For the upper bound, $a≥v+k$, and every remaining prime contributes at most $1+1/p$. When $p>k$, Bernoulli's inequality gives $(1+1/p)^k≤p/(p-k)$, for example by applying $(1-x)^k≥1-kx$ with $x=1/(p+1)$. Substitute these bounds in
$2=(2^{v+1}/M)(1+2^{-a})∏(1+1/q)$ and rearrange. For $p≤k$ the upper bound holds directly because $2^kM>2^kE-1$. Increasing order and the interval give a finite search tree for each fixed $k$.

When just one prime remains, $M'-2^{v'}=2^s E-M/d=1$. Enumerate the powers $2^s≥2$ satisfying $2^s E-1≤M$. Each determines at most one $d=M/(2^s E-1)$, then one candidate $p=2^s d-1$. This avoids scanning wide intervals at the last level.

## Reproduction

Run `python3 verify_core139.py 16` using standard Python 3.8 or later. The left column of its output is $|U|$. The right column counts visited states before the final single-prime test. For $|U|=0,1,…,16$ the counts are

    1, 1, 1, 2, 4, 10, 13, 25, 76, 225, 691, 1991, 5480, 14777, 38981, 100248, 252141.

No state can finish. In wide intervals the code generates $2^s d-1$ from divisors of $M$. It uses Fermat's congruence to discard some composite candidates. Every genuine odd prime survives the congruence. The stored factor exponents generate all divisors along every genuine-prime path. False-positive composites may add search paths but cannot remove a genuine one.

The resulting lower bounds apply within this fixed-core family. The finiteness of all exponents for this family remains open.

The event target and its previous ten-prime lower bound are available at https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R8.H2.R1.H2/agent.txt and https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R8.H2.R1.lean .
