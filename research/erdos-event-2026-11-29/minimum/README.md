# Exhaustive search for the first seven-row aligned witness

Let $D=210^7=18010885410000000$ and $n=Dt-1$. The alignment imposes $p^7\mid n+1$ for $p=2,3,5,7$. This program searches all integers $1\le t\le 2411358$, inclusive. The only witness in that interval is $t=2411358$, giving $n=43430692620486779999999$. This establishes the least parameter under the alignment.

## Reproduce

Requirements are GNU coreutils `factor`, Python 3.9 or later, a GNU-compatible C++17 compiler with unsigned 128-bit integers, and GMP development headers and library on a 64-bit system. Python's assertions must be enabled.

```sh
g++ -std=c++17 -O3 progression_sieve.cpp -lgmp -o progression_sieve
./progression_sieve 1 2411358 > remaining.txt
python3 verify_remaining.py < remaining.txt
```

Expected output:

```text
2411358 43430692620486779999999
```

## Why the search is exhaustive

For each $p=2,3,5,7$, the lowest seven base-$p$ digits of $n$ equal $p-1$, so doubling $n$ creates at least seven carries. For each $j=1,\ldots,7$, $v_p(Dt-j)=v_p(j)$, since $v_p(j)<7$. The total demand at these four primes is $v_p(7!)=4,2,1,1$, respectively. Thus all small-prime tests pass for every parameter.

Any $p>7$ divides at most one of the seven terms $Dt-j$. For that term, every occurrence of $p$ is paid precisely when its multiplicity does not exceed the number of carries when $n+n$ is added in base $p$, by Kummer's theorem. The C++ sieve finds every multiple of each prime $7<p\le750000$ by solving $t\equiv jD^{-1}\pmod p$. It strips the entire power and checks this exact inequality. Each surviving residual at most $750000^2$ is 1 or a prime. Larger primes are identified by the twelve-base strong probable-prime test within its proven deterministic range. A probable-prime prefilter can only defer an extra residual to the next stage. Each remaining composite residual is emitted explicitly.

The Python pass independently verifies the returned prime factorizations of those residuals by multiplication and the deterministic primality test. It compares every required exponent against $v_p((2n)!)-2v_p(n!)$, using Legendre's formula. A parameter is discarded only after exhibiting an insufficient prime valuation. Unseen prime factors cannot occur because the product reconstruction includes the entire residual. The two phases together visit all seven terms for every surviving parameter.

The first twelve prime bases are $2,3,5,7,11,13,17,19,23,29,31,37$. Every number tested is below 318665857834031151167461, the smallest strong pseudoprime to all twelve bases. See J. Sorenson and J. Webster, “Strong pseudoprimes to twelve prime bases,” *Mathematics of Computation* 86 (2017), 985–1003, [doi:10.1090/mcom/3134](https://doi.org/10.1090/mcom/3134).
