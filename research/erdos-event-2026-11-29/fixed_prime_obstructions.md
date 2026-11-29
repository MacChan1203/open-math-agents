# Counting the endpoints that fail at one prime in Erdős Problem 396

**Left to Solve event research note · MacChan1203 · 29 November 2026**

Write $B(n)=\binom{2n}{n}$, $D_k(n)=\prod_{i=0}^k(n-i)$, and let $v_p$ denote the exponent of a prime $p$. Define

$$
E_{p,k}(X)=\#\{n\in\mathbb N:k<n<X,\quad v_p(B(n))<v_p(D_k(n))\}.
$$

This note counts the failures caused by a specified prime. The full problem asks for an endpoint that passes the test at every prime simultaneously.

## Exact counts at prime-power cutoffs

For an odd prime $p>2k$, put $h=(p-1)/2$. As a formal power series,

$$
\boxed{\displaystyle
\sum_{L\ge0}E_{p,k}(p^L)z^L
=\frac{(k+1)h z^2(1+2z)}
 {(1-z)(1-hz-pz^2)}.}
\tag{1}
$$

For $p=2$ and $k=0$, the corresponding series is

$$
\sum_{L\ge0}E_{2,0}(2^L)z^L
=\frac{z^3}{(1-z)(1-z-z^2)}. \tag{2}
$$

For example, when $p=3,k=1$, the coefficients for $L=0,1,2,3,4,5$ are $0,0,2,8,20,50$. Thus exactly eight of the endpoints $1<n<27$ fail at the prime 3. The endpoints are 3, 4, 9, 10, 12, 13, 18 and 19.

### Proof of (1)

Let $c_p(m)=v_p(B(m))$. Kummer's theorem counts this as the number of outgoing carries when doubling $m$ in base $p$, including a carry out of the highest digit. A deficient endpoint must be divisible by $p$ after subtracting exactly one $i$ in $[0,k]$. Write $n=i+p^a m$, $a\ge1$, $p\nmid m$, $m\ge1$. The other rows contribute zero to $v_p(D_k(n))$. Since $2i<p$, doubling the bottom $a$ digits produces no carry. Thus the endpoint fails exactly when $a>c_p(m)$.

For each $i$, the cutoff $n<p^L$ is equivalent to $m<p^{L-a}$, because $0\le i<p^a$. Conversely, all such pairs with $m\ge1$ produce $n>k$. The factor $k+1$ counts the disjoint choices of $i$.

Let $P_t(x)$ be the sum of $x^{c_p(m)}$ over $1\le m<p^t$ with $p\nmid m$. Write $m$ with exactly $t$ digits by padding with leading zeros. Columns of the following matrix give the outgoing carry, rows the incoming carry. A transition with an outgoing carry has weight $x$. Counting the possible digits $0,\ldots,2h$ gives
$$
M(x)=\begin{pmatrix}h+1&hx\\h&(h+1)x\end{pmatrix}.
$$
The units digit excludes zero, giving the initial row $h(1,x)$. Consequently $P_t(x)=h(1,x)M(x)^{t-1}\binom{1}{1}$ for $t\ge1$. For any digit string with $c$ carries, the sum over valuation depths $a>c$ contributes $z^{c+1}/(1-z)$. With $L=t+a$ the single-row series is
$$
\frac{z}{1-z}\sum_{t\ge1}z^tP_t(z)
=\frac{hz^2}{1-z}(1,z)(I-zM(z))^{-1}\binom{1}{1}.
$$
The determinant is $1-(h+1)z-(h+1)z^2+p z^3=(1-z)(1-hz-pz^2)$. Multiplying by the adjugate gives the numerator factor $1+z-2z^2=(1-z)(1+2z)$. Substitution proves (1). For (2), the carry count $c_2(m)$ is the number of one-bits of $m$. An odd $m$ has $P_t(x)=x(1+x)^{t-1}$. Summing the same geometric series gives (2).

## The exponent at any fixed width

For every fixed $k\ge0$ and **every prime $p$**,
$$
E_{p,k}(X)=\Theta_{p,k}(X^{\alpha_p})\quad(X\longrightarrow\infty),
\qquad \alpha_p=\frac{\log\lambda_p}{\log p},
$$
where
$$
\lambda_2=\frac{1+\sqrt5}{2},\qquad
\lambda_p=\frac{h+\sqrt{h^2+4p}}2\quad(p\text{ odd}).
$$
In particular $0<\alpha_p<1$. The exponent remains the same when the window is widened by any fixed number of factors. For a nonempty fixed finite set of primes, the union of their failure sets has order $X^{\max_p\alpha_p}$. This last assertion just uses the maximum of the individual counts and their sum.

More precisely, at prime-power cutoffs the **leading factor** is explicit. Put $\beta_i=v_p(i!(k-i)!)$ and $\delta_i=\beta_i-c_p(i)$, using $c_p(0)=0$. Then
$$
\lim_{L\to\infty}\frac{E_{p,k}(p^L)}{E_{p,0}(p^L)}
=\sum_{i=0}^k\lambda_p^{\delta_i}.
$$
For $p>2k$ all the shifts are zero, in agreement with (1). For $p=2,k=1$ the limit is $1+\lambda_2^{-1}=\lambda_2$.

### Proof

For $k=0$, (1) and (2) each have a simple positive dominant pole at $1/\lambda_p$ with positive numerator. The other characteristic root has smaller modulus than $\lambda_p$, and $1<\lambda_p<p$. Partial fractions give $E_{p,0}(p^L)\sim A_p\lambda_p^L$ for some $A_p>0$.

Choose $d\ge1$ so that $p^d>2k$, and consider $L>d$. The classes $n\equiv i\bmod p^d$ with $0\le i\le k$ are disjoint. In class $i$, write $n=i+p^d m$ with $1\le m<p^{L-d}$. For $j\ne i$, the valuation of $n-j$ equals that of $|i-j|$. The whole demand is $d+v_p(m)+\beta_i$. Doubling $i$ has no outgoing carry into the upper block, so $c_p(n)=c_p(i)+c_p(m)$. Let $A_i=d+\delta_i$. Since the highest of the bottom $d$ positions sends no carry, $c_p(i)\le d-1$, hence $A_i\ge1$. Deficiency is equivalent to $c_p(m)<A_i+v_p(m)$.

The map $m\mapsto p^{A_i}m$ is now a bijection from the failures in class $i$ to the single-row failures below $p^{L+\delta_i}$ that are divisible by $p^{A_i}$. Any single-row failure omitted by that divisibility condition has fewer than $A_i$ carries. Outside the listed residue classes, each $v_p(n-j)<d$, so any failure there also has a bounded number of carries, at most $(k+1)d$.

For fixed $B$, the number of length-$L$ strings with at most $B$ carries is $O_{p,B}((1+L)^B(h+1)^L)$ for odd $p$. Choose the carry positions; for each resulting sequence of incoming and outgoing states, every digit has at most $h+1$ choices. For $p=2$ the count is $O_B((1+L)^B)$ by choosing the one-bits. These errors, also at fixed shifts of $L$, are $o(\lambda_p^L)$: the odd-prime characteristic polynomial evaluated at $h+1$ is $-h<0$, and $\lambda_2>1$. Thus $E_{p,k}(p^L)=\sum_i E_{p,0}(p^{L+\delta_i})+o(\lambda_p^L)$. The asserted ratio follows. Squeezing between consecutive powers of $p$ gives the order at general $X$.

## Prior work and scope

Kummer's carry characterization underlies the calculation. Event notes #262750 and #265792 previously studied valuation blocks and carry-free endpoints. The unrestricted two-state carry chain and its bivariate generating function for odd primes also appear in S. M. Nazmuz Sakib's 2026 working paper. Here the units-digit restriction and the inequality between valuation depth and carry count select the subset counted by (1). The argument for the exponent compares windows to individual rows. Pomerance and Ford–Konyagin treat related density questions. These counts do not control the union over a prime range increasing with the cutoff.

* [Erdős problem 396](https://www.erdosproblems.com/396)
* [S. M. Nazmuz Sakib, *Carry–Run Theorem and Sakib Index for the Exact Distribution …* (2026 preprint)](https://doi.org/10.33774/coe-2026-1w9zm)
* [Carl Pomerance, *On numbers related to Catalan numbers*](https://math.dartmouth.edu/~carlp/catalan)
* [Kevin Ford and Sergei Konyagin, *Divisibility of the Central Binomial Coefficient*](https://par.nsf.gov/servlets/purl/10252034)
