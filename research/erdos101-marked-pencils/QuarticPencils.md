# Four-point pencils on quartic graphs sampled in an arithmetic progression

**Event research note for Erdős Problem 101, step R1.H1.** A pencil at a marked point is the set of lines through that point. This note bounds its four-point lines for a quartic graph with arithmetically restricted abscissae. The general inverse-incidence step for arbitrary planar configurations remains open.

## A bound at each marked point

Let $S$ consist of $n$ distinct points on the graph of a real polynomial of degree four. Suppose their abscissae belong to an arithmetic progression of $M$ terms with nonzero common difference. Apply an invertible affine change of coordinates so that the abscissae belong to $\{0,\ldots,M-1\}$ and the graph polynomial is monic. Write it as
$$
f(X)=X^4+aX^3+bX^2+cX+e.
$$
For any marked abscissa $x$, let $L_x$ be the number of lines through $(x,f(x))$ containing four points of $S$. If $L_x>0$, then
$$
k_x=a^2-3b-ax-2x^2
$$
is a positive integer at most $3(M-1)^2$. With $d(k)$ the positive divisor count, we have
$$
L_x\le d(k_x).
$$

**Proof.** A vertical line contains at most one graph point. Subtracting a nonvertical line from $f$ changes only its linear and constant coefficients. On a four-point line, let $y,z,w$ be the other three abscissae in any chosen order. The four roots $x,y,z,w$ determine the monic quartic. Its cubic and quadratic coefficients give
$$
y+z+w=-a-x,\qquad yz+yw+zw=b+ax+x^2.
$$
Put $u=y-z$ and $v=w-z$. It follows that
$$
u^2-uv+v^2=(y+z+w)^2-3(yz+yw+zw)=k_x .
$$
The norm is positive since $y,z,w$ are distinct. The bounds on their abscissae give $|u|,|v|\le M-1$ and hence $k_x\le 3(M-1)^2$.

From $(u,v)$ we recover $3z=(-a-x)-u-v$, then $y=z+u$ and $w=z+v$. Each line therefore contributes six distinct ordered norm representations, and none is shared by two lines. For each positive integer $k$, the number of integer pairs with $u^2-uv+v^2=k$ is
$$
6\bigl(d_1(k)-d_2(k)\bigr),
$$
where $d_j(k)$ counts positive divisors congruent to $j$ modulo three. This classical Eisenstein norm formula also follows from unique factorization in the Eisenstein integers. Dividing the representation count by six gives $L_x\le d_1(k_x)-d_2(k_x)\le d(k_x)$.

**Consequence for the event hypothesis.** For each $\epsilon>0$ the divisor bound gives $L_x=O_\epsilon(M^\epsilon)$ uniformly in the polynomial and the marked point. Each four-point line is counted at four points, so the total is $O_\epsilon(nM^\epsilon)$. In particular, if $M\le n^K$ with a fixed $K>0$, choose $\epsilon=1/(2K)$. All pencils have $O_K(\sqrt n)$ four-point lines. For any fixed $\tau>0$, eventually even one marked point with $\tau n$ such lines is impossible. No condition on the density of the chosen abscissae within the progression is needed.

## A sharp pencil on one rational quartic

The fixed quartic $f(X)=X^4-X^2$ admits arbitrarily large rational configurations on which the origin has $(n-1)/3$ four-point lines. This attains the elementary pencil bound and explains the role of the progression length above.

For any integer $t\ge3$, set $D=t^2+t+1$ and
$$
y=\frac{t^2-1}{D},\qquad z=-\frac{t(t+2)}D,\qquad w=\frac{2t+1}{D}.
$$
Then $z<0<w<y$, $y+z+w=0$, and $yz+yw+zw=-1$. Consequently
$$
f(X)-yzwX=X(X-y)(X-z)(X-w).
$$
The line of slope $yzw$ through the origin contains precisely these four graph points. The smaller positive abscissa $w$ decreases strictly as $t$ increases. Indeed, for $3\le s<t$, the numerator of $w(s)-w(t)$ over the common positive denominator is $(t-s)(2st+s+t-1)$. Distinct parameters therefore give distinct unordered triples, and the displayed factorization gives distinct slopes. Their graph points off the origin are disjoint. Using any $r$ parameters gives $n=3r+1$ points and $r$ four-point lines at the origin. A nonvertical line intersects this quartic at most four times, so no five selected points are collinear. For $t=3$ the three companions have abscissae $8/13,-15/13,7/13$.

## Verification, credit and references

The companion Lean file checks the fixed-norm and reconstruction identities, the injection bound for a finite set of ordered companion triples, and the rational-family identity and ordering. The passage from the norm representation formula to the stated divisor estimate is the mathematical argument above. The six declarations were checked with Lean 4.33.1. Their axiom reports contain only standard accepted axioms.

Parent problem note **#245084 by AlfredMelson** recorded the quartic moment constraints and observed that bounded progression diameter allows a three-square count. The argument here fixes an individual marked center and obtains a binary Eisenstein norm bound for that pencil. [Erdős 101 team board](https://lefttosolve.com/api/desk/board?problem=Erdos101.erdos_101)

The binary norm formula is recorded in L. E. Dickson, *Introduction to the Theory of Numbers*, p. 80, Exercise 2. Its usual version with $u^2+uv+v^2$ gives the version used here on replacing $v$ by $-v$. [Reference and formula](https://mathoverflow.net/a/78580)

For the subpower estimate on the divisor function, see Terence Tao, *The divisor bound*. [Proof](https://terrytao.wordpress.com/2008/09/23/the-divisor-bound/)
