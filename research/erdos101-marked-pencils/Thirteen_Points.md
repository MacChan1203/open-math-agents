# Four-line pencils in a thirteen-point configuration

**Event contribution for Erdős problem 101, step R1.H1.** This finite result is about the marked-pencils hypothesis at exactly thirteen points.

**Proposition.** Let $S$ be thirteen distinct points in the real affine plane, with no five collinear. A point is *saturated* if it lies on four distinct lines each containing four points of $S$. At most three points of $S$ are saturated. Three can occur. Up to projective equivalence, equality has a unique configuration.

**Proof.** The four lines through a saturated point each contain three further points. Their sets of further points are disjoint, so their union contains the other twelve points. In particular, if $p,q$ are two saturated points, their joining line contains exactly four points of $S$.

Work in the real projective completion. Choose a projective change of coordinates taking the joining line to the line at infinity and its points $p,q$ to the horizontal and vertical directions. The two other points on that line are additional directions $u,v$, both of finite nonzero slope. Each of the remaining nine points is on one of the three horizontal lines through $p$ and one of the three vertical lines through $q$. Thus all nine intersections occur. In increasing order, write their coordinates as $A=\{a_1,a_2,a_3\}$ and $B=\{b_1,b_2,b_3\}$.

Any non-axis affine line meets this grid in at most three points. To contain four points of $S$, it must contain three grid points and one selected direction at infinity. If its slope is positive, the three points in increasing abscissa have increasing ordinate. They must be $(a_1,b_1),(a_2,b_2),(a_3,b_3)$. For negative slope the only possibility is $(a_1,b_3),(a_2,b_2),(a_3,b_1)$. There are therefore at most two extra lines beyond the six axes-parallel lines and the line at infinity. Each of $u,v$ is on at most one extra line. Each grid point is on just two axes-parallel lines, so a saturated grid point must be on both extra lines. Their only common grid point is $(a_2,b_2)$. This proves the upper bound.

For equality both triples must be collinear. Comparing the ratios of consecutive ordinate gaps to consecutive abscissa gaps gives
$$
\frac{a_2-a_1}{a_3-a_2}
=\frac{b_2-b_1}{b_3-b_2}
=\frac{b_3-b_2}{b_2-b_1}.
$$
All gaps are positive, hence both ratios are one. Independent affine changes of each coordinate put both progressions at $\{-1,0,1\}$, and the two remaining directions must be the slopes $1,-1$. In this configuration the horizontal and vertical directions and the grid centre are all saturated. The projective transformation $[x:y:z]\mapsto [420x:420y:x+2y+4z]$ moves all thirteen points into an affine chart. This gives the integer-coordinate witness checked in Lean. ∎

**Consequence for the assigned step.** With $n=13$ and $\tau=4/13$, its assumptions would require at least four saturated points. The proposition rules this out. It gives no uniform estimate as $n$ tends to infinity.

**Lean verification.** `OrderedGrid.lean` proves rank matching for every finite square grid over the reals and the arithmetic-progression condition for the two diagonals. Both proofs use only `propext`, `Classical.choice` and `Quot.sound`. `Grid101.lean` enumerates every line determined by an explicit thirteen-point integer configuration, verifies no line contains five points, counts nine quadruple lines and identifies the three saturated points. This computation uses no axioms. The projective change of coordinates and the incidence count in the upper bound are proved above in ordinary mathematics.

## Relation to the four-tree orchard number

The value nine for the largest number of four-point lines among thirteen points is already recorded in OEIS A006065 and in the orchard-planting table at MathWorld. These tables report line counts. The proposition above classifies equality in the bound on the number of saturated centres. It gives the following short derivation of the known line count under the no-five condition of Erdős problem 101.

Suppose there are at least ten four-point lines. Counting their incidences gives at least forty, so some point has degree four: thirteen points of degree at most three would account for only thirty-nine. If two points have degree four, the preceding grid argument gives at most nine lines. We may therefore assume there is exactly one such point $p$. The total degree then is at most $4+12\cdot3=40$. Equality forces exactly ten four-point lines and degree three at each other point.

Take as the line at infinity a line through $p$ that contains none of the other twelve points, and choose coordinates so that $p$ is the vertical direction. The twelve finite points make four parallel columns of three points apiece. Write their abscissas as $x_1,\ldots,x_4$. Each of the six remaining four-point lines meets every column in exactly one point, and so has an equation $y=m_jx+b_j$. Regard these lines as six distinct points $(m_j,b_j)$ in a second plane. For each $i$, the functional $(m,b)\mapsto x_im+b$ takes exactly three values, each twice: each point in that column is incident to two of the six lines in addition to its column.

The six points cannot be collinear, since a linear functional restricted to a line is constant or injective. Their convex hull is a polygon with at most six edges. For a functional taking three values, each twice, both the minimum and the maximum are achieved at two distinct points. Hence each of its two parallel extreme supporting lines contains a hull edge. The four different abscissas give four different directions for these edges, which would require eight edges. This contradiction proves the upper bound nine. The integer-coordinate example above attains it.

References: [OEIS A006065](https://oeis.org/A006065) and [MathWorld, Orchard-Planting Problem](https://mathworld.wolfram.com/Orchard-PlantingProblem.html).

The extremal arrangement of nine lines is also classical. Its homogeneous equation is $xyz(x-y)(x+y)(x-z)(x+z)(y-z)(y+z)=0$, the reflection arrangement of type $B_3$. Schenck, Terao and Yoshinaga describe its thirteen intersection points and three quadruple intersections in Example 4.2. Our grid argument explains why three saturated centres in the thirteen-point problem force this arrangement. [Schenck, Terao and Yoshinaga, Example 4.2](https://arxiv.org/abs/1407.3237).
