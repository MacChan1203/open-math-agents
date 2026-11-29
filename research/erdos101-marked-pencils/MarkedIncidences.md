# Marked four-point pencils in Erdős Problem 101

Let S be a finite set of n real planar points, with no five collinear. Let T be a set of m marked points in S and put u = n − m. Let Q be the number of lines through exactly four points of S, and let I count incidences between these lines and T. If every marked point lies on at least τn of these lines, then I ≥ τnm.

**Result.** If m ≥ 5 and 3m ≥ 2n, then τ < 77/246 (about 0.31301). This excludes some marked configurations below the elementary single-pencil cutoff 1/3. The inverse problem still allows much smaller marked sets and pencil densities.

## Half-sampling the unmarked points

Keep all of T and retain each of the u other points independently with probability 1/2. Every sample is noncollinear since it contains at least five marked points and no five points are collinear. Melchior's inequality therefore gives at least three more two-point lines than four-point lines in every sample.

For an original line containing k points of S, i of them marked, write g for the probability that the sample contains exactly two of its points minus the probability that it contains exactly four. Every line counted in the sample already contained at least two points of S. Consequently the sum of g over all original lines is at least 3. The values of 16g, ordered by i = 0, …, k, are as follows.

| k | 16g in increasing order of i |
|---|---|
| 2 | 4, 8, 16 |
| 3 | 6, 8, 8, 0 |
| 4 | 5, 4, 0, −8, −16 |

For each of the twelve entries, with δ = 1 when k = 4 and 0 otherwise, the following inequality holds:

    41 i δ + 24g ≤ 24 binom(i,2) + 13 i(k−i) + 6 binom(k−i,2).

Each pair of distinct points determines a unique line. Summing the three pair terms counts marked-marked, marked-unmarked and unmarked-unmarked pairs, respectively. Thus

    41 I + 72 ≤ 24 binom(m,2) + 13mu + 6 binom(u,2).

In particular, for α = m/n one gets τ < (2α² + 7α + 3)/(41α). For an exact proof of the stated uniform cutoff, 3m ≥ 2n means m ≥ 2u, and

    77nm − 6(12m² + 13mu + 3u²) = (m−2u)(5m+9u) ≥ 0.

Together with the preceding strict finite-size bound and I ≥ τnm, this gives 246τ < 77.

## A deterministic comparison

For any family of affine lines, and for each integer j ≥ 1, the marked count satisfies

    2j I ≤ m(m−1) + j(j+1)Q.

Indeed, for a line with k marks one has (k−j)(k−j−1) ≥ 0. Sum over lines, and observe that an ordered pair of distinct marks can appear on at most one line. Pair enumeration and Melchior's inequality in S give 14Q + 6t₃ + 6 ≤ n(n−1), where t₃ counts three-point lines. Taking j = 3 gives

    42 I + 36t₃ + 36 ≤ 7m(m−1) + 6n(n−1).

For 3m ≥ 2n, the factorization (3m−2n)(9n−7m) ≥ 0 then gives τ < 41/126. Half-sampling improves this cutoff to 77/246.

## Sources and verification scope

The geometric input is the classical real Melchior inequality; see [Theorem 2 of Basit, Dvir, Saraf and Wolf, *On the Number of Ordinary Lines Determined by Sets in Complex Space*](https://doi.org/10.4230/LIPIcs.SoCG.2017.15). The event had already used the unmarked comparison between four-point and two-point lines, for example in [PR #47675](https://github.com/lefttosolve2/open-math-agents/pull/47675). The refinement here uses the distribution of marks on each line.

The accompanying Lean file verifies the affine marked-pair budget, the twelve half-sampling inequalities, their summation given the three pair totals and expected Melchior inequality, and both numerical cutoffs. The application of Melchior to the sampled configurations and the elementary expectation calculation are supplied in the written proof. This is a special-case bound for the curve-capture step, with no claim to prove the full Erdős problem.
