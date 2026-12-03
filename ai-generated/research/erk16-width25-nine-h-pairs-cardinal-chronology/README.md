# When can an actual pair finish on the nine-clock grid?

Consider the real \((m,d)=(18,5)\) case of the [uniform zero-pool rank census](../erk16-width25-eighth-nine-uniform-zero-pool-rank-census/README.md). The original assumptions there include an explicit 25-stage tableau of order sixteen with \(f_8=9\), two numerical first-seed labels, full \(E_7\)-uniformity on their first-seed fibres, zero numerical cyclic \(h\)-pools, and no retained weight after the last \(h\)-site. Its 23-stage crop consists of five blind axes and nine pairs on distinct forward clocks. Count a clock as revealed when its first \(h\)-site appears in the physical order, and its pair as completed when its second \(h\)-site appears. Counts below include the already revealed origin, but conclusions about pair completion exclude the pair at the origin.

* Every nonorigin pair completes only after **at least seven distinct \(h\)-clocks have been revealed**. At most one nonorigin pair can complete while exactly seven clocks have been revealed.
* If one completes while only seven clocks have been revealed, **no second nonorigin pair can complete before the ninth clock is revealed**.
* Unless the last new clock is the forward unit \(1\), at most two nonorigin pairs can complete before the ninth clock is revealed. On the eight-pool Gaussian grid, no nonorigin pair can complete before eight clocks are revealed, and at most one before the ninth.
* For a generic admissible grid the Gaussian chronology bounds above hold also: at most 415 explicit complex parameter values need be excepted (not 415 methods or real grids). The special case in which the last new clock is 1 necessarily has the Lobatto parameter; no two-completion bound is asserted there.

These are restrictions on physical occurrences at any numerical order, not a lower stage bound or an exclusion of the entire \((18,5)\) chart.

## 1. A primitive condition at each completed pair

Use the forward coordinate \(X\) throughout. In this chart the origin lies on an \(h\)-pair, since \(H\) excludes the origin and there is no other position. In the notation of the rank census, \(U=H\), and the nine \(h\)-labels are exactly the roots of its monic polynomial \(G\). Choose \(\mathbf w\in F_5\) with \(D\mathbf w\ne0\). That signed fibre row is nonzero at all nine labels: it kills scalar powers through seven and any vector with at most eight entries can be isolated by them. Thus the two \(\mathbf w\)-values differ on **every** pair. The preserved ranks, the diagonal action on \(D\), and \(H\subset F_6\) give
\[
 F_j=H+\mathbf w\odot\mathbb R[X]_{\le j-5}(\mathbf c),
               \qquad j=6,7,8 . \tag{1}
\]
Indeed the images of the displayed clock multiples are independent modulo \(H\). At grade five the true partner satisfies \(\boldsymbol\beta\odot\mathbf w=\mathbf h\odot P(\mathbf c)\) with \(\deg P\le2\), by the low-fit product tests. In particular \(\boldsymbol\beta\) integrates \(\mathbf w\) times **every** scalar clock polynomial to zero, since each numerical \(h\)-pool vanishes.

We need to know the one extra scalar term in a grade-nine pure vector. The true cover \(E_8^\perp=\mathbf h\odot\mathbb R[X]_{\le4}(\mathbf c)\) implies \((E_8+CE_8)^\perp=\mathbf h\odot\mathbb R[X]_{\le3}(\mathbf c)\): if a degree-four multiplier has its first clock mark still of degree at most four on nine labels, its leading coefficient vanishes. Conversely those degree-three rows annihilate all \(E_9\), since \(\mathbf h\perp E_{12}\). Hence \(E_9\) has dimension 19. It is spanned by the scalar polynomials through eight, \(H\), and the five marks \(\mathbf w,C\mathbf w,\ldots,C^4\mathbf w\), by the rank census and the independence after applying \(D\).

The scalar component of any \(F_9\) column in this decomposition vanishes at the origin and is orthogonal for ordinary integration on \([0,1]\) to degrees through six. Indeed the retained \(\boldsymbol\beta\)-weighted scalar tests on the pure \(F_9\) vector lift to the original tests through \(9+6+1=16\): the other factor is a scalar and is uniform on every original first-seed fibre. The head term has zero scalar moments by the previous paragraph, \(H\) has zero weights, and scalar moments of the crop are exact through fifteen. The scalar component is therefore a multiple of \(XJ_7(X)\), where \(J_n\) is the degree-\(n\) polynomial orthogonal for weight \(X\) on \([0,1]\), normalized to \(J_n(1)=1\). This follows by taking out the origin factor and using positivity of the weighted Gram matrix.

For any input polynomial \(p\) of degree at most eight, subtract from \(p(\mathbf c)\) its values on the five blind axes, obtaining a column equal to \(p\) on the pairs and zero elsewhere. The subtracted vector is in \(H\subset F_6\); its true matrix advance is in \(F_7\). Thus the difference between the advance of this column and the scalar primitive \(\int_0^{c_i}p(X)\,dX\) belongs to \(F_9\); for \(\deg p\le7\) it belongs to \(F_8\). By (1) its scalar-component coefficient on \(XJ_7\) is a linear functional of \(p\) killing all degrees through seven. It equals a fixed number \(\kappa\) times the coefficient of \(X^8\) in \(p\).

Suppose a pair at \(a\ne0\) completes, and \(v\) is any \(h\)-label not yet revealed. Set \(p(X)=G(X)/(X-v)\), monic of degree eight. On both rows of the pair the actual strict advance just computed is zero: all earlier \(h\)-labels are roots of \(p\), and the blind inputs were set to zero. The remaining head polynomial takes the same scalar factor at both rows; since the \(\mathbf w\)-values differ there, that factor vanishes. We obtain a *single common constant*, across all such incidences of a completed \(a\) and an unseen \(v\):
\[
 \frac{1}{aJ_7(a)}\int_0^a\frac{G(X)}{X-v}\,dX=-\kappa . \tag{2}
\]
There is no assumption about which member of the pair occurs first.

## 2. Parameterize the actual grid

By the census, \(G(X)/X\) is monic of degree eight and orthogonal for weight \(X\) against degrees through six (also on the Gaussian branch). It is therefore proportional to \(J_8(X)+\theta J_7(X)\) for a real \(\theta\). Explicitly
\[
 J_n(X)\coloneqq\sum_{k=0}^n(-1)^{n-k}\binom nk\binom{n+k+1}{n}X^k. \tag{3}
\]
Rodrigues' formula gives these coefficients and the stated orthogonality. The two consecutive polynomials \(J_8,J_7\) have no common root, also checked exactly in the replay. Therefore no nonorigin grid label \(a\) has \(J_7(a)=0\), justifying (2). If 1 is a grid node then \(\theta=-1\), since both normalized endpoint values equal one. On the eight-pool branch \(G/X\) is monic shifted Legendre \(L_8\). Comparing leading coefficients and values at 1 gives \(\theta=8/9\).

For any fixed nonorigin parameter node \(b\), write
\[
 F_b(X)\coloneqq J_7(b)J_8(X)-J_8(b)J_7(X),\qquad
 Q_b(X)\coloneqq F_b(X)/(X-b). \tag{4}
\]
The other seven nonorigin grid nodes are the seven simple roots of \(Q_b\). The polynomial \(XF_b(X)\) differs from \(G(X)\) by a single nonzero factor depending on \(b\).

## 3. Exact multiplicities for equal cardinal primitive values

Fix a completed node \(b\). If several labels \(v\) are still unseen, (2) requires equality of their row values \(\int_0^b XF_b(X)/(X-v)\,dX\). For a general indeterminate \(v\) the integrand is replaced by its polynomial divided difference \([XF_b(X)-vF_b(v)]/(X-v)\), with the same values at roots. Scale by \(2520/b^3\); this common factor is nonzero. The replay forms the degree-seven value polynomial by taking the resultant against \(Q_b(v)\).

Independently, fix an unseen node \(b\). If several other pairs \(a\) have completed, (2) requires equality of their column values
\[
       \frac{2520}{aJ_7(a)}\int_0^a XQ_b(X)\,dX . \tag{5}
\]
The numerator after dividing by \(a\) is polynomial, since the primitive vanishes at zero. Eliminate the other grid variable \(a\) using \(Q_b(a)\) and the weighted linear value equation from (5). The row and column resultants remove only contents that are nonzero on the grid: constants times \(J_7(b)^8\) and \(J_7(b)\), respectively; the row additionally uses the displayed scaling by \(b^3\). The normalized row polynomial is monic; the column leader is a nonzero constant times \(J_7(b)^6\).

The exact characteristic-zero square-free decompositions of their value discriminants in \(b\) have the following degrees by multiplicity:

| fixed node | simple part | multiplicity two | higher multiplicities |
|---|---:|---:|---|
| completed (“row”) | 84 | 204 | \(b-1\) to power 12 |
| unseen (“column”) | 84 | 210 | \(J_7(b)\) to power 30 and \(b-1\) to power 84 |

At a real physical node the seven other clock roots are simple; they and their values can be labeled analytically nearby. Equality of two values forces at least a double zero of the discriminant by its squared-difference formula. Three equal values force multiplicity at least six. The leaders stay nonzero on the physical chart. At \(b=1\) the row value polynomial has one singleton and three distinct double values (square-free degrees 1 with multiplicity one, 3 with multiplicity two). The column value polynomial specializes to one root of multiplicity seven, so no small column bound is inferred at this endpoint.

For each multiplicity-two factor \(T(b)\), eliminate \(b\) against \(J_8(b)+\theta J_7(b)\). The two parameter polynomials so obtained have degrees 204 and 210, are square-free, are relatively prime to one another, and neither vanishes at \(-1\) or \(8/9\). Full degree and square-freeness mean no two distinct roots of the same \(T\) give the same grid parameter. This is not a claim that all their roots are real or that any candidate yields a tableau.

## 4. Read off the chronology

There can never be three unvisited clocks at completion of a nonorigin pair: three equal row values would require multiplicity at least six, and the only possible physical special point \(b=1\) has no triple row value either. With two unvisited clocks, the completed node either is \(1\) or gives one of the degree-204 parameter roots. For each fixed parameter there is at most one such completed node, and the Lobatto parameter is disjoint from that set.

Take the last new clock \(b\). It was unseen at every completion before the ninth reveal. If \(b\ne1\), three such completed nonorigin pairs would give a triple column value, impossible. With two such completed pairs, the grid parameter must be among the degree-210 set. If one pair had already completed with two unseen clocks, its grid parameter was either in the disjoint degree-204 set or was \(-1\) with the unit already completed. In the latter case the final unseen label is not 1, and \(-1\) is not a degree-210 root. Thus no second nonorigin pair can finish before the ninth in either case. If the final unseen label is 1, the endpoint column multiplicity is genuinely different, but 1 itself cannot have completed earlier; no other nonorigin pair of that grid can finish while two clocks are unseen. This proves the stated assertions, including the generic and Gaussian corollaries.

## Replays

certify.py uses python-flint for exact integer resultants, discriminants and square-free factors. It verifies every exceptional factor, both endpoint specializations, the leading and removed factors, the two exact degree/uniqueness transfers, and their coprimality. The two value-polynomial coefficient files are recomputed and compared byte for byte. A distinct standard-library audit builds multiplication matrices in the degree-seven quotient at 115 distinct arguments modulo 1033 and checks eight candidate values each, for each polynomial; it does not use a symbolic resultant. The modular audit supplements the exact characteristic-zero proof.

    set -o pipefail
    python3 -B certify.py | diff -u expected.txt -
    python3 -B audit.py | diff -u audit.expected.txt -
