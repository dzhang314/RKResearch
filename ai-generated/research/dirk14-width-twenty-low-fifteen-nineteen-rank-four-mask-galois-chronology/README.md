# Weighted-class chronology for the rank-four mask

Consider the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\) and a rank-four mask. Assume either eight distinct ordinary weighted clocks with **no weighted zero** and unweighted literal origin, or nine distinct ordinary weighted clocks with weighted literal origin. Thus both cases have eight distinct nonzero weighted classes. Here “proper” means nonzero, not necessarily in \((0,1)\).

**Theorem.** If the splitting-field group of the eight proper weighted clocks is \(S_8\) or \(A_8\) over the field of ordinary hull coefficients, at least six, seven, and eight of the proper classes have debuted by the second, third, and fourth **physically ordinary weighted nonorigin rows**, respectively. Class debut is its earliest actual raw, which need not itself carry the weight. More generally, the result for the \(k\)-th row, \(k\in\{2,3,4\}\), only needs transitivity on ordered pairs of disjoint sets of roots of sizes \(k,5-k\), with each set internally unordered.

This eliminates exterior-weight counts specified below, not the entire rank-four chart. No order of the real abscissae or positivity of the ordinary weights is assumed. The separate weighted-zero case with unweighted literal origin and any repeated weighted clocks are outside this theorem.

## 1. Degree and actual-prefix source of the comparison

Let \(S\) be the eight proper weighted clocks and \(\mathbf v\) their nonzero barycentric profile divided by the corresponding ordinary weights, as in the [rank-four fourth-obstruction proof](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md#1-the-two-projected-grade-spaces). Explicitly, on a proper clock \(r\), \(v_r=1/\mathcal J Q_r(1)\) in the eight-weight case and \(v_r=r/\mathcal J(xQ_r)(1)\) in the nine-weight case, with \(Q_r\) the monic product of the other seven proper factors and \(\mathcal J p(x)=\int_0^x p(t)\,dt\). In particular these values are rational expressions in the proper nodes; no independent choice of output weights enters the comparison.

For \(k=2,3,4\), the weighted values of \(F_{k+5}\) on \(S\) lie in \(\mathbf v\mathcal P_{k-2}(C)\). Indeed the true order pairings against scalar degrees \(0,\ldots,8-k\) hold because \((k+5)+(8-k)=13\). In the nine-weight case the literal first weighted row adds no contribution, since a pure vector is zero there, and in the eight-weight case there is no weighted zero row. The eight-node Vandermonde annihilator has dimension \(k-1\). The \(k-1\) profiles \(v_r r^\ell\), \(0\le\ell\le k-2\), lie in it since their barycentric-weighted scalar exponents are at most \((8-k)+(k-2)=6\), and they are independent. These are precisely the claimed bounds on the weighted traces; no equality of whole pure grade spaces is presumed.

Take the first \(k\) distinct nonorigin weighted **raws** in physical order, with clock set \(R\), and suppose some \(5-k\) other proper classes in a set \(M\) have not debuted by the last of those raws. Use the scalar input
\[
              P_M(x)\coloneqq x\prod_{\tau\in S\setminus M}(x-\tau).
\tag{1}
\]
Its degree is \(k+4\), namely six, seven or eight. Remove \(Q_KP_M(\mathbf c)\) by the original full physical class projection onto the four mask indicators. That vector lies in \(K=F_6^0\subset F_{k+4}\). The clean scalar discrepancy after applying \(A\) therefore lies in \(F_{k+5}\). The actual compensated input is zero through the last selected weighted row: every masked class is cleared on its entire physical support; the literal origin class has the scalar root zero, even if its peer occurs; every other unmasked class seen is a root, as the classes in \(M\) have no actual raw yet. This gives zero actual output at the selected rows by true lower triangularity, including their diagonals. Thus the primitive evaluations on \(R\), after division by \(v_r\), are values of a polynomial of degree at most \(k-2\). In particular
\[
 D_R[P_M]=0,\qquad
 D_R[p]\coloneqq\sum_{r\in R}
    \frac{\mathcal J p(r)}{v_r\prod_{s\in R\setminus\{r\}}(r-s)} .
\tag{2}
\]
This test of the two disjoint clock sets uses the actual weighted raws to read the primitive and the actual earliest class raws to decide what is late. It does not assume triangularity after any weighted pooling.

## 2. Algebraic transport and one real sign argument

The vanishing condition in (2) is algebraic in the selected proper roots. The formulas for \(\mathbf v\), the scalar product (1), the barycentric denominator, and polynomial integration are rational in the roots. An automorphism fixing the ordinary hull coefficients sends the comparison for \((R,M)\) to that for \((gR,gM)\). No assertion about numerical order under the automorphism is needed. The group hypothesis would therefore force (2) for **every** disjoint pair of these sizes. In particular \(S_8,A_8\) have the required transitivity: any permutation mapping those sets can have its parity adjusted by swapping two of the three unused roots.

For the real part of the argument choose \(R\) to be the \(k\) roots closest to zero in absolute value (break any ties arbitrarily). No other proper node lies strictly between zero and a selected root. For this fixed \(R\), vary \(M\) over the \((5-k)\)-element subsets of its complement. After removing the common factor \(x\prod_{r\in R}(x-r)\), the polynomials (1) are all products of three different node factors from that complement. They span \(\mathcal P_3\): among any four distinct complement roots, the four products of all but one of their factors are a scaled Lagrange basis. The complement has at least four roots because \(k\le4\).

Multiplying the piecewise constant density of \(D_R\) by \(x\prod_{r\in R}(x-r)\) leaves a nonzero signed integrable density with at most \(k-1\le3\) sign changes. More explicitly the intervals of integration are oriented from zero to their selected nodes; on the resulting at most \(k\) open pieces split by zero and these nodes, the density is constant before multiplication and the multiplier has no internal roots. An outermost piece on a nonempty side has a nonzero coefficient from its extreme selected root alone. A polynomial of degree at most three, with one simple zero at each sign change and an appropriate overall sign, then gives a strictly positive integral. This contradicts the asserted annihilation of the common factor times all of \(\mathcal P_3\). It works for nodes on either side of zero and for signed weights.

Consequently there cannot be \(5-k\) late classes: at least \(k+4\) of the eight proper classes have debuted by the selected weighted row as claimed.

## 3. Exterior counts, and when the group condition is available

A proper weighted exterior singleton debuts only at its own weighted raw. Hence at most four of them are possible: all eight proper classes have debuted by the fourth such weighted row. At least four weighted dirty classes have already debuted by the second such row, since at most two of the at least six classes debuted there can be weighted exterior singletons.

Let \(m\) be the number of weighted exterior singleton raws and \(z\) the number of unweighted dirty pairs. In the eight-weight chart, \(m=z+1\), and the theorem gives \(m\le4,z\le3\), excluding \(m=5,6\). In the nine-weight chart \(m=z+2\); if the origin is exterior, \(m\le5,z\le3\), excluding \(m=6\); if the origin is dirty, \(m\le4,z\le2\), excluding \(m=5,6\). The remaining exterior counts and cases not meeting the group premise are only narrowed or untouched, not excluded.

For a concrete arithmetic premise in the eight-weight family, the hull \(2L_8+L_7\) has factor degrees \((8)\) at \(47\), \((1,7)\) at \(17\), and \((1,2,5)\) at \(89\), as the replay checks. These give transitivity, primitivity (a 7-cycle cannot act on a proper system of blocks in degree eight), and a transposition, hence \(S_8\). A rational monic hull with those same three monic reductions has the same group. In the nine-weight case, the corresponding [Radau-nine group checks](../dirk14-width-twenty-low-fifteen-nineteen-nine-distinct-radau-lobatto-complete/README.md#1-radau-one-four-root-residue-representative-is-enough) are at \(41,53,43\), respectively; these three reductions suffice for chronology without any checked fourth-determinant prime.

They also show that both coefficient families have generic \(S_8\) over their rational function fields: lift the simple roots of the indicated fixed hull uniquely over the formal series ring in the parameter differences, over that hull's splitting field. Its automorphisms act coefficientwise, permute the lifts faithfully, and hence embed \(S_8\) into the generic group. This does **not** imply that every actual admissible specialized parameter has that group. The argument imposes no relation to any other comparison polynomial or necessary parameter spectrum.

## Replay

The new replay verifies the small-prime \(S_8\) witness for the eight-weight family by factorization or by explicit factors and finite polynomial powers. The pinned nine-weight example supplies its separate exact group checks. The chronology proof itself is symbolic, using only the actual mask, the graded ordinary pairings, and elementary real sign variation. It is not a Lean proof or an unrestricted stage-bound increase.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
