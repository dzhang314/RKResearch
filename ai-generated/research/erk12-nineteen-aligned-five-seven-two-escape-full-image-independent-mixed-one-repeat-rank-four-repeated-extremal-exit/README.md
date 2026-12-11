# The repeated-end extremal pair is excluded in the remaining mixed one-repeat rank-four chart

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with nonuniform square and nonzero numerical \(Bv\)-pool. At mixed \(L=10\), assume exactly one genuine repeated first-seven inlet. The [one-repeat rank-three exclusion](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-rank-three-complete-exit/README.md) leaves rank four and two disjoint adjacent middle pairs. We exclude both placements having an extremal pair at the repeated end. The remaining placement has an extremal fresh pair and a shifted repeated pair, with a singleton at the repeated end. The unrestricted real interval remains **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. Use the true repeated-end supported row

Orient with the repeated inlet first and that middle pair at physical middle positions 1 and 2. Let \(t,z,\lambda\) be its half scale, normalized repeated harmonic clock, and actual repeated-end middle pair clock. Independently of rank, the [repeated prefix recurrence](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-repeated-end-first-pair-exit/README.md) places \(t\) in the unique irreducible degree-138 field and gives \(t,z,\lambda\) algebraic and integral at the specified place above 29, with residues \(17,5,28\). This part of the previous argument uses only a genuine reflected model supported on the first two middle positions. It does not use the rank-three relation \(L=0\).

The supported model's coefficient column \(\mathbf d\) may be normalized by the nonzero first-column recurrence equation, with \(\mathbf d^{\mathsf T}=\eta B_J^{-1}\). It is integral at this place and reduces to \((14,25,24,23,9)\). Let \(u,\rho\) be the half scale and derivative parameter for the fresh opposite inlet in its own orientation. Actual membership of \(\mathbf d\) in that model space gives
\[
 d_1(1-\rho)+\sum_{j=2}^5 d_j j (2u)^{j-1}=0.
\]
As \(d_1\) is a unit, \(\rho\) is a polynomial in \(u\) of degree at most four with integral coefficients over the fixed prefix field. No rank-three hypothesis is used.

The rank-four chronology theorem gives one adjacent pair among the first three positions and one among the last three. Since exactly two complete pairs are available in mixed \(L=10\), there are only two placements of the opposite fresh pair: physical middle positions 4 and 5, or positions 3 and 4.

## 2. Both extremal pairs: three actual disjoint-support equations

Work in the reflected orientation, with fresh pair first and its local clock \(\nu\). There is a genuine nonzero opposite model supported on its first two positions, with scalar coefficient column \(\mathbf e\). The actual previously chosen \(\mathbf d\) is now supported on the last two. Their exact ordinary, once-advanced and clock-marked payments vanish by disjoint support and strictness:
\[
 \mathbf e^{\mathsf T}B_0\mathbf d
 =\mathbf e^{\mathsf T}B_J\mathbf d
 =\mathbf e^{\mathsf T}B_C\mathbf d=0.
\]
Here \(B_C\) marks the clock in the current reflected orientation. The grade bounds are at most eleven, and original first-seven zeros in each orientation remove outside-middle products.

Put \(\zeta=\mathbf e^{\mathsf T}B_J\). Since \(B_C=B_JD_*\), \(B_0=D_*B_J+B_JD_*\) and \(T=B_J^{-1}D_*B_J\), these say that \(\zeta\) annihilates \(\mathbf d,(T+D_*)\mathbf d,D_*\mathbf d\). The same actual fresh-pair recurrence as in the [three-minor proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-rank-three-complete-exit/README.md) expresses \(\zeta_j=xX_j+\mu Y_j\), with \((x,\mu)\ne(0,0)\):
\[
 X_j=2\nu^{j-1}/(j+1),\qquad
 Y_j=\sum_{k=2}^j \nu^{j-k} k(2u)^{k-1}/(j+1).
\]
Hence all three \(2\times2\) row minors from these disjoint-support equations vanish. Each is exactly divisible by \(u\ne0\) and its quotient has bidegree at most \((3,3)\) in \(u,\nu\). For the degree assertion, the determinants are linear combinations, with fixed coefficients at the prefix field, of \(X_iY_j-Y_iX_j\). For \(i<j\) the terms \(k\le i\) cancel and the highest remaining \(\nu\)-power is \(j-2\le3\). Every coefficient contains \(u\) and has \(u\)-degree at most four before division.

The pairwise characteristic-zero resultants of the three normalized minors in \(\nu\) therefore have degree at most 18 in \(u\). At the fixed prefix place all three minors retain full degrees \((3,3)\), and their reduced resultants attain degree 18. Thus the integer-local resultants have unit leaders and every actual \(u\) is algebraic and integral. Their common modular gcd is \((u-10)^2(u^2+u+24)^2\) up to unit, with the quadratic irreducible. This gives two residue orbits. The original membership relation makes \(\rho\) integral at both.

Test the three original fresh-prefix minors from the three-minor proof, using the actual scaled hull
\[
 (X-u)(X-2u)(\rho k X^2-u\rho h X+\rho u^2).
\]
Together with the three disjoint-support minors, their full degrees in \(\nu\) are \(4,5,4,3,3,3\) in both finite fields, and their common gcd is one. The first unit leader makes \(\nu\) algebraic and integral; coprimality gives the contradiction. This two-extremal exclusion uses neither mixed pools nor a premise on the once-advanced rank after the repeated prefix is determined.

## 3. Shifted fresh pair: a fourth harmonic singleton fixes the cubic pool

In the remaining physical placement, the fresh pair is at positions 3 and 4, and the lone middle singleton at position 5. In the fresh reflected orientation the first two middle clocks therefore differ. Rank four makes the first actual subdiagonal nonzero, so the exact fresh seed commutator forces the first seed read at that singleton to vanish.

In the own coordinate of the fresh inlet let \(p_f=2u\) and normalize its harmonic \(v\)-reads as \(X^2(p_f-X)\). Its genuine grade-four seed has scalar model \(f=X^2(X-p_f)^2\) and nondirty actual reads \(f(c)+v(c)(c-p_f)\). To see the latter, the two zeros at the earlier completed pair give zero marker coefficient (since \(f(p_f)=0\), \(D(p_f)\ne0\)) and a pure correction divisible by \(X-p_f\). At the three distinct genuine earlier harmonic sites the affine quotient of that correction must equal one, as \(f\ne0\) there. Thus the vanishing seed at the lone middle singleton, whose clock differs from \(p_f\), makes its \(v\)-read harmonic as well.

The [mixed Cauchy theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md) at \(L=10\) has \(V\) a nonzero constant, \(\deg P_2\le3\), and \(P_2(x)=Vv_x\) at every genuine singleton, since the two numerator evaluations there are \(H'(x)b_xv_x\) and \(H'(x)b_xv_x^2\). All five double labels are used by the three early pairs and two middle pairs. The three earlier fresh singleton reads and this one middle singleton are distinct genuine singleton labels, so interpolation of cubics gives \(P_2/V=k F\) for a nonzero normalization constant \(k\), where
\[
 F(X)=(1-X)^2(X-q),\qquad q=1-2u
\]
in the original repeated-forward physical coordinate. This argument concerns the numerical \(v\)-values, not whether a singleton shares the clock of a literal endpoint outside the nondirty census.

Let \(p=2t,a=tz\) be the two early repeated pair clocks, and let \(\mu\) be the unknown shifted fresh middle pair clock in the same physical coordinate. The true double hull is \(H_d=(X-p)(X-a)(X-q)(X-\lambda)(X-\mu)\). Its fixed-root congruence is \(H_dP_2\equiv\kappa K\pmod D\) with nonzero \(\kappa\), where \(K=42X^2(1-X)^2D'\). Consequently the three coefficient columns modulo \(D\) of
\[
 W=(X-p)(X-a)(X-q)^2(X-\lambda)(1-X)^2,\qquad XW,\qquad K
\]
are linearly dependent: the actual relation is \(W(X-\mu)\equiv(\kappa/(kV))K\). No integrality of \(\mu,k,V,\kappa\) is required. Each three-by-three minor has \(u\)-degree at most four, because only the first two columns involve \(u\) and each has degree at most two. The leading coefficient of \(D\) is a unit at 29, so these are integral-local polynomial equations in \(u\).

At the fixed repeated-prefix residues all ten original rank minors attain degree four modulo 29 and have common gcd one. Any one forces \(u\) algebraic and integral, after which their coprimality contradicts the necessary rank. This excludes the shifted fresh pair.

## Replay

The replay reuses the corrected exact fresh-prefix and repeated prefix field constructions, then checks the original cross and Cauchy rank obstructions. Both degree caps are justified above and attained exactly. Combined cold exact replay: 1.378 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
