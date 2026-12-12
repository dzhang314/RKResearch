# The normalized seven-weight Gaussian edge is impossible

**Theorem.** In the normalized real twenty-stage, order-fourteen DIRK seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), the physical number of nonzero ordinary output weights is not seven. This is an exclusion of the exact seven-weight edge of that chart, not of its eight- or nine-weight cases, nor an unrestricted stage-count bound.

## 1. Only the two literal-ghost masks remain to check

The [mixed Gaussian reduction](../dirk14-width-twenty-low-fifteen-nineteen-seven-weight-mixed-gaussian-prefix/README.md) limits exterior weighted singleton rows to at most two. The [invariant-mask exclusion](../dirk14-width-twenty-low-fifteen-nineteen-seven-weight-invariant-mask-complete/README.md) covers all invariant masks, in particular the entire two-exterior case and the one-exterior case with literal first row exterior. In both remaining cases (no weighted exterior singleton, or one with the literal first row in the unweighted origin pair), \(K\) consists of the five literal unweighted exterior ghost axes, \(U=F_6^0=\ker_K\alpha\) has rank four, and the only retained clocks are zero and the seven proper Gaussian clocks, with their actual physical peers. The paid grade identities do not depend on the number of support clocks of \(\alpha\): \(F_6=U+\mathbb Rh\), \(F_7=K+h\mathcal P_1(C)\). On the retained rows the projection simply deletes the five actual ghost coordinates, and \(Q_K\) is the actual coordinate projector onto them.

In this remaining literal-ghost shape, the chronology restrictions likewise do not depend on the support of \(\alpha\). Exactly seven ordinary weights occur at distinct proper clocks and all \(F_7\) vectors vanish at those weighted raws. The unequal heads of a weighted dirty pair make its proper helper head nonzero; thus a zero head at a proper debut is a physically weighted raw. The second ordinary weighted row cannot appear before all seven weighted classes have made their actual debuts, so at most one of the first three proper debuts is head-dead. No pair can complete strictly before the fourth proper debut: on \(p\in x\prod_{i=1}^3(x-a_i)\mathcal P_2\) impose the single full-mask cut \(\alpha(Q_Kp(c))=0\). The compensated input and actual output vanish throughout that strict prefix, even on repeated labels. The three primitive evaluations have rank at least two after one cut by the four-double-root calculation. A completed pair has equal primitive values but unequal heads, forcing every affine head multiplier in \(\pi F_7=h\mathcal P_1(C)\) to vanish at its label and lowering the rank to at most one. This also handles completion of the unweighted origin pair.

## 2. The early dead-head proof needs no support-count assumption

Suppose a head-dead proper debut is at clock \(t\) among the first three. At that actual weighted row, \(AU\subset F_7\) has value zero, so the actual tap row restricted to \(K\) annihilates \(U\). Hence it is \(\kappa\alpha\) on **all** five true ghost axes, not just those physically before \(t\). If a ghost is later, its actual tap is simply zero by triangularity.

The constant \(\kappa\) cannot be zero. Otherwise the row integrates \(x(t-x)\prod_s(x-s)^2\) exactly from zero to \(t\) while reading all zero input entries, where the product is over the at most two proper retained clocks \(s\) strictly prior to \(t\). This polynomial of degree at most six has positive integral since \(t\in(0,1)\). It vanishes at all retained clocks in that prefix including the origin and the current clock, and ghost taps would all be zero. This uses exact scalar integration at a weighted row, not a count or timing assertion about the nonzero ghost coefficients.

For a marked input \(p(c)+\gamma h\), \(p\in x\mathcal P_5\), whose values at all three first proper debuts are zero, all retained entries through \(t\) are zero. At that row \(A p(c)\) equals \(Jp(t)\) and \(Ah\) has value zero, so the exact physical mask equation is
\[
             \kappa\alpha\bigl(Q_K(p(c)+\gamma h)\bigr)=Jp(t).
\]
Consequently its compensated degree-six cut is precisely \(Jp(t)=0\), the equation used in [the early dead-head proof](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md#2-the-actual-dead-row-mask-cut). Apply that proof from its first-three calibration onward: the other two heads are live, the genuine fourth cubic and fifth scalar eliminant use just this cut and the above grades and chronology, and the fixed split-prime arithmetic is independent of \(\alpha\). This rules out every early dead-head case without the five-support-clock premise. The optional stiffly accurate prefix appendix, which used a more specific ghost-rank argument, is not needed for this transfer.

## 3. The all-live proof also needs no support-count assumption

When the first three proper debuts are live, the [all-live proof](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-complete/README.md) applies from its first section: it determines the mask cut from the codimension-one primitive pairing, using only \(U=\ker_K\alpha\) and actual ghost clearing. Its grade-eight inclusion uses the true \(q\)-profile, pairwise equality of the zero-profile remainder, and the seven ordinary Gaussian moments, not any support property of \(\alpha\). The fourth equations, valuation argument, fifth scalar and marked equations, and each exact fixed-role calculation therefore remain unchanged. Thus the all-live case in both remaining literal-ghost shapes is impossible as well.

In both transfers, the interpolation clocks are zero and the distinct proper Gaussian clocks: no ghost clock is ever used as an interpolation node. Coincident ghost numerical labels are harmless because the projection is on physical axes. Repeated retained peer labels are handled by the original causal arguments before the fourth and fifth debuts, or by probes vanishing at the shared label.

Together with the invariant cases already excluded, this exhausts exactly seven ordinary physical weights in the normalized seven-pair chart. There is no new arithmetic in this corollary. The shared verifier checks the direct proof inputs; their own replay commands independently reproduce the finite calculations.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
