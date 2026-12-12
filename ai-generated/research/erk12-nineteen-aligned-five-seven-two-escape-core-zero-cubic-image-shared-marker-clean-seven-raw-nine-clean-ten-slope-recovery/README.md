# The raw-pair conic is reconstructed by the clean tenth

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), suppose the nonzero affine terminal marker shares an interior fixed host, stage 7 is clean, and stages 8 and 9 are raw at distinct nonzero clocks. Set \(S=X_6=X_7\), and assume \(d(S)=3S^3-15S^2+24S-4\ne0\). Then the unordered pair of raw clocks is rationally determined by \(S\) and \(y=X_{10}\). There is no missed exceptional denominator in this reconstruction. The original clean tenth always satisfies the same scalar driver equation as a paired clean ninth. Together with the raw-pair marker this gives three scalar equations in just \(t,S,y\). This is an exact structural theorem, not an exclusion of the remaining chart or a new unrestricted stage bound. Real ERK12 remains **19–20**.

## 1. Use the conic and the true paid columns

Let \(r=X_8,\ z=X_9,\ R=r+z,\ P=rz\). The [conic theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/README.md) gives \(A_{9,8}=0\). The [double-conic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit/README.md) gives \(H\ne0\). On either physical raw clock \(x\), the genuine amplitude is \(-F_1x^2(xd-n)/((S-2)H)\), where \(n=2S(3S^2-13S+18)\). In particular \(F_1\) and both \(xd-n\) are nonzero. There are six raw sites by stage 9, so physical10 is clean at a fresh clock \(y\notin\{0,2,S\}\).

Write the known symmetric conic as
\[
 cR^2+bRP+aP^2+sR+eP+f=0 .
\]
It contains \((n/d,0)\). As \(P\ne0\), the actual slope is
\[
 \sigma\coloneqq (R-n/d)/P .
\]
Substitution gives \(Q=c\sigma^2+b\sigma+a\) and \(N=-(2cn+sd)\sigma-bn-ed\), with \(dQP=N\). The replay factors their resultant in \(\sigma\), which has no zero outside the excluded \(S\) values and three quadratic polynomials of negative discriminant. Therefore \(Q\ne0\) at an actual pair. In particular
\[
 P=\frac{N}{dQ},\qquad R=\frac nd+\sigma P .
\]
The identity \((rd-n)(zd-n)=dP(d-n\sigma)\) gives the additional nonzero factor \(d-n\sigma\).

Use the two-donor algebra on \(1,x\) with \(x^2-Rx+P=0\); it represents both distinct physical raw donors without fixing their order. Let \(E_i^0\) be the added donor contribution for the three genuine grade-six conditions, before subtraction of the affine \(W\) contribution \(L_i(y)U\). Here \(U=-5x(x-1)(x-2)(x-S)\) is the original extra contribution to the driver after elimination of the five old paid columns. Put \(\Phi(x)=x^2-Rx+P\). The determinant on the two donor coordinates of \(E_0^0,U\) is \(5P\Phi(1)\Phi(2)\Phi(S)\), which cannot vanish. Therefore a single pair of scalar values on \(E_0^0,U\) fixes the entire functional given by the two extra taps. In particular write \(E_i^0=a_iE_0^0+b_iU\) for \(i=1,2\).

Let \(W_0(y)\) be the driver on the five old paid columns, and \(D_i(y)\) the base residuals after subtracting \(L_i(y)W_0(y)\). Each \(D_i(y)\) vanishes on \(0,2,S\) by the actual old clean rows. Hence with \(G(y)=y(y-2)(y-S)\) and \(W=W_{10}\), put
\[
 \omega\coloneqq (W-W_0(y))/G(y).
\]
After the first residual equation and the driver equation determine the two tap evaluations, the remaining original grade-six conditions are
\[
    \frac{D_i(y)-a_i D_0(y)}{G(y)}
       +(a_iL_0(y)+b_i-L_i(y))\,\omega=0,\qquad i=1,2 .
\]
No marker equation is used here. The exact conic substitution makes both coefficients of each equation have denominator proportional to \(T(S)d(S)(n\sigma-d)\), where \(T(S)=3S^2-15S+20\); no coefficient shares another factor. Their numerators are linear in \(\sigma\), of degrees three and one in \(y\), respectively.

## 2. Eliminate the driver and rule out a vanishing slope leader

The determinant of these two scalar equations in \(1,\omega\) has, after the permitted factor \(yT(S)d(S)(n\sigma-d)\), one factor \(j_0(S,y)+\sigma j_1(S,y)\). This determines the slope if \(j_1\ne0\). The replay checks the determinant identity exactly and computes the true \(y\)-resultant of \(j_0,j_1\). Outside the known real guards, the only possibilities for a common root are \(S=3\), \(S=5/3\), or
\[
                     3S^5-28S^4+117S^3-260S^2+288S-104=0 .
\]
Their true \(y\)-gcds give \(y=4\), \(y=0\), and \(y=(27S^4-141S^3+386S^2-462S+780)/262\), respectively. The \(y=0\) case violates freshness immediately.

For the two surviving cases use the [reverse placement theorem](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#5-in-the-shared-marker-case-the-final-seven-physical-slots-are-clean): the clean host peers are at 15 and 16, so the actual clean tenth is nonhost. Thus its original terminal marker gives
\[
 W=-\frac{2yP_\eta(ty)}{3P_\eta(2t)},\qquad
 P_\eta(Y)=D_5(Y)/(Y-\eta),\quad t=c_3.
\]
The true clean seventh gives \(K(t,S)=(8P_\eta(tS)-S^2T(S)P_\eta(2t))/(S-2)=0\). At the good places modulo 1697, the host reduces to 849 or 216; the irreducible quintic has a simple root \(S=756\). The midpoint is rational and the four other hosts are conjugate in the irreducible quartic for \(\alpha=66\eta-33\). In the quintic case the compositum with the quartic has degree twenty, since its degree is a multiple of both degrees and at most their product. Thus these are chosen places of the actual abstract coefficient fields, not samples of possible real clocks.

In every case the \(t\)-equation retains its true degree four and unit leader, so \(t\) is integral and all its residues are checked. The denominators of \(\omega\) remain units. At \(S=756\) the two equations for \(1,\sigma\), at this actual marker driver, have nonzero determinant in every residue field. This excludes them without any assumption that the actual \(\sigma\) is integral. At \(S=3,y=4\) a unit slope coefficient first makes the actual \(\sigma\) integral. The conic denominators and old guards remain units and the genuine raw-pair marker is nonzero in every residue field. That marker is formed by subtracting the quadratic interpolant of the three old original raw marker values and comparing the two remaining coefficients with those of \(V(x)(x-1)(x-2)(x-S)\). It is undivided in \(tx-\eta\) and must vanish on the true pair. This contradiction completes the proof that \(j_1\ne0\) throughout the stated chart.

## 3. Recover the scalar clean driver everywhere

Substitute the now proved \(\sigma=-j_0/j_1\) in both true equations. After clearing \(j_1\), each pair of coefficients has common divisor proportional to \(S(S-2)^2T(S)d(S)\Delta_i(S,y)\). The two factors \(\Delta_i\) have bidegree \((6,3)\) and are distinct; assuming either is nonzero without justification would miss a chart.

Their exact \(y\)-resultant factors, up to \(S,S-2,T,d\), into the already excluded quintic and one irreducible degree-thirteen polynomial in \(S\). In that characteristic-zero degree-thirteen field the exact \(y\)-gcd is linear. Recover its \(y\), evaluate \(j_0,j_1\), and substitute the true slope into the conic numerator \(N\). The replay checks \(j_1,Q\ne0\) and **\(N=0\) exactly** there. This gives the forbidden raw clock product \(P=0\), not a collision in a residue field. Thus at least one of the two \(\Delta_i\) is nonzero at every actual tuple.

Where either equation can be divided by its \(\Delta_i\), the resulting equations agree up to nonzero constants. The coefficient of \(\omega\) is proportional to \(SB_*(S,y)\), where \(B_*=-3S^2+2Sy+11S-5y-10\). Its possible common zeros with the constant coefficient require \(S=2,3,5/3\) or a quadratic of negative discriminant. The first is forbidden, \(S=5/3\) gives \(y=0\), and \(S=3\) gives \(y=4\), already excluded. Consequently \(B_*\ne0\), and substitution back into \(W_0(y)+G(y)\omega\) gives
\[
 W=-\frac{y^3 T(S)\{y(y-2)(2y-5)-S T(y)\}}{12S B_*(S,y)} .
\]
This is the driver from the earlier paired clean ninth, now for a different physical prefix. Its equality with the actual clean marker is
\[
 8S B_*(S,y)P_\eta(ty)
       -y^2 T(S)\{y(y-2)(2y-5)-S T(y)\}P_\eta(2t)=0 .
\]
Using \(K=0\), one can take the same two old-label divisions used to define \(R_1(t,S,y)\) in the [paired clean prefix](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-all-host-clean-seven-paired-nine-clean-ten-exit/README.md).

## 4. Three scalar equations, with the raw marker retained

The same undivided original raw-pair marker used at \(S=3\) is now a third necessary equation in \(t,S,y\), since the two true raw clocks are reconstructed by their sum and product. Its coefficient polynomials are recovered by first substituting the rational conic, then the actual slope. The replay verifies all removed factors are among the actual denominator and amplitude guards, or \(S,S-2,T,d\). The resulting equation has degree at most 5 in \(t\), 18 in \(y\) and 43 in \(S\). Thus \(K=R_1=0\) and the raw marker must hold simultaneously; no stage was removed from the tableau and no converse or full chart exclusion is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
