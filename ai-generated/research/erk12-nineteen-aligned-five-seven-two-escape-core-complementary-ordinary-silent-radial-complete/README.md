# The ordinary-silent complementary fifth-image multiclock case is impossible

**Theorem.** No real nineteen-stage explicit Runge–Kutta tableau of order twelve lies in the aligned full-spread two-escape multiclock core with \(Bv=0,\ \mu\ne0\). This covers both couplings, all terminal multipliers and both origin inventories. The new argument below treats the last radial case with \(R_3(0)\ne0\), clean seventh and two distinct nonzero raw clocks at 8,9. It and the joined proofs are exact written mathematics and arithmetic replays, not native Lean. The unrestricted real ERK12 interval remains **19–20**.

## 1. The actual paid equations determine the two raw clocks as one quadratic

Use the [corrected paid normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-seven-nine-corrected/README.md) and the [origin alias](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#3-the-original-origin-depending-on-the-intercept). Assume \(N_1(X)=\nu X\) with \(\nu R_3(0)\ne0\) and physical7 clean. Normalize \(t=c_3\ne0,\ X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), and \(S=X_6=X_7\notin\{0,1,2\}\). The normalized clean5 and7 labels are \(2,S\), and the old five paid columns at 3–7 have labels \(1,2,2,S,S\). Their first three nonzero raw labels are \(1,2,S\), with \(V=1,-4,S^2(2-S)\). The proof in the [clean-ninth exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-radial-nonzero-origin-fit-clean-seven-clean-nine-complete/README.md#1-the-original-paid-rows-and-radial-lower-marker) earns raw8 using only that earlier frame, before fixing a ninth-row status. In the new case both 8,9 are raw at distinct nonzero normalized clocks \(r,z\). The [original nonzero two-raw paid calculation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/README.md#1-obtain-the-actual-two-row-conditions) gives \(A_{98}=0\). Its algebraic proof uses just the old five columns, the shared genuine grade-six rows and the nonzero distinct raw-clock guards, not the marker, a later clean position, or the number of later raw sites. Those paid equations transfer unchanged here. So both raw donors have the same five-column base driver and do not need a mutual-tap correction.

Put \(U=(X-1)(X-2)(X-S)\) and \(\mathcal V=X[(S-4)X^2+6X-2S]/(2-S)+\kappa U\), with \(\kappa\ne0\) since \(\mathcal V(0)\ne0\). For \(F=X^5,X^2V,W\), let \(I_F\) be its old-donor base advance. The clean5 and7 base reads fix its affine \(L_F\); the three old raw reads recover the quadratic part \(P_F^0\) of its cubic multiplier. On the uniform raw profile define
\[
     \Phi_F=\{I_F-s_F-W_0L_F-\mathcal VP_F^0\}/U,
             \qquad s_F=X^6/6,\ 0,\ 0 .
\]
This is exact polynomial division by three actual anchor factors, making \(\Phi_F\) degree at most three. The remaining cubic-multiplier coefficient, shared by both new raw rows, is \(\Phi_F(r)/\mathcal V(r)=\Phi_F(z)/\mathcal V(z)\).

The coefficient matrix of \(\mathcal V,\Phi_{X^5},\Phi_{X^2 V},\Phi_W\) in monomial order through degree three therefore annihilates the difference between \((1,r,r^2,r^3)/\mathcal V(r)\) and \((1,z,z^2,z^3)/\mathcal V(z)\). The first three rows have rank three: their fourth signed cofactor, after clearing the known old interpolation denominators, is a nonzero constant times
\[
             S^3\kappa^2(S-2)(3S^2-13S+18).
\]
This is nonzero by the prior guards and the negative discriminant of the last factor. Let \((k_0,k_1,k_2,k_3)\) be their signed cofactor vector. The displayed difference spans their kernel. It satisfies the second-order recurrence with sum \(r+z\) and product \(rz\); its determinant \(k_1^2-k_0k_2\) is nonzero, since it is a nonzero square multiple of \((r-z)^2/(\mathcal V(r)\mathcal V(z))\). Hence the pair is recovered as
\[
 r+z=\frac{k_1k_2-k_0k_3}{k_1^2-k_0k_2},\qquad
 rz=\frac{k_2^2-k_1k_3}{k_1^2-k_0k_2}.
\]
Denote the denominator and numerators after removing their verified common nonzero factor by \(\Delta,\Sigma,\Pi\). These are actual identities, not a generic-coordinate assumption on the pair.

## 2. The lower marker leaves two finite scale blocks

The \(W\) base polynomial is affine in the receiving head \(V\). Write \(W_0(X,V)=W_0(X,0)+V w_v(X)\) for it in this paragraph. The effective multiplier \(M_2+k w_v\), with \(k=-3D_5(2t)/4\ne0\), is quadratic, vanishes at 2 and \(S\) by comparing the early raw and clean sites at each label, and is fixed at 1 by the old raw marker; hence it is \(m(X-2)(X-S)\) for the recovered scalar \(m\). The clean7 marker is \(B(S,t)=0\), where
\[
     B(S,t)=\{D_5(tS)-kW_0(S,0)\}/(S-2).
\]
On \(B=0\) the base raw marker is equivalent, at \(r,z\), to \(E(X)=0\), where \(E\) is the quotient of
\[
 D_5(tX)-kW_0(X,0)-m(X-2)(X-S)\mathcal V(X)
\]
by \(U\). Off \(B=0\), the exact remainder is \((X-1)(X-2)B/(S-1)\), which the replay checks directly. Each of the divisions just stated uses only prior old-label guards. Write \(E=E_0+E_1X+E_2X^2\). Since \(r,z\) are distinct roots, it follows without dividing by \(E_2\) that
\[
       \Delta E_0-\Pi E_2=0,\qquad
       \Delta E_1+\Sigma E_2=0 .
\]
This includes the case that the marker quotient is identically zero. Clearing known denominators gives two polynomials \(P_0,P_1\), each quadratic in \(\kappa\), with \((S,t)\)-degrees \((9,5),(8,5)\).

Let \(J=\operatorname{Res}_\kappa(P_0,P_1)\). Its outer projection \(\operatorname{Res}_t(B,J)\) has degree 215 in \(S\). Apart from factors at \(0,1,2,4\) and three real-root-free quadratics, it has precisely rational factors of degrees 43 and 60. The old guards remove \(0,1,2\). At \(S=4\) the genuine \(B,J\) specialize to degrees 4 and 19 and have constant exact gcd. Every remaining \(S\) is integral at the good prime 1609, since the product of the two remaining factors keeps full degree and squarefree reduction. The \(t\)-gcd is linear with the \(B\) degree-five leader a unit, and then the \(\kappa\)-gcd is linear with each \(P_i\) degree-two leader a unit. Thus both unknowns are integral at the same place.

**Degree 60.** Its exact factor divides \(\operatorname{Res}_t(B,\operatorname{Res}_\kappa(P_0,\Delta))\). At each of its six residue factor fields the \(t\)-gcd for this virtual projection is the same linear factor as for the true projection, and simple in \(B\). Because \(B\) has its full leading coefficient, a finite exact common \(t\) for the virtual projection exists, is integral, and equals the actual \(t\) by unique simple lifting. At that exact \(t\), \(P_0\) has its full quadratic leader. The virtual \(\Delta=0\) has the same linear residue root as the original \(\kappa\)-gcd, simple in \(P_0\). Thus the same argument identifies it with actual \(\kappa\), proving \(\Delta=0\) in characteristic zero, contrary to the distinct raw labels. A residue-only singularity would not suffice.

**Degree 43.** Here \(\Delta\) is a unit. The reconstructed two original raw clocks are integral roots of the actual monic quadratic from §1. The replay splits this polynomial in a degree-two residue extension, and checks both possible orders and all old-label and denominator guards. Frobenius symmetry covers every root of each scale factor.

## 3. The actual tenth fails in the regular block

In each regular residue case independently invert the five-old input matrix, then recover the three grade-six cubic multipliers from the four raw anchors \(1,2,S,r\), verifying their coefficient equations at \(z\) too. The actual tenth residual equations consist of these three grade-six advances and the genuine original marker. After eliminating the old five taps each is affine in the two new taps. The matrix whose columns are the base residual and the two tap coefficients has a kernel vector with first coordinate one. Its four three-row minors must vanish.

All base residuals vanish on \(1,2,S,r,z\) in the raw receiver status and on \(2,S\) in the clean status. These are old same-kind labels with base rows, since the adjacent raw tap is zero; raw and living distinctness excludes those roots from the actual tenth. Divide by the corresponding monic products, with no removal of a numerical origin. Before division each minor has degree at most seven: its base column has degree at most six and its two affine tap columns have proportional slopes. In every regular residue slot the first deflated minor keeps the full possible degree, two for raw and five for clean. The other three have degree one and four respectively. Their gcd is constant. The full degree of the first minor forces integrality of any actual receiver clock; the contradiction uses no unknown tap integrality. This excludes the final nonzero two-raw chronology.

## 4. The exhaustive join

If \(N_1=0\), use the [zero-coupling proof](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md) or the [nonzero-coupling proof](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-coupling-zero-marker-exit/README.md). For nonzero \(N_1\), the [square identities](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-marker-square-veto/README.md) require a nonconstant affine multiplier. Its nonzero intercept is excluded by the [zero-coupling proof](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-intercept-complete/README.md) or the [coupled affine proof](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-coupling-affine-intercept-exit/README.md). Thus any remaining case is radial \(N_1=\nu X\ne0\). If \(R_3(0)=0\), the [coupled](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-coupled-radial-origin-root-complete/README.md) and [uncoupled](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-zero-intercept-origin-root-complete/README.md) origin-root proofs exclude it.

If \(R_3(0)\ne0\), a raw seventh is excluded by the [two raw](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-two-raw-forward-exit/README.md), [two clean](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-two-clean-forward-exit/README.md), [distinct mixed](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-distinct-mixed-forward-exit/README.md), and [equal mixed](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-raw-seven-equal-mixed-forward-exit/README.md) proofs. A clean seventh forces a raw eighth by [the paid cutoff](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-radial-nonzero-origin-fit-clean-seven-clean-nine-complete/README.md), which also excludes a clean ninth. Thus ninth is raw. If either raw clock is zero, the [origin8 proof](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-radial-nonzero-origin-fit-clean-seven-origin-eight-raw-nine-complete/README.md) or the [origin9 zero-tap transfer](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-clean-seven-origin-nine-zero-tap/README.md) excludes it. Otherwise the two raw labels are distinct and nonzero, exactly the new argument above. This exhausts both couplings in the stated \(Bv=0,\mu\ne0\) multiclock core, without a claim concerning other width-nineteen charts.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
