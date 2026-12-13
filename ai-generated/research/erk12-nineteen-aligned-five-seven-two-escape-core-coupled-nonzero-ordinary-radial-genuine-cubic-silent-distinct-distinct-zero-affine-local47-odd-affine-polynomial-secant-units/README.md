# Paid odd affine old secants: genuine polynomial transport through a zero late product

**Proposition.** Retain the original paid regular real zero-affine \(F\) chart at a place over \(47\), with integral \(t,r\), unit \(t\), odd-degree finite residue field of \(\mathbb Q(t,r)\), and filled residue off the fixed marker. Suppose the actual harmonic polynomial \(m\) and monic old quadratics \(Q,\mathcal T\) have integral coefficients. Then \(K,r,Q(0),a_{\rm old}\) and \(f(r)\) are units, and the actual old late-product coefficient \(l\) cannot have positive valuation. If either \(Q(2)\) is a unit or \(\pi\) is a nonunit, \(l\) is a unit. A pole of \(l\) instead forces \(\bar Q(2)=0\), \(\bar{\mathcal T}=(X-\bar r)(X-2)\), and \(\bar \pi=2\bar r\). No square-coefficient or old-label residue separation is needed for these implications. Nonintegral \(m,Q,\mathcal T\), a filled residue on marker, or even residue degree are outside this scope. The unrestricted ERK12 interval is **19–20**. Source-only proof, using the pinned and observed finite selector once, not a new replay.

## 1. Which of the old parameter guards are automatic

Use the [original parametrization](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#1-obtain-a-safe-head-formula-before-using-any-square): \(A=D_5(2t)\), \(B=D_5(t)\), \(R=A-2B\), \(f(X)=X^2(2-X)\),
\[
 H_0(X)=2+(3-40t)X+h_2 X^2+h_3 X^3,\quad
 K=3A\kappa+h_3,\quad
 K(X-r)Q=H_0-(K-h_3)f,\quad a_{\rm old}=4K/A .
\]
Here \(\kappa\) is the quadratic coefficient of the original \(m\). Off the filled marker means exactly \(\bar A\ne0\), so the hypotheses give integral \(K\). The constant coefficient of the true harmonic identity is
\[
                       K r j=-2,\qquad j=Q(0).
\]
All three factors are integral, so all three are units; \(a_{\rm old}\) is then a unit too. This removes \(r=0\) as a residue and removes any separate leading-coefficient unit assumption. It does not assert \(A\) would remain a unit on a filled-marker collision.

If \(\bar r=2\), then \(H_0(r)=(K-h_3)f(r)\) reduces to zero by the true identity, without division by \(2-r\). Now \(H_0(2)=-80t Q_t\), where \(Q_t=528t^4-528t^3+180t^2-24t+1\). Its residue factorization is
\[
                 \bar Q_t=11(t+14)(t+9)(t^2+23t+45).
\]
The quadratic has discriminant \(20\), a nonsquare in \(\mathbb F_{47}\), and remains irreducible in an odd-degree extension. Consequently the only possibilities are \((\bar t,\bar r)=(33,2),(38,2)\), both impossible by the [actual complete initial-form proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete/README.md), which includes all valuation extensions with these residues. This is not an invocation of the different theorem for an exactly equal characteristic-zero root \(r=2\). Thus \(f(r)\) is a unit. Independently, evaluating the true cubic factorization at \(X=2\) gives \(K(2-r)Q(2)=H_0(2)\). In this odd affine scope, therefore, \(\bar Q(2)=0\) is equivalent to \(\bar t=33\) or \(38\); it does not force \(\bar r\) rational.

## 2. Keep the exact secant as an equality of polynomials

The actual late labels are distinct, nonzero, and satisfy the original safe secant
\[
 XD=J_1 Z_*,\quad Z_*=\zeta X+\beta,\quad \beta=\gamma/4-2\zeta,\quad
 J_1=a_{\rm old}(X-r),\quad \gamma=20-8e+3j
\]
at both old sites; here \(Q=X^2-eX+j\) and \(D\) is the original affine late marker coefficient. Its coefficients are integral because \(A\) is a unit and the true \(\kappa\) is integral. Hence the exact polynomial \(XD-J_1Z_*\), of degree at most two and leading coefficient \(l=D_X-a_{\rm old}\zeta\), equals \(l\mathcal T\) over the true field. This includes a zero polynomial without any division by \(l\). With \(\mathcal T=X^2-(2+\xi\pi)X+\pi\), \(\xi=(e-2)/j\), the polynomial coefficients give
\[
 \pi l=a_{\rm old}r\beta,\qquad
 D-\zeta J_1=l(X-2-\xi\pi)+a_{\rm old}\beta,\qquad
 rD(r)=l\mathcal T(r).
\]
The last equality follows by evaluating the first polynomial identity at \(r\). None of these three needs a unit \(\pi\), or any difference of the two old residue clocks.

If \(v(l)>0\), then \(\zeta=(D_X-l)/a_{\rm old}\) is integral and \(\bar\beta=0\) by the constant identity, since \(\pi\) is integral and \(a_{\rm old}r\) a unit. Reduction gives \(\bar D=\bar\zeta\,\bar J_1\) by cancellation of the polynomial \(X\), not inversion of \(X\) in the old late quadratic quotient. The [small-locus proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-small-locus/README.md) derives exactly its two equations from this proportionality, using only the now-paid units \(A,K,r,f(r)\) for the subsequent residue coefficient comparisons. If \(\bar r=1\), those equations force \(\bar t=32\), excluded by the [true \((32,1)\) proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-double-pole-thirty-two-one-complete/README.md). For all other \(\bar r\), the [pinned observed selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-factor-selector-api-fix/replay.observed.txt) for those same two residue equations leaves only three irreducible \(t\)-factors of respective degrees \(2,4,6\) under the tests \(t,A,r,r-1,r-2,K\ne0\). The selector never tests \(\pi\); we invoke it on those two equations and exactly its recorded guard list, not the original proposition with a \(\pi\)-unit assumption. No element of an odd-degree finite residue field has any of these even minimal degrees. Thus \(v(l)>0\) is impossible above, independently of \(\bar\pi\).

If \(l\) has a pole, so does \(\zeta=(D_X-l)/a_{\rm old}\); divide the exact polynomial identity by \(\zeta\). In residue \(D/\zeta=0\), \(Z_*/\zeta=X-2\), and \(l/\zeta=-\bar a_{\rm old}\). Thus \(\bar{\mathcal T}=(X-\bar r)(X-2)\), so \(\bar\pi=2\bar r\ne0\). The exact \(\mathcal T(2)=\pi Q(2)/j\) then forces \(\bar Q(2)=0\). This shows both stated sufficient conditions for \(l\) to be a unit, and accounts for its remaining possible pole without treating a zero residue denominator as an exact zero.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
