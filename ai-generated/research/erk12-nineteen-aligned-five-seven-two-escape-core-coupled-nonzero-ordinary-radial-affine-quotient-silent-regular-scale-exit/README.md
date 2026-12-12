# Exclude the regular scales of the distinct silent affine inlet

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), assume literal stage 1 is \(h\)-silent and \(M_3=XM_2\) with \(M_2\) genuinely affine. Then the physical scale \(t=c_3\) is a zero of the explicit squarefree degree-472 guard polynomial \(G\) below. This guard is a finite candidate set, not an assertion that its roots occur. The two linear factors \(t,4t-1\) and the quartic factor of \(D_5(2t)\) are already forbidden by \(tD_5(2t)\ne0\). No other exceptional field is excluded here. In particular the unrestricted real ERK12 interval is still **19–20**. This is a written characteristic-zero argument plus an exact replay (python-flint), not native Lean.

## 1. Recover the late pair without adjoining its two labels

The [silent chronology](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-distinct-inlet-chronology/README.md) and [common-clock exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-distinct-same-ninth-exit/README.md) leave exactly distinct harmonic sixth/seventh \(S,L\), and distinct nonzero nonharmonic eighth/ninth \(y,z\) without an intervening tap. The normalized coordinates are \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\). Use the same \(A=D_5(2t), B=D_5(t), \rho=(16B-5A)/(3A), P=-4D_5(tX)/(3A)\), \(m=\frac13+(A+4B)(X-2)/(3A)\), \(D=-3(X-\rho)\), \(N=(12P+X^3(3X^2-15X+20))/(X-2)\), \(f=X^2(2-X)\), and true marker \(W=P-mV\) as in the [finite-scale reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-finite-scale/README.md). In particular \(DV=N\) on both old base receivers. Include \(N(\rho)\) in the guard, *before* using division by \(D\) there. Denote the unused harmonic root by \(r\), and set
\[
 j=(264t^5r)^{-1},\quad e=j(20t-3/2-1/r),\quad Q=X^2-eX+j=(X-S)(X-L),
 \quad Q_2=Q(2),\quad \xi=(e-2)/j,\quad \gamma=20-8e+3j.
\]
Writing \(a=-2112t^5/A,\ J_1=a(X-r)\), the exact harmonic factorization is \(N-fD=(X-1)QJ_1\). Thus at both older receivers \(D\ne0,\ X\notin\{1,S,L,r\}\), since otherwise \(V=f\), and the active paired label 2 is already full. Also \(j,Q_2\ne0\). The separate silent literal origin is not any of the old labels used below.

Apply only the [old secants](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-distinct-ninth-exit/README.md#2-reduce-the-two-square-equations-to-a-cubic-independent-of-the-pole), not its active-origin square. For \(\pi=yz,\ s=y+z\) and \(\mathcal T=X^2-sX+\pi\) these give
\[
 s=2+\xi\pi,\qquad
 (\alpha+\xi\beta)\pi=r(\beta+2\alpha),\qquad
 \alpha=12\rho-\gamma a-12(2+r),\quad \beta=\gamma ar+24r.
\]
The singular second-secant denominator is expressly retained in \(G\). Elsewhere use the indicated expression for \(\pi\). Let \(g=V-f\) and let \(Z_*\) denote \(X(X-1)Q/g\) at \(y,z\). There \(Z_*=XD/J_1\); the second slope identity says \(Z_*=\zeta(X-2)+\gamma/4\) with the same \(\zeta\). Thus \(XD-J_1(\zeta(X-2)+\gamma/4)=(-3-a\zeta)\mathcal T\). Evaluating at 2 recovers \(\zeta\) without a division by \(\pi-2r\):
\[
 \zeta=\left[6(2-\rho)/a+(2-r)\gamma/4\right]j/(\pi Q_2)-3/a .
\]
Indeed \(\mathcal T(2)=\pi Q_2/j\ne0\). The old ratio \(D_0/D_+\) at both receivers is \(\chi=1-3j/(2\pi)\). The [original second ratio](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-silent-fixed-exit/README.md#3-recover-both-original-heads-and-the-square) is
\[
 Q_2 K/D_+= \frac{2Z_*-\gamma/2}{X-2}-\frac23 D_0/D_+-3e+\frac32j+\frac{14}{3}.
\]
Therefore the actual calibrated coefficients are \(\ell_+=Q_2/(2\zeta-\frac23\chi-3e+\frac32j+\frac{14}3)\) and \(\ell_0=\chi\ell_+\). The denominator for \(\ell_+\) also enters \(G\). All quantities so far are symmetric in \(S,L\) and \(y,z\).

## 2. Two original square pivots and a quadratic for the tenth clock

At physical tenth the two potential extra donors are exactly \(y,z\), both with their old base driver \(W_0\). Their driver rebates are \(\Delta_x=5(x-2)g(x)/4\). If their original normalized taps are \(\tau_y,\tau_z\), set \(A_d=\sum\tau_x\Delta_x\), \(B_d=\sum x\tau_x\Delta_x\). The [actual compensated combined equation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#3-a-compensated-commutator-controls-the-ninth-tap) gives \(B_d=XA_d\); the true lower marker gives \(12 A_d=(X-2)(N-DV)\). Consequently every affine donor multiplier can be evaluated at \(X\) and multiplied by \(A_d\). This extrapolation is just the two original tap moments, not a replacement of the physical rows.

For the old sum test, the extra donor coefficient before the \((X-2)\ell_+\) rebate, divided by \(\Delta_x\), is \(4(x-1)/5\). For the first test, the corresponding ratio is \((4Z_*+2-e)/5\). To see the latter, the corrected old interpolation of \(x^5\) along \(V=f(x)\) has error \(x(x-1)(x-2)Q\): it is monic of degree five and vanishes at those five labels, including the zero of all corrected inputs. The coefficient of the fifth paid column \(x^4+(x-1)V/5\) is then \(5(e+3)/4\), since that column contributes leading coefficient \(4/5\) along \(f\). The two earlier heads at 2 force the interpolant's \(V\)-coefficient to vanish at 2, so its \(V\)-coefficient is \((e+3)(x-2)/4\). The first-test driver correction contributes \(5(x-2)/4\) and has zero harmonic error. Dividing this full donor residual by \(5(x-2)g(x)/4\) gives the stated ratio. Hence the two affine multipliers including rebates are
\[
 M_+=4(X-1)/5-\ell_+(X-2),\qquad
 M_0=(4\zeta/5-\ell_0)(X-2)+(\gamma+2-e)/5.
\]
Put \(J=(X-1)QJ_1\) and \(L_c=M_0-\chi M_+\). The pinned formula for \(K\) gives
\[
 \frac{K}{X-2}=-\frac{X^2(X-1)Q}{3Q_2}+\widehat K_V g,\qquad
 \widehat K_V=\frac{14-3X^2-3X}{12}
             +\frac{(X-1)((3X-7)Q_2+Q)}{3Q_2(X-2)} .
\]
The last division is exact polynomial division in \(X\). Subtract \(\chi\) times the calibrated sum row from the first calibrated row. After canceling only the unavailable label \(X=2\), the pure base difference is \(-j\mathcal T\,g/(4\pi)\). Its donor contribution is \(L_c A_d/(X-2)\). This gives the first true head identity below. The calibrated sum row on its own gives the second:
\[
\begin{aligned}
 D_g\,g &= \pi L_c J,\qquad D_g=3j\mathcal T+\pi D L_c,\\
 C_+\,g &= (X-1)Q E_+,\qquad C_+=2X(X-2)+12\ell_+\widehat K_V+D M_+,\qquad
 E_+=4\ell_+X^2/Q_2+J_1 M_+ .
\end{aligned}
\]
They imply \(D_g V=V_g=f D_g+\pi L_cJ\) and \(C_+V=V_+=fC_++(X-1)QE_+\), respectively. Both identities hold on the original row even where either coefficient of \(V\) is zero.

Cross-multiplication and cancellation of the common known old factors give \(B_{10}(X)=0\), with
\[
 B_{10}=3j E_++\pi L_c\,L_B,\qquad
 L_B=\frac{4\ell_+ X^2 D/Q_2-(2X(X-2)+12\ell_+\widehat K_V)J_1}{\mathcal T}.
\]
The numerator of \(L_B\) vanishes at \(y,z\) by their actual no-tap calibrated sum row, multiplied by \(D\) and using \(Dg=J\) there. Division by the monic \(\mathcal T\) is exact also in the universal algebra in the replay. The quotient is at most affine, making \(B_{10}\) at most quadratic. For the preceding cancellations, the norms of \(D_g(1),D_g\bmod Q,D_g\bmod\mathcal T\) are guard factors. Outside their zeros every tenth at one of \(1,S,L,y,z\) would reproduce that older padded \(V\), by \(D_gV=V_g\). The marker restores the same \(W\); equivalently the two tap moments uniquely fix the taps since the two donors differ and their rebates are nonzero. Local rank forbids the duplicate. There is no new-clock pivot division in this deduction. Include the leader of \(B_{10}\) in \(G\) before making \(B_{10}\) monic.

## 3. Separate the exceptional scales from one regular scale field

The actual silent square is \(V^2=V\mathcal R+q(P-mV)\), with \(q=kL_1+uL_2,\ L_1=-3X/2,\ L_2=X-2,\ k=V_5\). Its true cubic \(\mathcal R=R_0+kR_1+uR_2\) is fixed by the old \(1,2,S,L\) anchors. Convenient formulas are
\[
\begin{aligned}
 R_0&=f-4(X-1)Q/Q_2,\\
 R_1&=\frac{X-1}{3(X-2)}
 \left[-\tfrac32X(3X-7)+Q\left(-\frac3{Q_2}
       +\frac{15/2+3Q'(2)/Q_2}{Q_2}(X-2)\right)\right],\\
 R_2&=(X-1)(3X-7+Q/Q_2)/3 .
\end{aligned}
\]
These have the exact \(1,2\) values \(1,-4\) for \(R_0\), zero for \(R_1,R_2\), and at \(S,L\) the two correction values \(-L_i w_h/f\), where \(w_h=X^2(X-1)(3X-7)/3\). Solve for \(k,u\) using the two coefficient equations modulo \(\mathcal T\) in
\[
 N^2-NDR_0=\sum_{i=1,2}(k,u)_i\,[ND R_i+L_i D(PD-mN)] .
\]
Its determinant is an additional \(G\) guard; no use is made of a silent-origin square.

Each of our two head identities gives the necessary cleared square for an original tenth:
\[
 V_i^2-V_i I_i\mathcal R-q I_i(P I_i-mV_i)=0,\qquad
 (I_i,V_i)\in\{(D_g,V_g),(C_+,V_+)\}.
\]
Indeed this is just \(I_i^2\) times the true square, substituting \(I_i V=V_i\). It remains necessary even at a zero pivot. Both polynomial expressions have degree at most ten, and the replay verifies exact division by \((X-1)Q\mathcal T\), yielding degree-five \(U_g,U_+\). All the canceled labels are already excluded for an actual tenth by §2. In particular the simultaneous use of the pivots does not require the same nonzero pivot on all specializations.

Perform this computation in the cubic algebra over \(\mathbb Q(t)\) adjoining \(w=2/r\) by the monic polynomial
\[
 w^3-(40t-3)w^2-4(4752t^5-5280t^4+1800t^3-240t^2+1)w-2112t^5 .
\]
For each \(U_i\) take its quadratic norm modulo monic \(B_{10}\) (also \(\operatorname{Res}_X(B_{10},U_i)\)), then its norm in the cubic \(w\) algebra. The two reduced rational scale norms have degrees \(371/425\) and \(457/471\) in numerator/denominator. Their primitive numerator gcd is the single irreducible degree-301 polynomial \(F\) verified by the replay. In particular the degree-35 factor of the first norm, which also divides the new-clock pivot singularity norm, is not a surviving scale field. The joint gcd has no common factors with the norms for a tenth colliding with \(0,2,r,1,S,L,y,z\) or \(D_g=0\).

Define \(G\) to be the primitive squarefree lcm of the numerators and denominators of the fourteen listed inversion determinants in the replay, including \(N(\rho)\) and all old-clock pivots. Every other arithmetic division is by a nonzero rational constant or a monic polynomial in \(X\); \(t^{-1}\) is covered by the reciprocal-root determinant. The replay verifies that every final norm denominator has squarefree part dividing \(G\). It prints the 17 irreducible factors of \(G\) by degree, polynomial hash prefix and source guard positions, so equal-degree factors are not conflated. These are *coarse* guards: a norm can vanish from a different harmonic component, even if the physical component is regular there. Such scales are not dropped. For an actual scale outside \(G\), all inversions are valid by specialization of the multiplication matrices, and the physical \(w\) and \(X_{10}\) induce evaluations of the two finite algebras. The true vanishing squares force each norm to vanish (a unit cannot evaluate to zero). Hence its scale would be a root of \(F\).

## 4. Exclude the entire degree-301 field at one good place

Work in the abstract field \(\mathbb Q[t]/(F)\). The irreducible \(F\) has full degree and a simple root \(t=15\) at \(p=113\); \(G\) is nonzero there. For any actual real embedding, transport its scale and algebraic reconstructed coordinates through an isomorphism over this abstract field and extend the chosen place to their field. A unit-leading polynomial makes an actual coordinate integral before a residue check; a residue guard is not used to exclude an unproved nonintegral coordinate.

The unit-led old harmonic cubic has three simple residue roots. In its three components the gcd of the two true square residuals and the tenth quadratic is constant except at \(r=3\), where it is \(X-54\). Both quadratics for the earlier unordered pairs split simply there, with \(\{S,L\}=\{84,20\}\) and \(\{y,z\}=\{76,37\}\). This accounts for both chronological orders of both pairs. All guard and reconstructed coefficient denominators for this match are units. At the actual tenth, the original three-row subsystem has unit determinant, recovers the same \(V\) as the \(D_g\) pivot, and fixes the two original taps. The [old original five-input inverse](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-distinct-same-ninth-exit/README.md#2-the-tenth-geometry-is-independent-of-the-silent-square-coefficients) is recovered with the now-known \(k=V_5\); \(k+4\) is a unit. The two prior affine-line peers at 2 may be used virtually in the original grade-six interpolation only, not to replace the actual grade-seven calibration rows.

At actual eleventh, use the same three grade-six equations and lower marker, now with three actual donors. Off the filled label 2 divide head and constant columns by \(X-2\), scaling donor unknowns by \(1/(X-2)\). The two columns are exactly divisible because the two earlier heads at 2 solve the base equations. Pay one donor with nonzero driver rebate and subtract constant multiples of it to leave the other two donor columns constant with zero marker entry. The coefficient determinant and Cramer head numerator have degrees at most two and five: head, surviving donor, constant have respective degrees \(2,1,5\), while the corresponding marker bounds are \(1,0,4\). The checked residue retains degrees \(2,5\) and coprimality. Thus there can be no singular actual eleventh: the unit-leading determinant and simultaneous Cramer-numerator zero would give a common residue root. The original cleared square has degree at most ten; pad each of \(1,S,L,y,z,X_{10}\) with zero new taps to factor its six distinct roots exactly. At each, the unit system excludes the repeated actual clock. The residual quartic retains full degree and is irreducible at the chosen place. An actual eleventh is therefore integral and must reduce to one of all four simple roots in the degree-four residue extension. At these points the original system recovers the integral actual eleventh head, driver and taps.

Finally calibrate the [three genuine grade-seven rows](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-silent-paired-origin-first-exit/README.md#2-the-genuine-grade-seven-tests-calibrated-by-nine-actual-rows), including the \( \Psi(tX)\) direction, at the nine actual rows \(3,\ldots,11\). The scalar input \(X^6\) is corrected to vanish at physical2; all three inputs vanish there and at the silent literal origin, so their advances depend only on the recovered old inverse and the actual later taps. The calibration matrix has unit rank nine in all sixteen residue cases. Use the actual donor drivers, not their old prescribed-base values, in the third grade-six row and grade-seven corrected input. At twelfth the old three equations, lower marker and the two pure grade-seven equations have an augmented minor of degree at most eleven. After subtracting three proportional donor columns with zero resulting marker entry, the degrees of head, surviving donor and constant are bounded by \(4,2,7\), with marker bounds \(2,0,5\); these give the claimed cap. Its exact old factors are the seven older single labels \(1,S,L,y,z,X_{10},X_{11}\), and a double at the filled label 2 by vanishing of both head and constant columns. At the seven singles the original equations have unit rank five, so no actual repeat is allowed. Otherwise the residual degree-at-most-two determinant has full unit leader, and an actual twelfth is integral.

Retain the three grade-six rows, marker and scalar grade-seven row as a five-row subsystem. Its Cramer head identity yields another necessary cleared square even at a singular new root. Its reduced gcd with the residual determinant is \(X-X_{11}\) in all sixteen cases. At that residue the subsystem determinant and derivative of its cleared square are units. The actual earlier \(X_{11}\) is an exact root of this same cleared square by padding; it is the unique root in that residue, by dividing the difference of values at two roots by their difference and reducing to the nonzero derivative. A twelfth cannot be that earlier clock, so the last residues are impossible. This exclusion uses only one chosen place of the irreducible scale field, but checks every extending residue choice of the actually reconstructed stages. It leaves precisely the coarse guard domain for further work.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
