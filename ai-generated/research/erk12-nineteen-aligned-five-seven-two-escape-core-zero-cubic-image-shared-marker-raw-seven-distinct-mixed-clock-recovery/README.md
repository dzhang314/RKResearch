# In the distinct mixed pair, the next clean clocks fix the last raw clock

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), a nonzero affine terminal marker sharing an interior fixed host, and raw physical7, stages 8 and 9 consist of one clean site and one nonzero-clock raw site. Stage 10 is clean. If their clocks are distinct, the original adjacent tap is zero and one may interchange those two physical stages. In this distinct case the early clean clocks \(a\) (the clean member of 8/9) and \(y=X_{10}\) determine the last raw clock \(b\) and the harmonic sum and product \(S+R,SR\) rationally, with every denominator justified below. This does not exclude the distinct chart. The only equal-clock arrangement still open is raw8 followed by clean9. Unrestricted real ERK12 remains **19–20**. This is an exact original-row reduction, not native Lean.

## 1. Earn the physical chronology, without using the raw marker

The [raw-seventh inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#1-the-actual-fresh-seventh-row) gives the harmonic labels \(S=X_6,R=X_7\), with \(V_S=f(S),V_R=f(R)\) for \(f(X)=X^2(2-X)\), and \(S,R\) nonzero and distinct. The four raw-\(V\) sites at 3,4,6,7 use four of the five allowed sites. By the [shared-marker two-clean exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-two-clean-complete-exit/README.md), exactly one of 8 and 9 is raw. Stage 10, and the two remaining early sites 11 and 12, are clean.

The [compensated commutator](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#3-a-compensated-commutator-controls-the-ninth-tap) uses the original paid inputs and their affine sixth-order calibrations, not the zero terminal marker. As in the [same shared-marker transfer](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-two-clean/README.md#1-marker-independent-forward-calculations), a distinct eighth/ninth pair has \(A_{98}=0\). Thus each uses only the five previous paid columns and the usual earlier correction, and interchanging the simultaneous row and column labels preserves strict lower triangularity and all elementary weights. If the clocks coincide, the common clock is nonzero because the clean one is fresh. If the raw clock in a distinct pair were zero with \(V\ne0\), the original \(F_+=X^5+X^2V\) calibration there would have zero residual and nonzero coefficient \(-V^2/12\). It would force slope zero, while the fresh clean clock \(a\ne0,2\) gives slope \(2(a-2)^2/T(a)>0\), with \(T(X)=3X^2-15X+20\). This excludes numerical origin in either physical ordering. For equal clocks, the [clean-first exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-paired-clean-first-exit/README.md) already leaves only the raw-first arrangement.

## 2. The two mixed clocks fix the harmonic pair

Retain distinct \(a,b\), with \(a\notin\{0,2\}\) and \(b\notin\{0,1,2,S,R,a\}\). Write \(e=S+R,\ h=SR,\ q_2=4-2e+h\); \(q_2=(2-S)(2-R)\ne0\). The actual five paid columns give the uniform amplitude
\[
 \mathcal V(X)=f(X)-4(X-1)(X^2-eX+h)/q_2 .
\]
The two actual calibrations of \(F_+\) agree. With the raw calibration formula \(\ell_+(b)=2b(b-2)^2/(\mathcal V(b)+bT(b))\) from the paid-frame proof, this gives
\[
 V_b=\frac{b(a-b)(3ab-8a-8b+20)}{(a-2)^2}.
\]
Its equality with \(\mathcal V(b)\) is linear in \(h,q_2\) and gives
\[
 h=2b+\frac{V_b-f(b)+2b(b-1)}{2(b-1)(b-2)}q_2,\qquad e=2+(h-q_2)/2 .
\]
Substitute these relations in the original \(F_0=X^5\) slope equality. Its nonzero prefactor is \(3(a-b)/(4a(b-1)(b-2)T(a))\); the remaining equation is
\[
 \mathcal A(a,b)q_2+4(a-2)^2(b-1)(b-2)=0,
 \qquad
 \mathcal A(a,b)=(a-3)(a-4)b^2+(a^2+4a-20)b-8(a^2-3a+1).
\]
The constant is nonzero. Thus \(\mathcal A\ne0\), and \(q_2,h,e\) are recovered with no rank-loss alternative.

## 3. The actual clean tenth fixes the last raw clock

Let \(y=X_{10}\notin\{0,2,a\}\). Eliminate the original five paid columns and normalize the extra two columns by their nonzero \((X-2)(V-f(X))\). Both have base \(W_0\), since the adjacent tap is zero. In the original \(F_*=\tfrac32F_++W\) equation, the clock-weighted normalized sum must equal \(y\) times the normalized sum. In the \(F_+\) equation the coefficient of this sum is \(y-1-\tfrac54\ell_+(a)(y-2)\). If it vanished, the base residual would vanish and the clean calibration at \(y\) would coincide with the one at \(a\); then the same coefficient would be \(y(y^2-6y+10)/(2T(y))\ne0\). Hence the sum is uniquely recovered. Its driver gives
\[
 W_{10}=-\frac{y^4 T(a)(y^2-6y+10)}
                  {12[(a^2-10a+20)y+4a^2-10a]} .
\]
Apply the \(F_0\) equation to the same two tap evaluations and substitute the exact \(e,h\). The verified nonzero prefactor is proportional to \(y^2(y-a)(a-b)(b-1)(y-2)/(T(a)\mathcal A(a,b))\). The remaining equation is linear in \(b\):
\[
                B_1(a,y)b+B_0(a,y)=0 .
\]
The replay forms \(B_1,B_0\) from the original three grade-six rows. Their exact resultant in \(y\), up to a nonzero constant, is
\[
 a^2(a-2)^7(2a-5)^2(3a-7)(3a^2-16a+22)T(a)(5a^2-28a+40).
\]
The three quadratics have negative discriminants. The exact \(y\)-gcd at \(a=5/2\) is \(y\), violating freshness. At \(a=7/3\) it is \(y-1\).

For the latter possibility, let \(P_\eta(X)=D_5(X)/(X-\eta)\) and \(t=c_3\). The clean8/9 member \(a\) has the base driver \(W_0(a,0)=-a^3T(a)/12\). The actual nonhost clean markers at \(a\) and \(y=1\) respectively give
\[
 \begin{aligned}
   &8P_\eta(ta)-a^2T(a)P_\eta(2t)=0,\\
   &8[(a^2-10a+20)y+4a^2-10a]P_\eta(ty)
        -y^3 T(a)(y^2-6y+10)P_\eta(2t)=0 .
 \end{aligned}
\]
Here the early clean markers are nonhost because the shared peers are at stages 15 and 16. At the chosen places above 1697 with host residues 849 and 216, the two polynomials have full quartic degree and constant gcd. The first has unit leader, so an actual \(t\) would be integral there. The irreducible quartic for \(66\eta-33\) means the second place covers the four nonmidpoint embeddings of the same coefficient field. This rules out the final simultaneous zero of \(B_1,B_0\). Therefore \(b=-B_0/B_1\) in every actual distinct mixed pair, and \((t,a,y)\) are now the only remaining scalar clock parameters before the original raw marker and clean11 equations. No claim about the raw-first equal-clock case is made.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
