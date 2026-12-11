# Complete exclusion of an unshared affine multiplier in the dense localized cubic chart

**Theorem.** In the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\) two-escape single-clock core, retain the dense \(\alpha=\delta=0\) chart. There is no genuinely affine terminal multiplier \(N_1\) coprime to \(F=XD_5\), where \(D_5=132X^5-330X^4+300X^3-120X^2+20X-1\). Together with the [constant-multiplier exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-constant-multiplier-exit/README.md), this excludes the whole unshared dense marker chart. The shared dense charts and other width-nineteen charts are not excluded. Unrestricted real ERK12 remains **19–20**. Original-tableau proof with exact integer and finite-field checks, not native Lean.

## 1. Recover the affine multiplier and the actual raw profile

Use the [dense polynomial head fit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-head-fit-and-nonzero-coupling/README.md) and the [compulsory actual first middle pair](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-unshared-first-pair-quadratic/README.md). In both reverse inlet alternatives, original stages 3,4,6,8 are cubic-active, 5,7,9 clean, and \(A_{98}\ne0\). Normalize by \(t=c_3\), \(Z=c/t,\ A_0=A/t,\ V=v/v_3,\ W=w/(t^2v_3)\). Their distinct nonzero normalized cubic labels are \(1,2,z,y\), with \(c_5=2t,\ c_6=c_7=tz,\ c_8=c_9=ty\). Stages 1 and 19 are the literal endpoints; only stage2 among the first seventeen has a nonzero quadratic feature \(d\). Put
\[
\begin{aligned}
 D(X)&\coloneqq F(tX)/t, & q&\coloneqq 3z^2-15z+20,\\
 U&\coloneqq [16D(z)-z^3qD(2)]/[z(z-2)],&
 B_*(X)&\coloneqq z^2qD(2)+U(X-2),\\
 \mathcal R(X)&\coloneqq -X[(z-4)X^2+6X-2z]/(z-2).
\end{aligned}                                                       \tag{1}
\]
The division defining \(U\) is exact in \(\mathbb Z[t,z]\). The actual normalized \(V\) on every cubic-active site is \(\mathcal R(Z)\). On every relevant original stage the marker has the form
\[
               D(Z)=V m(Z)-3 B_*(Z) W/(4z^2q),
               \qquad m(X)\coloneqq v_3 M_3(tX)/t,                 \tag{2}
\]
where \(m\) has degree at most three. Indeed the clean ordinates \(W_5=-4/3,\ W_7=-z^3q/12\) determine the unique affine multiple of \(N_1(tX)\) through their two distinct clean labels. Its values must be \(B_*(2)=z^2qD(2)\) and \(B_*(z)=16D(z)/z\), giving (1). Thus \(U\ne0\), and \(B_*\) does not vanish at \(0,2,z,y\): at 0 this is unsharedness with \(F(0)=0\); at the last three this follows from the clean markers and unsharedness. Also \(D(2)D(z)\ne0\) because those two actual clean \(W\)-reads do not vanish. There is no restriction \(z\ne4\).

At raw8, the compensated degree-four polynomial hull through the first seven has zero advance. The two exact inlet primitive identities therefore give
\[
 W_8=\frac{y(y-1)(y-2)(12y^2-21yz-21y+15z^2+7z)}{6(z-2)} .
\]
This is the factorization of
\([15(y-z)(y-2)(\mathcal R(y)-y^2(2-y))-(3y^2+3y-14)\mathcal R(y)-y^3(3y^2-15y+20)]/12\).
Together with \(W_3=W_4=0,\ W_6=z^2(z-1)(3z-7)/3\), equation (2) reconstructs \(m\) by four-point interpolation. Division by \(\mathcal R\) there is only at four genuine nonzero cubic reads.

The dense head identity gives the stronger polynomial fact
\[
             D(X)-\mathcal R(X)m(X)
                 =-\frac{3 B_*(X)}{4z^2q}\,\mathcal W_R(X),       \tag{3}
\]
where \(\deg\mathcal W_R\le5\) and \(\mathcal W_R\) agrees with the actual \(W\) at **every** cubic-active site, even at the affine multiplier root. The last clause is the nonzero pooled \(g\odot v\) part of the head-fit proof, not an evaluation of an indeterminate quotient. In particular \(\mathcal W_R(1)=0\).

## 2. Three exact projections and the root-at-raw3 case

Let \(A(t,z,y)\) be the compulsory-pair quadratic of the preceding theorem. Define
\[
 A_* \coloneqq 2y^3-3y^2z-9y^2+15yz+10y-20z,\quad
 C_* \coloneqq 2yz-5y-3z^2+11z-10 .
\]
The exact grade-six clean5/7/9 primitive gives \(y^3A_*/60+W_9 z C_* /(5q)=0\). Substituting \(W_9=-4z^2qD(y)/(3 B_*(y))\) gives the first polynomial gate
\[
         G\coloneqq [y^3 A_* B_*(y)-16z^3 C_*D(y)]/[y(y-2)(y-z)]=0.
                                                                    \tag{4}
\]
The divisions are exact and every removed difference is earned nonzero.

Let \(\eta=(2U-B_*(2))/U\) be the normalized root of \(B_*\). To build a second gate, multiply \(D-\mathcal R m\) by the known nonzero interpolation denominators. The replay uses \(L=24z^2q(z-2)z^2(2-z)(z-2)\mathcal R(y)\) and the four-point Vandermonde \(\Delta=(z-1)(y-1)(z-2)(y-2)(y-z)\), multiplying by \((z-2)L\Delta\) in total to clear the additional denominator of \(\mathcal R(X)\). The resulting polynomial always divides exactly by \(X(X-1)(X-2)\): at zero both \(D,\mathcal R\) vanish, and the true interpolation gives agreement at 1 and 2. After this division the degree in \(X\) is at most three. If \(\eta\ne1\), evaluating there yields zero by (3) and the earned \(\eta\ne0,2\). **If \(\eta=1\)**, it still yields zero: (3) has a double factor \(X-1\) since \(B_*(1)=\mathcal W_R(1)=0\). This is the additional raw3 condition that would be lost by only looking at the undivided affine-root equation. Homogenize this degree-three polynomial at \(((2U-B_*(2)),U)\). Remove the exact factor
\[
     z^2(z-1)(z-2)^3\,y(y-1)(y-2)(y-z)\,B_*(y)
\]
and call the resulting polynomial \(H\). Every removed factor is nonzero at the actual pair. Its degrees in \((t,z,y)\) are \((15,15,1)\). Both \(A=G=H=0\) are necessary in **each** affine-root case.

The real exceptional labels \(z=3,5/3\) can be handled before projection. The quadratic \(A=0\) allows \(y=18/7,4\) at 3, and \(y=0,110/57\) at \(5/3\); zero is forbidden. Except at \((z,y)=(3,4)\), recover \(W_9\) from the fifth scalar advance above. At \((3,4)\) the actual clock-one \(V\)-weighted tap consistency instead has residual \(2W_9/5+16/15=0\), exactly replayed from its two affine evaluations. In each case the marker gate \(3 B_*(y) W_9+4z^2 qD(y)=0\) is a quintic in \(t\). Its exact gcd with \(H\) is constant except at \((3,4)\), where the only residual factor is \(6t-1\); this would give \(D(z)=0\) as \(tz=1/2\), impossible.

At all remaining real \(z\), use primitive integer \(A,G,H\). The following exact quotients of the two \(y\)-resultants vanish at the true \((t,z)\):
\[
 \begin{aligned}
 G_1&\coloneqq\operatorname{Res}_y(A,G)/
          \bigl[z^3(z-2)(z-3)(3z-5)(9z^2-46z+60)\bigr],\\
 H_1&\coloneqq\operatorname{Res}_y(A,H)/
          \bigl[z(z-2)D_5(tz)^2\bigr].
 \end{aligned}
\]
The real quadratic in the first divisor has discriminant \(-44\); every other removed factor was already excluded or is nonzero at the clean echo. The two quotient degrees in \((t,z)\) are \((10,11),(20,20)\). Let \(J=B_*(1)\), and let \(M_1\) be the coefficient of the new parameter \(s\) in \(\operatorname{Res}_y(A,G+sH)\). Actual simultaneous vanishing of all three equations implies \(M_1=0\) without dividing by any leading coefficient. The integer \(t\)-projections against \(G_1\), with second input \(H_1,J,M_1\), have degrees \(420,95,505\) in \(z\), respectively. The exact gcd of the first two is a nonzero scalar times \(z^{20}\). Thus \(\eta=1\) is impossible, even if specialized degrees drop. The exact gcd of the first and third is a scalar times \(z^{90}P_{165}(z)\), where the replay factors the degree-165 part as one irreducible polynomial. Hence the only remaining actual \(z\) lies in this one number field.

## 3. A good place for the whole remaining number field

The degree-165 factor retains its degree modulo 43 and has simple root \(z=17\). Choose that place of \(\mathbb Q(z)\). Its two \(t\)-polynomials \(G_1,H_1\) retain their full degrees 10 and 20 and have monic gcd \(t-29\). Thus any actual common root is already in \(\mathbb Q(z)\): their characteristic-zero gcd has degree at most one because both leading coefficients are units at the chosen place. It is nonzero in positive degree by the actual common root, and its unique root is integral there by either unit-leading equation. Its reduction is 29. The two \(y\)-polynomials \(A,H\) then retain their full degrees two and one and have monic gcd \(y-26\), so the actual \(y\) is also integral in the same field and reduces to 26. No conditional real-root enumeration or assumed integrality of a hypothetical tableau is used. In this residue field all normalized labels \(0,1,2,z,y\) are distinct and the following are nonzero: the fixed numerical denominators \(2,3,4,5,6,12\), \(t,U,q,z^2(2-z)\), the cubic feature \(\mathcal R(y)\), and \(B_*\) at \(0,1,2,z,y\).

## 4. Two actual stage-10 equations and earned donor deflation

Stage 10 must be clean or cubic-active. A clean receiver has \(V=0,\ W=-4z^2qD(X)/(3B_*(X))\) at its normalized clock \(X\). A cubic-active receiver has \(V=\mathcal R(X), W=\mathcal W_R(X)\), the genuine polynomial quotient of (3). Its value does not require division by \(B_*(X)\) at the receiver. The available nonzero effective scalar donor labels are exactly among \(1,2,z,y\). The original literal2 contribution is subtracted in each scalar monomial, since its only remaining pure feature is \(d\) and \(v_2=w_2=0\). The first four true compensated scalar advances determine the four ordinary tap sums \(u_a\) at those labels: their \(j\)-th moment \(\sum a^j u_a\), \(1\le j\le4\), is
\[
 (X^2-V)/2,\quad (X^3-V)/3,\quad
 (X^4+(X-2)V)/4,\quad (X^5+(X^2+X-3)V-W)/5,
\]
respectively. Equivalently use the cardinal interpolation weights on \(1,2,z,y\), then divide each recovered weight by its own nonzero label \(a\).

The genuine sixth-grade compensated scalar and cubic advances have, on all these \(d\)-silent stages, forms
\[
 A_0\widehat Z^5=Z^6/6+P_3(Z)V-K(Z)W/3,\qquad
 A_0(Z^2V)=Q_3(Z)V+K(Z)W .                                      \tag{5}
\]
Here \(\widehat Z^5\) is corrected at literal2, \(P_3,Q_3\) are cubics, and \(K\) is affine. The flag \(F_6=\mathbb Rd+vP_3(c)+wP_1(c)\) gives these forms. The two clean5/7 calibrations of \(K,-K/3\) are the exact degree-six advances of the compulsory-pair proof. Calibrate the other two cubics at the four nonzero actual \(V\)-reads at \(1,2,z,y\). At the first two their values are \((-1/6,0),(5/3,-1)\); at raw6 and raw8 the strict predecessors give the ordinary tap sums from the first four scalar equations and the \(V\)-weighted tap sums from the two true equations \(A_0V=(1-Z)V\), \(A_0(ZV)=W+(1-Z)V\) together with the unique clock-one donor. This is explicit cardinal interpolation and uses no unknown stage-10 coefficient. The first gate is the residual of the first equation of (5) with the actual \(u_a\).

For the second gate, write \(b_y\) for the tap from stage10 to clean9, and \(a_{98}=A_{98}/t\ne0\). The actual grade-four forward commutator from the compulsory-pair proof is zero on the middle. Evaluating it at stage10 and canceling its nonzero common first-pair seed gives
\[
                     a_{98} b_y=(X-y)u_y .
\]
Thus the \(V\)-weighted tap at label \(y\) is \(\mathcal R(y)(u_y-b_y)\). Subtract it from each of the three \(V\)-weighted moments \( (1-X)V,\ W+(1-X)V,\ Q_3(X)V+K(X)W\), marked by \(1,y,y^2\), respectively. The three remaining \(V\)-weighted sums at \(1,2,z\) are determined by their Vandermonde system. The one at \(1\) must be \(u_1\): there is only the literal stage3 donor with normalized \(V=1\) at that label, apart from the silent literal2. The second gate is this residual. The residue calculation gives \(a_{98}=8\), so its inverse is valid at the same place. All other divisions in these constructions involve the constants, labels, differences, \(B_*\) values, or nonzero \(V\)-reads already checked; the raw polynomial division uses the unit leader \(U\).

After clearing \(B_*(X)\) in the clean case, the two gate polynomials each have degree at most seven: the ordinary taps after clearing have degree at most six, and the extra clock, or the scalar integral term \(X^6 B_*(X)\), adds at most one. In the raw case the taps have degree at most five and both gates have degree at most six. Both clean polynomials divide exactly by \(X(X-2)(X-z)(X-y)\) in the actual number field. Both raw polynomials divide exactly by \(X(X-1)(X-2)(X-z)(X-y)\). At zero the actual-feature formulas are zero, making all taps and both gates zero. At the other indicated donor labels, use the actual previous clean stages 5,7,9 or actual previous raw stages 3,4,6,8, extended by zero later taps. Their moment sums are the recovered sums by uniqueness. For those before stage9 the \(y\)-tap is zero; at stage9 its entire \(y\)-tap is to raw8 because \(X=y\). The second gate therefore also vanishes at those labels. This proves exact donor deflation before reduction, without guessing multiplicities from a residue calculation. A clean10 cannot repeat any of the listed clean labels: the only clean duplication allowed by the unshared census has one peer at literal18 (including the numerical origin case). A raw10 cannot repeat any of the listed active labels, whose only possible cubic duplicate likewise has one peer at 18, and cannot have zero clock by \(\mathcal R(0)=0\). All removed factors are therefore earned nonzero.

At the good place above 43 the two deflated clean cubics are \(41X^3+3X^2+26X+9\) and \(41X^3+36X^2+10X+29\); the two deflated raw linears are \(2X+42\) and \(9X+14\). Both pairs have constant gcd and retain their full degree caps. Their characteristic-zero resultants have these nonzero reductions, so neither status allows any actual \(X\). This last argument needs no reduction or integrality assumption on the prospective clock \(X\) itself. Both original-tableau statuses are impossible, finishing the affine unshared exclusion.

## Replay

Exact characteristic-zero resultants, gcds and factorization, followed by one certified good-place calculation. The cold replay took 3.254 s with python-flint 0.9.0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
