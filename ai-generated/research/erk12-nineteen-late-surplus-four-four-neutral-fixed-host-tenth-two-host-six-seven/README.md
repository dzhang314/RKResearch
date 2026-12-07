# Tenth offhost-repeat chart with one host at6 or7 and the other at8 or9

**Theorem.** Retain the neutral positive fixed-host real width-19 ERK12 chart with first positive honest score a at original physical10 and offhost compulsory repeat \(\tau=2c_3\). Suppose both early host raws precede a, exactly one of original6,7 is a host raw, and the other host is at8 or9. Then the chart is impossible. Together with the previous one-host and physical3-host exclusions and the stationary three-model obstruction, this leaves only the host pair \((6,7)\) in the current offhost-repeat tenth-first-score geometry. The first eleventh score, host-repeat charts, and the unrestricted real interval19–20 remain separate.

We use the same pooled scalar and accessory read argument as in the [physical3-host proof](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-tenth-two-host-third/README.md). The new parameter is a quadratic pair of original model clocks, rather than the third root with a fixed physical3 clock. Exact resultant identities eliminate it, including the possible zero cubic leader.

## 1. Actual two-model clock reduction

Use the [fixed-host structure](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-structure/README.md) and [forward cubic profile](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-forward-cubic/README.md). Original3 is an active offhost model with label \(s=c_3/a\), the repeat \(T=2s\) at4,5 consists of one active and one silent peer, and one of6,7 is the other early conforming active model at label r. The host label is \(K=\kappa/a\ne s,T,r\). The nonzero distinct s,T,r are guaranteed by the first-six and seventh cubic profile; in particular active model7 cannot be zero or repeat either physical6 or the already exhausted repeat fibre. The g-profile vanishes at every physical1–7. The other original8/9 is an active model at label q, and the last early active model is physical11.

Normalize p and w by a with \(p(Y)=P(aY)/a^3=Y^3+p_2Y^2+p_1Y+p_0\); here p is only the fixed forward P-polynomial, not the reflected host. The actual W3 is \(p(s)\ne0\). The first-six/seventh cubic relation gives
\[
 \widetilde H(Y)=s^3p(Y)-p(s)Y^2(2s-Y)
                 =(Y-s)g_s(Y),\qquad
 g_s(R)=[s^3+p(s)]R^2-s(sp_1+p_0)R-s^2p_0,
\]
and \(g_s(r)=0\). This includes the case \(s^3+p(s)=0\): we will not divide by that polynomial at an actual coefficient.

Let \(I_j=\int_0^1Y^jp(Y)dY\) for \(j=0,1,2\), and put
\[
 b_0=(I_0-I_1/K)/p_0,\qquad b_1=(I_2/K-I_1)/p_0.
\]
The original a-row B in the a-normalized units has actual z-contributions
\[
 Z_K=(T I_1-I_2)/[K(T-K)],\quad
 Z_T=(I_2-KI_1)/[T(T-K)],\quad
 B_1=b_0+b_1/T
\]
at its host pair, silent repeat and literal origin, respectively. These are the true scalar marked z-moments from the preceding proof: the only other possible z-support is dirty2, whose tap is zero.

Write \(D_2(Y)=(Y-s)(Y-r)\) and \(H_4(Y)=D_2(Y)(Y-T)(Y-K)\). With
\[
 n(s,r)=\int_0^1 Y H_4(Y)dY,\qquad
 d(s,r)=\int_0^1 H_4(Y)dY-B_1H_4(0),
\]
the true \(qd=n\) holds, including if q is an active origin model. The proof is the degree-five scalar polynomial \((Y-q)H_4\) if \(q\ne0\), and \(YH_4\) if \(q=0\). In the latter case no assumption of a singleton origin scalar fibre is used.

Both n and d are polynomials of bidegree at most (2 in s, 1 in r). Indeed if
\[
 F_3(Y)=(Y-s)(Y-2s)(Y-K),\qquad L_j=\int_0^1Y^jF_3(Y)dY,
\]
then
\[
 n=L_2-rL_1,\quad d=L_1-r[L_0+2K b_0s^2+K b_1s].
\]
Write \(n=n_0+n_1r,\ d=d_0+d_1r\); each coefficient has degree at most two in s. A common zero n=d=0 would imply the three univariate polynomial conditions
\[
 \Delta(s)=n_0d_1-n_1d_0=0,\quad
 \operatorname{Res}_r(g_s,n)=0,\quad\operatorname{Res}_r(g_s,d)=0.
\]
Here and below the resultant is the polynomial Sylvester determinant with the indicated generic r-degrees, so a simultaneous finite root gives zero even if some specialized leading coefficients vanish. Its s-degree is at most the degrees of the two coefficient blocks weighted by the other polynomial's r-degree. Thus the three caps are respectively4,7,7. The complete fixed receipt below shows all three have those degrees, unit leaders, and monic **triple** gcd one. In characteristic zero any such s would be integral at a good place (from \(\Delta\)'s degree and leader), leading to a forbidden residue root. Thus d cannot vanish on an actual pair and \(q=n/d\) is a valid original-clock identity.

## 2. The common P-score pool obstruction

Use the original three P-pool equalities in the [ninth offhost-repeat](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-fullrank-ninth-offhost-complete/README.md) and [stationary repeat](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-stationary-repeat/README.md) proofs. The five early offhost model labels have four-root hull \(D_2(Y)(Y-T)(Y-q)\) and a remaining monic linear factor (physical11). Write \(\rho_i\) for the three reflected P-roots, \(h=1-\kappa,\ \mathcal P(X)=\prod_i(X-\rho_i)\), \(Y_i=(1-\rho_i)/a\) and fixed \(f_i=\omega_{1-\rho_i}\rho_i^2(\rho_i-h)^2\mathcal P'(\rho_i)\).

After multiplying by d, the necessary determinant of the two differences of the three P-score reads is formed from
\[
 C_i(Z)=f_i(\rho_i-Z)(Y_i-s)(Y_i-r)(Y_i-T)(Y_i d-n).
\]
These have coefficient bidegree at most (4,2) in s,r. The two-by-two determinant \(G(Z)=C_0C_1(Y_1-Y_0)+C_0C_2(Y_0-Y_2)+C_1C_2(Y_2-Y_1)\) vanishes at the actual \(z_*\). Reduce by the fixed tail quadratic \(Z_2(Z)=A_2 Z^2+B_2 Z+C_2\) to \(g_0(s,r)+g_1(s,r)Z\). The necessary
\[
 M(s,r)=A_2g_0^2-B_2 g_0g_1+C_2 g_1^2=0
\]
has bidegree at most (16,8). The univariate polynomial
\[
                         M_*(s)=\operatorname{Res}_r(g_s,M)
\]
therefore has degree at most \(2\cdot16+8\cdot3=56\). The exact replay proves its degree is precisely 56 and its leader a unit throughout the complete fixed census. In particular any actual s is algebraic and integral after extension of a fixed good place, without assuming that any arbitrary tableau coefficient has this property. We will use this single unit-leading cap for the two further resultant contradictions.

## 3. Head quadratic on the two conforming models and repeat

This calculation is in s-normalized clock units \(X=Y/s\). Let \(\Pi(X)=p(sX)/p(s)\), \(W_T=p(T)/p(s)\), \(D(X)=(X-1)(X-r/s)\). The original head quadratic \(Q_2(X)\) for \(\widehat A(\widehat C W)\), exactly as in the one-host proof, has
\[
 J_0(X)=(X-2)[Q_2(X)+2X-7/3]-1/3,
\]
divisible by D, with \(J_0(2)=-1/3,\ J'_0(2)=(1-4/W_T)/3\). No localization of an arbitrary grade-five component has been assumed. The unique polynomial of degree at most three with these data is \(D(X)[\ell_0+\ell_1(X-2)]\). Since \(D(2)=(T-r)/s\), the actual head has the following exact polynomial numerator with denominator \(D_J=3(T-r)^2p(T)\):
\[
\begin{aligned}
 U_0&=-(T-r)p(T),\\
 U_1&=(5s-2r)p(T)-4(T-r)p(s),\\
 \overline J(X)&=(X-1)(sX-r)[U_0+U_1(X-2)],\\
 \overline Q(X)&=(7/3-2X)D_J+
                      [\overline J(X)+D_J/3]/(X-2),\\
 Q_2(X)&=\overline Q(X)/D_J.
\end{aligned}
\]
The indicated polynomial division is exact since \(\overline J(2)=-D_J/3\). The actual denominators \(s,p(s),p(T),T-r\) used to derive it are nonzero from the two active model and repeat data. The polynomials \(D_J,\overline Q\) have coefficient bidegree at most (5,2), and \(\overline Q\) has X-degree at most two. These are fixed-field polynomials without any denominator depending on s or r.

## 4. If the second host is physical9

At physical8 the active model at q has no earlier nonzero g-read; hence its true advance is zero. Let \(J_S(X)=X^5/5-X^4+4X^3/3\). The actual equation in §3 of the forward cubic theorem, multiplied by \(p(s)D_J\), is the polynomial
\[
 \overline F(X)=p(s)D_J J_S(X)+
 p(sX)\{D_J[X^2/5+X-26/15]+(4/5)\overline Q(X)\}.
\]
Its coefficient bidegree is at most (8,2), X-degree at most five. It is identically divisible by \((X-1)(X-2)\) over the polynomial ring in s,r: at 1 the stipulated \(Q_2(1)=0,\Pi(1)=1\) gives \(F_d(1)=0\); at 2 the stipulated derivative of \(J_0\) gives \(F_d(2)=0\). These rational function identities imply polynomial identities after clearing the displayed denominators. Divide by this monic quadratic. The quotient is a polynomial \(H(X)\) of degree at most three in X. Pseudo-divide H by \(sX-r\) in three ordinary leading cancellations, each multiplying the current dividend and quotient by s. This produces polynomial Q of X-degree at most two and scalar remainder \(D\) with
\[
                     s^3 H(X)=(sX-r)Q(X)+D .
\]
This algorithm involves no division by s in its coefficients; their bidegree for Q is at most (10,4) since each extra cancellation multiplies by at most one s or r.

On an actual pair, the second conforming active model r is distinct from s,T, and \(g_s(r)=0\) gives \(\Pi(r/s)=(r/s)^2(2-r/s)\). The actual interpolation has \(J_0(r/s)=0\), so \(\overline F(r/s)=0\) from the same scalar identity used in the [physical3-host proof](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-tenth-two-host-third/README.md). Thus the actual remainder \(D=0\). The actual q is distinct from all three known model labels; its zero advance makes \(Q(q/s)=0\). Substitute \(q=n/d\) and clear \((sd)^2\):
\[
                 E_9(s,r)=\sum_{j=0}^2 Q_j n^j(sd)^{2-j}=0.
\]
Its bidegree is at most (16,6) (the exact checker observes (14,6)). We use the true generic r-degree six, ensured by the modular nonzero term at that degree, but need no sharp s-degree cap for its resultant. No unknown tableau amplitude is used in this branch.

## 5. If the second host is physical8

At both actual host raws the g-advance is zero, by the first seven vanished g-reads. At their common label \(k=K/s\) in s units the genuine pure grade-five accessory \(u=\widehat A(\widehat C W)-W Q_2(\widehat c)\) with its singleton-d correction therefore obeys
\[
 u_i=-L(k)W_i-(5/4)J_S(k),\qquad
                L(k)=Q_2(k)+k^2/4+5k/4-13/6.
\]
As in the preceding pooled proof this follows directly from the actual \(\widehat A g\) identity, irrespective of distinct raw amplitudes. At the silent repeat, its u-to-z ratio in W-normalized units is \(-4/(3W_T)\), for both assignments of active and silent peers. For the a-normalized B-row the true \(Bu=0\) thus gives, after multiplication by \(p(s)\), the pooled scalar host tap equation
\[
 [L(k)p(K)+(5/4)p(s)J_S(k)] B_K
               =L(k)Z_K-4p(s)Z_T/[3p(T)] .
\]
The true \(B_K=\int H_K/H_K(K)\), where
\[
              H_K(Y)=Y(Y-T)D_2(Y)[Yd-n].
\]
This is the grade-five scalar marker of the actual host pair, nonzero at K and zero on all other predecessor labels, including q=0. Its coefficient bidegree is at most (4,2).

Define the following polynomial numerator data:
\[
\begin{aligned}
 L_2&=\sum_{j=0}^2\overline Q_j K^j s^{2-j}
                         +D_J(K^2/4+5Ks/4-13s^2/6),\\
 L_5&=s^3L_2,\qquad
 V=p(s)D_J[K^5/4-5K^4s/4+5K^3s^2/3],\\
 F_\eta&=-4p(s)s^5(T-r)^2,\\
 \Theta&=KT(T-K)[p(K)L_5+V],\\
 \Xi&=T L_5(TI_1-I_2)+K F_\eta(I_2-KI_1).
\end{aligned}
\]
Here \(L_5\) is \(s^5D_J L(k)\), V is \(s^5D_J(5/4)p(s)J_S(k)\), and \(F_\eta\) is \(s^5D_J[-4p(s)/(3p(T))]\). Clearing the true pooled equation and marker denominator gives
\[
                         E_8(s,r)=\Theta\int_0^1 H_K-\Xi H_K(K)=0 .
\]
The bidegrees of \(\Theta,\Xi\) are at most (12,2), so \(E_8\) has bidegree at most (16,4). We have neither determined nor divided by either individual host amplitude.

## 6. Exact common-factor removal in both chronology resultants

The actual polynomial conditions from §4 or5 imply \(\operatorname{Res}_r(g_s,E_i)=0\) for \(i=9\) or8, with generic r-degrees six or four respectively. Both resultant polynomials have an exact factor \(p(s)^2\) in characteristic zero. We prove this without assuming that modular saturation transfers.

Specialize s to any of the three distinct fixed P-roots \(s_0\), which are nonzero. Then
\[
 g_{s_0}(Y)=s_0^3 p(Y)/(Y-s_0)
\]
has the other two fixed roots as two distinct simple r-roots. At either such r let q0 be the remaining third fixed P-root. Now \(D_2(Y)(Y-q_0)=p(Y)\) exactly. The scalar-hull identity of §1 implies \(n-q_0d=0\) at these specializations: indeed \((Y-q_0)H_4=p(Y)(Y-T)(Y-K)\) and \(-q_0 H_4(0)=p_0 TK\), with the same explicit B1 formula. This also holds algebraically if d=n=0.

For the eighth-advance equation, if d=n=0 then the homogeneous expression E9 is zero. Otherwise q0=n/d at this specialization. Since \(p(s_0)=0\), the whole \(\overline F(X)\) is a multiple of \(p(s_0X)\). The three distinct P-roots \(s_0,r,q_0\) give zeros at \(1,r/s_0,q_0/s_0\). Neither of the last two equals 2: the complete fixed receipt proves \(p(S)\) and \(p(2S)\) have gcd one for every fixed choice, hence the same in characteristic zero. In the monic division and pseudo-division defining Q, the remainder is therefore zero at the specialized pair and the surviving quotient still vanishes at \(q_0/s_0\). This proves \(E_9(s_0,r)=0\) for both roots.

For the pooled accessory equation, \(V=F_\eta=0\) at \(p(s_0)=0\), and \(H_K(Y)=dY(Y-T)p(Y)\) by \(n=q_0d\). Hence its integral is \(d(I_2-TI_1)\) and its value at K is \(dK(K-T)p(K)\). Substitution into E8 gives zero identically: the two marked terms cancel, including when d=n=0. Thus \(E_8(s_0,r)=0\) for both roots as well.

At each fixed \(s_0\), the Sylvester determinant for \(g_s,E_i\) therefore has matrix nullity at least two. Indeed after that specialization every output of its polynomial multiplication map is divisible by the degree-two polynomial \(g_{s_0}\), so its image lies in a codimension-two subspace regardless of a specialized degree loss of \(E_i\). A constant invertible row change makes two rows zero at \(s_0\), proving a factor \((s-s_0)^2\) of the determinant. Taking all three distinct roots proves the exact divisibility claimed. Define
\[
                  N_i(s)=\operatorname{Res}_r(g_s,E_i)/p(s)^2 .
\]
Because the actual \(p(s)\ne0\), the true \(N_i(s)=0\) is necessary. The quotient uses only division by the monic fixed polynomial \(p^2\), not by any unproved field element.

For clarity the exact check computes each Sylvester determinant using a quadratic remainder. For \(g_s=a r^2+b r+c\) and an r-polynomial f of positive generic degree m, compute \(U+Vr=a^{m-1} f\bmod g_s\) by the recurrence for the powers of r (multiplying once by a at each step). The polynomial \(a U^2-bUV+cV^2\) equals \(a^{m-1}\operatorname{Res}_r(g_s,f)\) as a polynomial identity, by evaluating at the two formal roots when simple and then by identity of polynomials. The checker exactly divides by \(a^{m-1}\) to get the true resultant. The generic a is \(s^3+p(s)\), with leader2. This computation never assumes that the actual \(a(s)\ne0\). The true Sylvester determinant identity applies to any simultaneous finite root, and the exact polynomial division has unit-leading divisor at the chosen residue place.

## 7. Complete fixed characteristic-zero receipts

The prime797 splits the proper fixed quintic into \(91,237,399,561,707\), distinct and neither0 nor1, with unit original leader132. All fixed integration/cardinal denominators are units. The attached exact integer-modular checker processes all twenty ordered distinct fixed pairs. It verifies that each p,p(2S) gcd is one; the product of the 60 evaluations of \(p(2S)\) on its three fixed p-roots per pair is610. The 20 fixed tail leaders have product188.

The scalar denominator degeneracy polynomials \(\Delta,\operatorname{Res}(g_s,d),\operatorname{Res}(g_s,n)\) have degrees4,7,7 and leading coefficient products701,548,548. All twenty triple gcds are one. Hence the argument of §1 excluding simultaneous d=n=0 is a complete characteristic-zero exclusion.

The P resultant \(M_*\) has full degree56, with leader product652. The two divided chronology resultants \(N_9,N_8\) have observed degrees40,38 and leader products485,14, respectively. All forty monic gcds \(\gcd(M_*,N_i)\) are one. The checker verifies the exact factor removal, generic r-degrees, and the exact polynomial divisions used in the computations. The actual coefficient bidegree bound (16,8) in §2 proves the degree56 cap for \(M_*\) before observing its residue degree; the looser degree cap for \(E_9\) suffices because we do not rely on the leading coefficient of \(N_9\) to make s integral.

At a characteristic-zero actual fixed pair, an extension of a place over797 makes every fixed coefficient integral. The pair has a residue assignment among the twenty checked. The true s must be a root of \(M_*\), of full proved capped degree with unit leader; hence it is algebraic and integral at an extended place. The polynomial \(N_i\) has integral coefficients there: all its fixed denominators are units, and its two exact polynomial divisions have unit-leading divisors. Its necessary equation therefore reduces to a forbidden common root of the complete residue polynomials, even if s reduces to a guard root. No arbitrary r or coefficient is required to be integral; the resultants already eliminated r in characteristic zero. In particular the potential degree loss \(s^3+p(s)=0\) was retained throughout by using the true polynomial determinants.

This excludes both host8/9 later positions, either earlier host6/7, and both compulsory repeat orientations. This is not a native Lean theorem or unrestricted stage-count improvement.
