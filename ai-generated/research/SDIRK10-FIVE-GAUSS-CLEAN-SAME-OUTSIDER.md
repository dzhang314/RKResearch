# Width-fifteen SDIRK10: two copies of a common outside clock in the clean-output branch

**Theorem.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten cannot have exactly five nonzero pooled abscissae, exactly two physical rows outside those five labels with the **same** outside clock, and \(qG=0\), where \(q=b^\mathsf T\) and \(G\) is the diagonal of the actual normalized quadratic defect. This is the clean-output complement to the [nonzero-\(qG\) reflected-window theorem](SDIRK10-FIVE-GAUSS-COMMON-REFLECTED-OUTSIDER.md). It does not cover unequal outside values, three outside rows, or the unrestricted 15–17 interval.

Normalize by \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ N=L-I,\ M=XL-LX-L^2,\ K=qM\), with \(g=Lx-x^2/2\) and scalar \(\mu=J-I\). The five nonzero pooled labels are the scaled shifted Gauss nodes; the one extra numerical label has pooled mass zero. The saturated first-three formulas, all-Gauss first-five exclusion, true strict-duplicate rule, 108 early ingress frames and finite late-prefix proof are the already audited shared results. These forward formulas only use physical earlier rows and paid global ranks, not what occurs after the local prefix.

## A weight guard and the first-three repeat branches

At least one outside row occurs among the first five, or the legacy Gaussian first-five cut applies. The first three clocks are distinct before any nonzero-\(\kappa,H\) guards: if the second clock equals the first its strict row copies; the third comparison is \(t u(2y-1-z)=0\), with \(u=y-1\ne0\). For \(t\ne0\) we get the distinct progression, while for \(t=0\) either repeat gives the identical strict row. Whenever one of these first three clocks is outside, the established ordered zero-tap/progression list applies to the two other Gauss clocks, irrespective of the position of the second outside occurrence. Their true first three defects, including the outside one, are nonzero by the early ingress denominator guards.

If just one outsider is in the first five, it is in slot 4 or 5 and has nonzero defect by the finite-prefix theorem. Otherwise the only case with neither outsider among the first three is the common-clock pair in slots 4 and 5. Its actual fourth is governed by \(B(v)g_4=m(v)\), \(m-BU=\eta T_3\) in the existing Gaussian three-row frame. Since \(v\) is outside, \(T_3(v)\ne0\) and \(B(v)\ne0\); thus \(g_4-U(v)=\eta T_3(v)/B(v)\ne0\). The four-tap matrix \(V\) is invertible even if \(g_4=0\), and \(g_5=g_4\) at the same clock would be a literal padded strict duplicate. Therefore at least one outside stage is dirty in all cases. The hypothesis \(qG=0\) makes its individual weight zero; the two weights sum to zero, so **both** outside weights are zero.

Now suppose both outsiders are in the first five, one among the first three. A repeated outsider in row four gives the same \(B(v)g_4=m(v)\) equation as its old read. In all 108 literal early frames \(B\) at that outsider is a unit at the same split p1579. The same defect at the same clock copies the strict row (equivalently solve the three distinct-clock primitive moment rows), a contradiction. If the repeat is instead row five, the intervening Gaussian fourth is among the three genuine unused Gaussian choices, with first-four defects nonzero and \(V\) invertible by the old early guards. At the repeated outside clock the old \(g_i\) gives a true common root of the fifth \(e,f\) equations and copies its padded strict row. Remove that monic factor from both equations exactly. The 324 two-linear determinants at p1579 are nonzero, including when the old outside clock is not Gaussian. This eliminates all such early-repeat pairs. No fitted defect or modular coincidence is called a physical duplicate.

## The last-four reads and count when exactly one outsider is early

The last two rows are individually weighted: delete a dead last stage, and \(qL=qY\) makes a dead penultimate's sole later tap zero. They have distinct reflected clocks, or their normalized rows duplicate on the full \(D_8\). In this chart a dead third-last (allowing even the outside clock there) obeys the same two-site raw equations of the audited last-four proof: a nonzero tap forces its reflected clock to be \(2y-1\), then \(-uH(u)=0\). Here \(u=y-1\ne0\), and \(y\) is a ratio of two Gaussian values because the last two are weighted and the outside weights are zero. The Gaussian splitting field sits in a tower of quadratic extensions (the centered nonzero squares lie in \(\mathbb Q(\sqrt{70})\)). The cubic \(H=-2+u+4u^2-u^3\) is irreducible over \(\mathbb Q\) by the rational-root test \(\pm1,\pm2\); hence it cannot vanish at this \(u\). With zero taps the stage is removable. The third-last is therefore weighted. The three active reflected clocks are consequently the same centered Gaussian progression, with its actual interpolation \(U\).

A dead fourth-last has the true raw determinant at its normalized reflected clock \(\zeta\)
\[
  (\zeta-1-\kappa U_1)(U_2-\tfrac32)+\kappa U_2(\zeta+1+U_1).
\]
If its clock is Gaussian, use the old unconditional raw guard. If it is the outside, evaluate this affine polynomial at \(\zeta=\gamma^{-1}-v_*\) in the retained normalized forward outside-clock module (where \(v_*\) is the one outside value, in either early slot 4 or 5). All its norms at p2617 are units. Thus all four terminal weights are nonzero and their clocks Gaussian; if both outsiders were early this follows directly from the old last-four proof. The associated actual terminal reflected \(V=(1,\widehat x,\widehat x^2,\widehat g)\) is invertible and each of the four \(K_i=-2 b_i\widehat g_i\) is nonzero.

As in the single-physical-outsider proof, \(KG\in D_2M=\operatorname{Ann}(E_5)\) by the actual \(G E_5\subset E_7\); all active rows are clean. The normalized \(D_2\) rows \(q,qY,qY^2,K\) and the invertible negative-diagonal terminal \(M\) block make \(D_2M\) restriction injective there. Hence \(KG=0\). Each of the six **numerical** clocks has zero \(K\)-pool, by the degree-five cardinal column paid against \(K\in\operatorname{Ann}(E_7)\). Each of four distinct terminal \(K_i\ne0\) needs another clean site on its own clock, and the fifth positive Gaussian pool adds one. Thus \(\ge9\) stages are clean and at most six are dirty. This count uses neither a positive individual weight assumption nor unique occurrences of the extra numerical clock.

For exactly one outside among the first five, all five are dirty by the existing proof. Its monic modules and null polynomial \(p'_3\) are unchanged. Test the same two actual clean probes from the unique-physical-outsider proof. In addition to the old Gauss/Gauss cases, the only possible additional roles are \(\mu p'_3(v_*)\) for a clean trial at the outside, and \(\mu((X-s)p'_3)(t)\) with exactly one of \(s,t\) equal to \(v_*\), the other Gauss. There is no outside/outside pair at rows 6 and 7 because one copy was already early. All those p2617 norms are units. The literal grade-three first-five kernel \(f\), then the grade-four input \((X-x_6)f\) that vanishes through the first six, force both rows 6 and 7 dirty as before. This contradicts the count.

## Both outsiders in slots 4 and 5

The first three are Gaussian and have distinct true normalized clocks \(x_1,x_2,x_3\); put \(T_3=\prod(X-x_i)\). At \(x_4=x_5=v\), set \(c=g_4=m(v)/B(v)\) and \(a=g_5\). As above \(a\ne c\) and \(\Delta=c-U(v)=\eta T_3(v)/B(v)\ne0\). Use the audited late-prefix notation \(S_e=X^3-T_3,\ S_f=XU-U_2 T_3\), \(P_e,P_f\) for the quadratics interpolating \(e_i/g_i,f_i/g_i\) on the first three, and \(e_4^0=-\mu T_3(v),\ f_4^0=\mu S_f(v)\). Here \(e=Lx^3-x^4/4,\ f_{\rm d}=L(Xg)\) are the actual two grade-four defects (write \(f_{\rm d}\) to distinguish it from the subsequent null vector).

By the true low-moment identities, the difference of the fifth and padded fourth strict rows divided by \(a-c\) is a row \(\lambda\) on the first four coordinates with reads \((0,1,D_1(v),H_1(v)-1)\) on \(V\). In particular its fourth entry is \(B(v)/\Delta\): its \(g-U\) read equals \(H_1(v)-1-(U_1+U_2D_1(v))=B(v)\). Write \(A_c=(S_e)_1+D_1(S_e)_2\) and \(B_c=v+(S_f)_1+D_1(S_f)_2\), where subscripts on the \(S\)'s denote polynomial coefficients. Cancelling \(T_3(v)\) from the two interpolant remainders gives the following polynomials of degree at most two:
\[
 T_e=A_c+B^2/\eta-P_e,\qquad
 T_f=B_c+vB+U_2 B^2/\eta-P_f .
\]
These are exactly the \(e,f_{\rm d}\) row differences, divided by \(a-c\), minus \(P_e(v),P_f(v)\), respectively. For \(f_{\rm d}\) the actual diagonal term contributes \(v(a-c)\), included in \(B_c\).

If \(m(v)=0\), then \(g_4=0\) and \(F_4=ME_2\) still restricts injectively to the first four. The usual rank-three product argument gives \(g^2=gU(X)\), so \(a=U(v)\ne0\) (the other option duplicates row four). The genuine \(e-gP_e(X)\) and \(f_{\rm d}-gP_f(X)\) vanish on the first three and lie on the same line of \(F_4\). Using their actual fourth and fifth reads gives \(e_4^0 T_f-f_4^0 T_e=0\), after canceling only \(a-c\ne0\). This is incompatible with \(m(v)=0\) by the four multiplication norms modulo the full cubic \(m\), checked at p2617. No inverse of \(g_4\) is used.

In the regular case use \(F_4=GE_2\) and the actual fitted factors \(P_e+(e_2/c)(g-U)\), \(P_f+(f_2/c)(g-U)\), with \(e_2,f_2\) from the existing exact \(T_3\) divisions. Their row differences require
\[
   c T_e=e_2(a+c-U),\qquad c T_f=f_2(a+c-U).
\]
Thus \(C=f_2 T_e-e_2 T_f=0\), and \(m T_e-\eta e_2 T_3=B e_2 a\).

**The exact clock polynomial.** Before any reduction the established numerator identities are
\(\eta T_3 e_2=B e_4^0+m(A_c-P_e)\) and
\(\eta T_3 f_2=B f_4^0+m(B_c-P_f)\).
Substitution yields
\[
 \eta T_3 C
 =B\,[\,f_4^0T_e-e_4^0T_f
       +m((B/\eta)T_f-(v+U_2B/\eta)T_e)\,].
\]
The affine \(B\) is nonzero at the three distinct roots of \(T_3\), so exactly \(B\mid C\). The theoretical degree bound improves from four to three **in characteristic zero** as follows. Set \(b=B_1,\ s=m_3=U_2/3,\ E=(P_e)_2,\ F=(P_f)_2\). The leading-quadratic coefficients of \(e_2,f_2\) are \((-b/4-sE)/\eta,-sF/\eta\); those of \(T_e,T_f\) are \(b^2/\eta-E,bs/\eta-F\) using \(\eta+bU_2=s\). Hence the degree-four coefficient of \(C\) is \(b s[b+4sE-(1+b)F]/(4\eta^2)\).

For an explicit exact check of the vanishing bracket, write \(u=x_2-1,\ \kappa=1+2u-u^2,\ H=-2+u+4u^2-u^3\), and
\[
 W=(u-2)(u-1)^2,\quad D=4u^3-12u^2+3u+2,\quad
 N_0=4u^5-20u^4+19u^3+24u^2-9u-6 .
\]
The true centered progression has step \(u\) and third tap \(2u(3u-2)/H\). The second differences of the three \(e_i/g_i,f_i/g_i\) divided by \(2u^2\) give \(E=-N_0/(2\kappa D)\) and \(F=-(3u-2)/D\); these follow by substituting the rows \((1), (u,1), (2u-t,t,1)\) into \(e,f_{\rm d}\). Also \(U_2=W/(2H)\) and \(b=B_0/(3H\kappa)\) with \(B_0=3H-W(\kappa+1)\) (this \(B_0\) is a numerator, not the constant coefficient of \(B\)). Clearing \(3H\kappa D\) gives the exact polynomial \(B_0D-WN_0+(3H\kappa+B_0)(3u-2)=0\), degree at most eight, checked at nine integer arguments **without** any prime arithmetic. The denominators are nonzero by the genuine first-three guards (in particular \(g_3=-\kappa D/(2H)\)). This proves the claimed degree bound.

Thus \(C/B\) has degree at most two, and its actual outsider roots are retained because \(B(v)\ne0\). The replay checks \(B\)'s lead and the full degree-two lead of \(C/B\) at p2617, normalizes it monically, and checks all needed units in the unfactored degree-two algebra. In particular \(mT_e-\eta e_2T_3\) is a unit, so the exact actual equation above excludes \(a=0\). All five physical prefix rows are now dirty. The true \(E_3\) null column on those five is available directly: \((X-v)(U(X)-g)\) vanishes on the first three and on the two literal same-clock rows, with scalar model \(p_3=(X-v)U(X)\). It is nonzero by the true rank-six \(E_3\) bank, and spans the first-five kernel because the pair has distinct defects and the first four clocks are distinct. It depends on no fifth-defect inversion. Rows six and seven must be Gauss. The twenty \(\mu p_3\) and one hundred \(\mu((X-s)p_3)\) norms in the four degree-two modules pay the same literal clean-row probes, forcing both rows dirty. This is again incompatible with the terminal count.

## Immutable shared replay

Run `python3 -B sdirk10-five-gauss-width15.py --clean-same-outsider` from this directory. The [shared replay](sdirk10-five-gauss-width15.py) has SHA 9143fdcec069b2cfaec5ce4deb93e764f80affca5bc863bd2095769d0b6fd04d; successor of the audited ada079d2 shared source. Assertions enabled, no sibling dependencies. New --clean-same-outsider exact stdout SHA 0463269854ec6aa63deb640a2f8524297369a9a30375950eaf8e99a2222fc491 (exit 0, no stderr). It checks 108/324 early repeat cases at p1579, 28/28/140/140 late raw/zero6/mixed7 guards at p2617, and the four exceptional/graph guards and 20/100 two-probe norms for both-early slots 4/5 at p2617. Default, --early-outsider, --late-outsider-guards, --unique-outsider and --common-reflected-outsider exact stdout remain f35ed300…, cefb8d77…, 0e338f8d…, 00dc02e7…, 5c838d8b… respectively. All computations reduce coefficients in lawful local rings; no actual unknown stage value is reduced or enumerated.

## Consequence without a weighted-defect assumption

Together with the nonzero-\(qG\) theorem, this excludes exactly two
physical outsiders at one extra numerical label. The
[one-outsider exclusion](SDIRK10-FIVE-GAUSS-UNIQUE-OUTSIDER.md) excludes
one appearance. Thus if a real strict fifteen-stage order-ten SDIRK
candidate has five nonzero pooled nodes and six distinct physical
abscissae, its extra abscissa must occur at least three times. This does
not exclude two different outside abscissae or change the unrestricted
real stage bound.
