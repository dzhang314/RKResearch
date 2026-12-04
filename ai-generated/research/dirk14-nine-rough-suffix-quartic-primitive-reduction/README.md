# Nine terminal marked stages: an intrinsic quadrature obstruction

Moving *both* fresh unmarked stages forward, to positions 10 and 11, is not innocuous. On the last nine stages the quartic \(K\), the forward mark \(f\), and the reverse coefficient \(H\) obey a linear relation. The eight-row terminal inverse used when an unmarked stage remains at position 13 is consequently singular. This note determines what replaces a part of that inverse. It gives a new donor-independent necessary condition and excludes both chronological orders of one natural, rigorously isolated real quadrature scale, **even when the three early donor clocks and the output quadrature controls are free**. It is not an exclusion for all scales, all order-thirteen methods, or all twenty-stage order-fourteen methods.

## Setting and scope

Use the real quadratic marked representation of the [rank-fifteen construction](../dirk14-quadratic-marked-trace-rank-fifteen-order-twelve/README.md) and the true six-stage inlet used in the [reverse-matched construction](../dirk14-reverse-matched-fourteen-real-sites/README.md). Through size seven take the stage space \(P_6+fP_2+\operatorname{span}(h,h^2)\), with the first nine physical columns already earned and independent on the through-six inputs. The two \(h\)-coordinates are supported on stages 2 and 4 and have zero output weights. The first nine stages contain the unmarked measured points \(0,s\) and five marked points: the marked copy at \(s\), the old third stage, and three other marked points. The two new measured points \(m_0,m_1\) are stages 10 and 11 respectively. The remaining nine stages are marked, pairwise distinct, and distinct from the five earlier marks. The last clock is 1 with mark \(v\ne0\).

Write \(T\) for the degree-eight Legendre combination vanishing at \(0,s\), orthogonal to \(P_5\), normalized to have highest Legendre coefficient one. It has eight distinct real roots, including the four measured points. Set
\[
 M=x(x-s)(x-m_0)(x-m_1),\qquad K=T/M,\qquad
 H_0(t)=\int_0^1\frac{T(x)}{x-t}\,dx\quad(T(t)=0).
 \tag{1}
\]
Here \(K\) has four unused roots, denoted \(\zeta\). In the scalar representation the marked points are the fourteen simple roots of \(G=F^2+SLF-\kappa T L^2\), with \(f=F/L\). Assume \(\deg F=7,\deg L=3,\deg S\le4,\ \kappa\ne0\); all weights declared nonzero are nonzero individually, and all interpolation denominators are nonzero. At unused roots \(F(\zeta)=-1/H_0(\zeta)\); at the other four \(T\)-roots \(F\ne0\). These are part of the proven quadrature construction, not necessary conditions for arbitrary DIRK methods. Let \(R\) be the monic product of the five early marked linear factors, \(p\) their quartic interpolant for \(f\), and \(S_1\) their quartic interpolant for \(T/f\). Then \(S=\kappa S_1-p\), and there is a quadratic \(q\) such that \(F=pL+Rq\).

The reverse hypothesis is that the established saturated order-thirteen adjoint descriptions apply: the first two adjoints are complete, the second-degree residual is the normalized row \(r\), the next residual and \(rA\) lie in \(\operatorname{span}(r,rY)\), and the three remaining order-thirteen residuals belong to \(\operatorname{span}(\ell,\ell Y,r,rY,rY^2)\). Here \(Y=I-C,\ \ell_i=b_i f_i\); on a rough site, up to one fixed normalization, \(r_i/b_i=K(c_i)-af_i\) with \(a=K(1)/v\ne0\). At measured sites there is the usual nonzero cardinal quadrature correction. For clarity, the argument requires only the resulting primitive identity below and the eleven ordinary/marked/reverse moment conditions for each new unary size-eight output. It does not assume that the saturated dual description follows for every rank-deficient tableau. All vector spaces of polynomials below mean degree *at most* the indicated degree.

## The primitive on all nine terminal sites

Write \(I_K(x)=\int_x^1 K(t)\,dt\) and \(y=1-x\). On the nine-site suffix, \(b^\top K(C)A\) is the same row as a fixed linear combination of \(rA\) and \(\ell A\): only rough receivers are available to each of those columns. Express the quartic \(K(1-y)\) in \(1,y,\ldots,y^4\), transfer each power by the adjoint identities, and absorb the residuals into the five stated dual columns. Dividing by the nonzero stage weights gives two polynomials \(A_1(y),B_2(y)\) of degrees at most one and two, respectively, such that on **all nine** terminal sites,
\[
 I_K(x)=A_1(y)f+B_2(y)(K(x)-af).
 \tag{2}
\]
At the endpoint \(A_1(0)=0\). In particular it is insufficient to check (2) only on seven terminal sites. In formulas where \(A_1,B_2\) are added to polynomials in \(x\), their arguments are understood as \(1-x\).

Put \(D=A_1-aB_2\). The degree-at-most-nine polynomial \(L(I_K-B_2K)-DF\) vanishes at the nine final marks. Therefore
\[
 R\{L(I_K-B_2K)-DF\}=\eta G
 \tag{3}
\]
for a scalar \(\eta\). The simplicity of all fourteen roots makes \(F,L\) coprime, and \(L\) is also prime to \(R\). Reduction of (3) modulo \(L\) gives \(D=-\eta q\), since both sides have degree at most two. If \(\eta=0\), then \(D=0\) and \(I_K=B_2K\), with \(B_2=A_1/a\) linear in \(y\) and zero at \(y=0\). This is impossible for a nonconstant quartic with nonzero endpoint value: the constant term of \(K(1-y)\) first sets \(B_2=y\), and differentiation would force \(K\) constant. Consequently \(\eta\ne0\). Equation (3) now yields
\[
 R(I_K-B_2K)=\eta\kappa(S_1F-TL).
 \tag{4}
\]

Let \(K_m\) be the monic normalization of \(K\), \(R_4=R/(x-s)\), and \(\Gamma\) the cubic interpolant of \(H_0(\zeta)I_K(\zeta)\) at the four unused roots. Evaluating (4) at each gives
\[
 \frac{S_1(x)}{x-s}
   =-\frac{\operatorname{rem}(\Gamma R_4,K_m)(x)}{\eta\kappa}.
 \tag{5}
\]
Both sides have degree at most three, and \(S_1(s)=0\). The mark at the original third stage fixes the scalar \(\eta\kappa\). Thus the remaining early marks are determined by the early abscissae alone, with no dependence on either of the output-polynomial interpolation controls. We use ordinary polynomial quotient and remainder with divisor indicated last.

## The new eighth-output condition is not optional

Take a true size-seven input that vanishes on the first nine stages. Its weighted expression is \(P(x)+fQ(x)\), of degrees at most six and two. The two earlier measured points enforce \(P(0)=P(s)=0\), and the earlier marked copy at \(s\) enforces \(Q(s)=0\). The two zero-weight coordinates can be set to zero using \(h,h^2\).

Write \(\mathcal I(P)\) for the primitive from zero corrected by a linear combination of shifted Legendre polynomials of degrees six and seven to vanish at \(0,s\). Let \(B\) interpolate \(-\mathcal I(P)(t)/f(t)\) at the five early marks. A candidate weighted output is \(W_0=\mathcal I(P)+fB\); another column vanishing on those old stages is \(W_* = T-fS_1\). At order thirteen the eleven necessary moments on the output are: the six ordinary ones against \(bP_5\), two against \(\ell P_1\), and three against \(rP_2\). Both the required moments of \(W_0\) and the homogeneous moments of \(W_*\) hold for the first ten (omit \(r x^2\)): this follows from scalar quadrature through degree thirteen, the marked moments, and \(r\) killing \(P_9+fP_5\).

On the eleven fresh coordinates the first ten moment rows have rank ten. On the nine rough sites their restriction contains \(b(P_5+fP_1)\), of rank eight: a vanishing evaluation would give a degree-eight polynomial \(LP_5+F P_1\) with nine roots, hence an identically zero polynomial and then the zero pair by coprimality. The two compensated rows \(r,rx\) provide the remaining two independent measurements at the distinct unmarked sites, since the cardinal correction is nonzero at both. Also \(W_*=f(f-p)/\kappa\) on the marked sites is nonzero somewhere on the new suffix: \(F-pL=Rq\) and \(q\not\equiv0\). Hence **every** output with the first ten moments is \(W_0+\lambda W_*\) on the fresh sites. This is a rank conclusion, not an assumption of a polynomial ansatz.

It remains to take its \(r x^2\)-moment. A pair of degrees \((10,6)\) that vanishes at all seventeen nonterminal weighted sites is
\[
 \left(\frac{FU-\kappa TL}{x-1},
       \frac{F+SL-LU}{x-1}\right),\qquad
 U=M(v+S(1))/M(1).
 \tag{6}
\]
The endpoint equation makes both quotients polynomials. This pair vanishes on the measured sites and satisfies the relation after multiplication by \(L\) at the remaining marked sites. In fact the kernel on the seventeen sites is exactly one-dimensional: \(LP_{10}+FQ_6\) is a multiple of the degree-thirteen product of the nonterminal marked factors. After subtracting a multiple of (6) the remaining zero-polynomial relation gives \(P_{10}=F D_3,\ Q_6=-L D_3\); since \(F\) is nonzero at all four measured points, \(D_3=0\). Thus \(r\), nonzero and supported on the nonterminal sites, induces a **nonzero** linear functional of the two leading coefficients in degrees \(10,6\).

Write \(E,J\) for the two leading coefficients in (6) and \(T_8=[x^8]T\). They are
\[
 E=F_7U_4-\kappa T_8L_3,\qquad
 J=F_7+(S_4-U_4)L_3,\qquad U_4=\kappa K(1)/v .
 \tag{7}
\]
They cannot both vanish because that would give \([x^{14}]G=0\). The coefficient of degree six in (4), after division by \(R\), forces \(T_8J+[x^4]S_1\,E=0\). To see this directly, insert \(A_1=a\tau(1-x)\) and \(B_2=\tau(1-x)+\eta q/a\) into (4), divide out the nonzero \(\eta\), and use \([x^2]q=F_7-p_4L_3\). The coefficient equation is
\[
 U_4\bigl([x^4]S_1\,F_7-T_8L_3\bigr)+T_8(F_7-p_4L_3)=0,
\]
which is precisely the asserted identity. In particular \(E\ne0\). The leading pair for \(x^2W_*\) is \((T_8,-[x^4]S_1)\), now proportional to \((E,J)\). The free scalar \(\lambda\) is therefore **unable** to change the last moment, unlike the case in which a measured receiver remains in the last eight stages. The leading pair for \(x^2W_0\) is \((0,[x^4]B)\). Because \(E\ne0\), the missing moment requires
\[
 [x^4]B=0\qquad\text{for every one of the three new inputs.}
 \tag{8}
\]

## The measured forward conditions and one intrinsic scale

Put \(D_0=x(x-s)\), \(M_2=(x-m_0)(x-m_1)\), and define \(T_\Gamma(V)=\operatorname{quo}(\Gamma V,K_m)\). On \(P_4\) write \(e_i(V)=V(m_i)\), \(t_i(V)=T_\Gamma(V)(m_i)\). The scalar parts of the three inputs are exactly \(P=D_0V\) for
\[
 V\in \ker(t_0-g_0 e_0)\cap\ker(t_1-g_1 e_1),\qquad
 g_i=\frac{T_\Gamma(R_4)(m_i)}{R_4(m_i)} .
 \tag{9}
\]
Indeed \(Q=(x-s)q_1\) with \(q_1\) of degree at most one. Insert (5) in the four old marked conditions and cancel their nonzero factors. They require the remainder of \(T_\Gamma(R_4)V\) modulo \(R_4\) to be divisible by \(M_2\). This remainder has degree at most three, so the quotient is a permitted \(q_1\). Moreover the polynomial part of \(T_\Gamma(R_4)V/R_4\) at infinity is exactly \(T_\Gamma(V)\): the difference from \(\Gamma V/K_m\) decays at least as \(x^{-1}\). Evaluating the remainder at \(m_0,m_1\) proves (9).

At the two measured sites \(W_*=0\), so the required output is \(\mathcal I(D_0V)(m_i)\), denoted \(u_i(V)\). Lower triangularity requires \(u_0\) to be proportional to \(e_0\) on (9), and \(u_1\) to belong to the span of \(e_0,e_1\) there. In particular both must kill the common nullspace of \(e_0,e_1,t_0,t_1\). On the regular chart of the replay this nullspace is spanned by \(V_*=M_2 J_2\), with \(J_2\) the monic quadratic for which \(\operatorname{rem}(\Gamma J_2,K_m)\) has degree at most one. This follows by multiplying the remainder by \(M_2\): its quotient upon division by \(K_m\) has degree at most one and can vanish at both measured sites only if zero.

Although there seem to be two scalar conditions on \(s\), they are dependent. Let \(P_*=M J_2\) and \(\alpha_m=\int_0^1 K(x)M(x)/((x-m)M'(m))\,dx\). Division by \(M\), followed by \(T\perp P_5\), expresses \(\int K\,\mathcal I(P_*)\) as \(\sum_m\alpha_m\mathcal I(P_*)(m)\). The contributions at \(0,s\) vanish. On the other hand, the added shifted Legendre polynomials are orthogonal to \(K\), and changing the order of integration gives
\[
 \int_0^1 K\,\mathcal I(P_*)=\int_0^1 P_* I_K
 =\sum_{K(\zeta)=0}\frac{\Gamma(\zeta)J_2(\zeta)}{K'(\zeta)}=0 .
 \tag{10}
\]
The middle equality is quadrature on the eight roots of \(T\), exact at this degree because \(T\perp P_5\). The last equality is cardinal interpolation of the linear remainder. Thus if both fresh cardinal coefficients are nonzero, it suffices to impose \(\mathcal I(P_*)(m_0)=0\).

The replay jointly solves this equation and the six nontrivial \(T\)-root equations at \(s\in(.8843790964710773133,.8843790964710773134)\), with the fresh measured roots near .05574404 and .54480764. The radius-\(10^{-140}\) outward contraction has center displacement below \(7.7\cdot10^{-441}\), Lipschitz bound below \(1.83\cdot10^{-116}\), and nonsingular central Jacobian. It proves a real solution, without claiming it is the only possible scale away from this box. The two fresh cardinal coefficients are in \((14.55,14.56)\) and \((26.74,26.75)\). The common four-form rank is verified from monomials \(1,x,x^2,x^3\).

## Why neither measured ordering works at this scale

By (10), \(u_0=a e_0+b e_1+c t_0+d t_1\) on \(P_4\), with \(d\ne0\) in the isolated example. The restrictions of \(e_0,e_1\) to (9) are independent by the four-form rank. The first chronological condition therefore fixes \(g_1=-b/d\), leaving \(g_0\) free.

Now take \(\mathcal E=\mathcal I(D_0V)\) and \(Z=\mathcal E/D_0\); division is exact by anchoring. Up to a nonzero factor, the leading coefficient in (8) is the following linear functional of \(V\):
\[
 B_{g_0,g_1}(V)=\sum_{\zeta}
 \frac{\Gamma(\zeta)\operatorname{quo}(Z,M_2)(\zeta)}{K_m'(\zeta)}
 -\sum_{i=0}^1 \frac{g_i Z(m_i)}{M_2'(m_i)} .
 \tag{11}
\]
For verification, begin with the cardinal leading coefficient for the five marked values \(-\mathcal E/f\); the term at \(s\) is zero. Substitute (5) at the other four. Apart from an overall nonzero constant the result is the sum at the four roots of \(R_4\) of \(T_\Gamma(R_4)Z/(M_2R_4')\). Divide \(Z\) by \(M_2\). For its polynomial quotient of degree at most three, extracting the coefficient of \(1/x\) at infinity gives the sum at the \(\zeta\)'s in (11): \(T_\Gamma(R_4)/R_4-\Gamma/K_m=O(x^{-5})\). For the two partial fractions of the proper remainder, cardinal interpolation at \(m_i\) gives \(-g_i\). This proves (11).

For (8) to hold on (9), every three-by-three minor of the rows \(t_0-g_0e_0,\ t_1-g_1e_1,\ B_{g_0,g_1}\) on \(P_4\) must vanish. They are quadratics in \(g_0\). If the .54480764... site is used first, \(g_1\in(-1470.53,-1470.52)\) and the minor on \(1,x,x^2\) has discriminant in \((-1.354,-1.353)10^9\), so it has no real root. For the opposite physical order, \(g_1\in(17147.9,17148.0)\), and the resultant of the minors on \(1,x,x^2\) and \(x^2,x^3,x^4\) lies in \((-7.352,-7.351)10^{19}\). They have no common root. This excludes both orders, irrespective of any choice of the three early donor nodes or remaining output controls in the specified regular chart. The proof did not promote an intermediate terminal moment fit to an order-thirteen tableau.

Run replay.py with Python and python-flint. The code checks the preceding arithmetic input by manifest and uses polynomial differentiation for the scale existence certificate. No native Lean verification or change in an unrestricted stage-count bound is claimed.
