# Independent low four-mark chronology

This is the low chronological part of the earlier fixed-fold
four-mark argument, written without its earlier high-rank argument.
Use distinct real reverse clocks, first clock zero and first row
zero. For the real physical triangular matrix (widehat A)
and physical height (h), assume exactly
[
 widehat A f=Jf+hmathcal T fquad (fin P_5),qquad
 widehat A(hX^q)=hR_qquad(q=0,1,2),
 qquad J=int_0^X.
]
For (T_j=mathcal T X^j), require (T_0=T_1=0,T_2=1)
and (deg T_jle j-2) for (jge2); require
(deg R_qle q+1). Assume absence of each global profile
(h=c X^k) and (q h=c X^k) for nonzero (c), affine
(q), (1le kle3). The main proof checks both absences
with the original signed scalar moments and the actual
old evaluation hull. These low assumptions suffice.

The first four proper \(h_i\) must be live. If the first
zero occurs there, its three marked rows \(h,hX,hX^2\)
have zero target; the at most three earlier proper
nonzero-height donors have a nonsingular Vandermonde
minor and thus zero taps. The remaining two donors are
the origin and the current site \(x_i\) (self). Since
\(h_i=0\), they would integrate \(X(X-x_i)\) exactly
on \([0,x_i]\), impossible as the inputs are zero and
the integral is \(-x_i^3/6\ne0\).

## A fifth proper site is incompatible with the actual low flag

All polynomials in this proof use the same reverse clock \(X\).
Let \(M_4\) be the hull of the origin and first three proper
sites, \(p_0\in P_3\) their height interpolant and
\(n=[X^3]p_0\). Define
\[
 \begin{gathered}
 U=R_0-\mathcal T p_0,\quad
 U_1=R_1-\mathcal T(Xp_0-nM_4),\quad T=\mathcal T M_4,\quad
 W=XU-U_1+nT,\\
 \beta=(Jp_0-p_0U)/M_4,\quad
 C_b=(JM_4+p_0T)/M_4,\quad B_b=(J^2p_0-p_0W)/M_4,\quad
 \lambda=1+U'.
 \end{gathered}
\]
The quotient divisions follow by applying the actual
scalar and marked rows on the first three proper sites
and the origin: \(JM_4=-p_0T,\ Jp_0=p_0U\) there and
\(J(Xp_0-nM_4)=XJp_0-J^2p_0-nJM_4=p_0U_1\).
Their degrees are \(0,1,1\) for \(\beta,C_b,B_b\);
\(U\) is affine and \(T,W\in P_2\).
Differentiation gives \(\lambda J^2p_0=U Jp_0+\beta JM_4\).
At the three earlier live heights this implies, by
degree-two interpolation, \(\lambda W=U^2-\beta T\).
Subtracting gives \(\beta(U+C_b)=\lambda B_b\).

If \(\beta=0\), then \(Jp_0=p_0U\). A nonzero polynomial
\(P\) vanishing at zero with \(JP/P\) affine is a monomial:
differentiate \(JP=P V\); the order at zero forces
\(V(0)=0\), and comparing coefficients in
\(V P'=(1-V')P\) leaves a single exponent.
Thus the first three proper heights are \(c X^k\) for
\(1\le k\le3,\ c\ne0\). This profile cannot be left
later. Indeed the representatives \(P=cX^k, XP\)
have adjusted mark ratios \(X/(k+1),X^2/(k+2)\)
identically, by their degree caps and equality at
the three live samples. At the first proposed departure,
only the self donor could see a nonzero difference
\(e=h-P\); the two true mark equations give
\(de=X e/(k+1)\) and \(dX e=X^2 e/(k+2)\).
At every proper clock \(X\ne0\) these force \(e=0\).
The global profile contradicts the first monomial exclusion in the hypotheses above.

Thus take \(\beta\ne0\). Let \(v\) be the true fourth
proper clock and \(\eta=(h(v)-p_0(v))/M_4(v)\).
Its scalar and two low marked comparisons yield
\[
 d=C_b+\eta T,\qquad (U-d)\eta=\beta,\qquad B_b=\eta W
 \quad\text{at }v .
\]
The last equality is the mark-one equation minus \(v\)
times mark zero using the scalar hull equation.
The earlier identities also give
\(\beta d=U(U\eta-\beta)+\lambda(B_b-\eta W)\).
Consequently \(d^2\eta=0\); as \(\eta\ne0\), \(d=0\).
Set \(\alpha=\eta\ne0\), \(p=p_0+\alpha M_4\)
(the full first-four height interpolant), and
\(M=(X-v)M_4\). Define
\[
 \begin{gathered}
 \mu=v+n/\alpha,\quad q=X-\mu,\quad F=qp-\alpha M\in P_3,\quad
 G=JF,\quad C=R_1-\mu R_0-\mathcal T F,\quad
 U_0=R_0-\mathcal T p,\\
 B_1=(G-pC)/M,\quad B_0=(Jp-pU_0)/M,\quad
 \Delta=B_1'-\alpha,\quad \omega=\alpha C+q B_1 .
 \end{gathered}
\]
Here \(F\ne0\) since \(F=qh\) at four distinct live
proper heights and \(q\) is affine nonconstant.
The first-four reads justify the exact divisions,
\(B_0,B_1\in P_1\) and \(C,U_0\in P_2\).
The two highest coefficients in \(G=pC+M B_1\)
cancel, so \(\omega\) is constant. Then
\((B_1 G)'=\Delta G+\omega p\),
or \(\Delta JG+\omega Jp=B_1G\).

The mark \(\Delta Xq-\omega\) has representative
\(\Delta XF-\omega p\in P_4\), primitive
\((\Delta X-B_1)G\), and adjusted ratio
\((\Delta X-B_1)C\): the last equality has degree
at most three and holds at the four earlier live
proper values. It needs no division by \(\Delta\).
At the true fifth proper, write \(E_q=hq-F,\ E_0=h-p\)
and \(V_q=hC-G\). The paired mark has surplus
\(\Delta X E_q-\omega E_0\) and output
\((\Delta X-B_1)V_q\). Its equation and \(V_q=dE_q\)
give \(d(B_1 E_q-\omega E_0)=0\). The raw identity
\(B_1E_q-\omega E_0=-\alpha V_q\) now implies
\(d^2E_q=0\) and \(V_q=0\).

If \(\omega=0\), then \(G=-(B_1/\alpha)F\), so the
same monomial argument gives \(F=cX^k,\ 1\le k\le3\).
The first four heights satisfy \(qh=F\), and the two
marks \(qh,Xqh\), with scalar representatives \(F,XF\),
have adjusted ratios \(qX/(k+1),qX^2/(k+2)\) by
degree and the four live samples. At any first departure
their actual equations force \(hq=F\) by the same
two distinct self coefficients. A global \(hq=cX^k\)
contradicts the second monomial exclusion in the hypotheses above. Thus \(\omega\ne0\).

Now \(C E_q-qV_q=M\omega\) implies \(C,E_q\ne0\)
at a separated fifth. Hence \(d=0,\ h=G/C\) and the
true first mark gives the clock equation
\[
                              K_5=B_1 U_0-C B_0=0 .
\]
This polynomial has degree at most two: its cubic
coefficient cancels by the top degrees in the two
primitive divisions. It vanishes at the origin, since
\(B_1(0)=-p'(0)C(0)/M'(0)\) and
\(B_0(0)=-p'(0)U_0(0)/M'(0)\).

It also vanishes at the already paid fourth \(v\).
Here are the quotients showing this without a hidden
pole. Set
\[
 b_c=(\beta-\alpha U)/(X-v),\quad
 c_c=(C_b+\alpha T)/(X-v),\quad
 d_c=(B_b-\alpha W)/(X-v).
\]
Their numerators vanish at \(v\).
We have \(U_0=U-\alpha T,\ B_0=b_c+\alpha c_c\);
at \(v\), \(C=qU_0-W,\ B_1=qB_0-d_c\), by
\(F=(X-\mu)p_0-n M_4\). Also
\(\beta c_c=-U b_c+\lambda d_c\), obtained by dividing
the earlier fourth identity with the constant height
parameter \(\eta=\alpha\).
Therefore at \(v\)
\[
 \begin{aligned}
 \lambda K_5(v)&=\lambda(W B_0-d_c U_0)(v)\\
  &=\big((\alpha U-\beta)(T b_c+U c_c)\big)(v)=0 .
 \end{aligned}
\]
If \(\lambda=0\), then \(U'=-1,\ T=U^2/\beta\) and
\(C_b=-U\). Hence \(b_c=\alpha,\ c_c=-\alpha U/\beta\);
both \(U_0(v)\) and \(B_0(v)\) are zero, giving
\(K_5(v)=0\) directly as well.

Finally \(K_5\) cannot be the zero polynomial. If it
were, then
\[
                 B_1(\alpha U_0+q B_0)=\omega B_0 .
\]
The parenthesis has degree at most one by top-degree
cancellation. If \(B_1\) is nonconstant, the parenthesis
is constant, so \(B_0,U_0\) are proportionate to \(B_1,C\)
by the same constant. This gives \(Jp\) proportional
to \(JF\), impossible since \(\deg p=4>\deg F\).
If \(B_1=0\), then \(C=\omega/\alpha\ne0\) and \(B_0=0\).
The equation \(Jp=pU_0\) forces \(p\) proportional
to \(X^4\); \(F=G'=C p'\), so
\(M=(qp-F)/\alpha\) has a multiple root at zero, impossible.
If \(B_1\) is a nonzero constant, \(Jp=(B_0/B_1)G\).
Put \(L_0=B_0/B_1\), an affine polynomial. Then
\(p=L_0G'+L_0'G\) and
\(G'=(\omega/B_1)p-(\alpha/B_1)G\).
Since \(\deg p=4\), \(L_0'\ne0\) and \(\deg G=4\).
The resulting affine-coefficient first-order equation
\[
       (1-\omega L_0/B_1) G'
            =(\omega L_0'/B_1-\alpha/B_1)G
\]
forces \(G\) proportional to \(X^4\): \(G(0)=0\)
forces the affine coefficient of \(G'\) to vanish
at zero, then compare powers. Again \(p,F\) are
divisible by \(X^3\) and \(M=(qp-F)/\alpha\) has a
multiple origin. This exhausts the cases.

Thus \(K_5\) is a nonzero polynomial of degree at
most two whose two roots are the origin and the fourth
proper. It cannot vanish at the actual distinct fifth.
