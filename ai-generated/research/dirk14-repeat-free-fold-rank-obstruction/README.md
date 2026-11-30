# Real order fourteen is impossible in the fully live, repeat-free fixed 8+12 fold

This is a scoped result for the three-copy, degree-five old decoder
with the exact folded identities specified below. The twelve reverse
clocks and three weighted old-copy clocks are all distinct and live.
No choice of the signed fifteen-site degree-thirteen quadrature
parameter completes this fold. The numerator of the first weighted
defect is not assumed constant, and the four-mark flag is not assumed:
it is forced by actual rooted annihilation. This is not a lower
bound for unrestricted twenty-stage DIRK.

Use real reflected clock \(X=1-c\), with any common nonzero units
absorbed into the reverse block. Write \(P_d=\mathbb R[X]_{\le d}\),
and \(Jp\) for the primitive with zero constant. Polynomial vector
statements are evaluated on the twelve actual reverse labels.

## Exact fixed-bank hypotheses

Let \(B\) be the monic cubic of the three old-copy clocks in the
reflected coordinate, including the root \(1\). All three roots are
simple and disjoint from the twelve reverse clocks; among all fifteen
sites use actual scalar weights exact on \(P_{13}\), with live
reverse weights \(b_i\). Let \(N_{ji}\) be the reverse transpose
stencil, with donor \(j\) not later than output \(i\).

Let \(Z(v)\) denote the residual after the old degree-five decoder,
and \(Z_m\) the nested span of these residuals for actual elementary
stage vectors through size \(m\). The fixed bank has the following
exact identities (it is enough to assume the indicated containment
at size seven):
\[
 \begin{gathered}
 BP_3\subset Z_7,\qquad
 Z(X^kv)-X^k Z(v)\in BP_{k+2}\quad (1\le k\le5),\\
 Z(Av)-N Z(v)\in BP_3 .
 \end{gathered}
\]
They are the old-copy evaluation and integration identities:
the differences are polynomials of degrees at most \(k+5\) and
\(6\), respectively, and vanish at all three evaluated copies.
Multiplying by \(X^k\) adds at most \(k\) clock leaves (expand
the affine clock), and \(A\) adds a unary root. In particular
\(BP_{m-4}\subset Z_m\) for \(7\le m\le13\), by iterating the
first identity at \(k=1\).

The actual folded integration-by-parts identity for \(0\le j\le6\)
identifies the scalar transpose defects
\[
 D_j=N^T(bX^j)-bX^{j+1}/(j+1)
\]
as the dual coefficients on \(Z(v)\) of the difference of the
two corresponding weighted primitive tests. For actual order
fourteen this gives \(D_j\perp Z_{13-j}\): both tests against a
rooted input of size \(m\) are paid when \(m+j+1\le14\).
This identity is a hypothesis about the true physical fold with
its old rows, not an order condition assumed for an arbitrary
forward table.

Two consequences of the exact difference identities will be
used throughout. If \(v\perp Z_m\), \(m\ge8\), then
\(N^T v\perp Z_{m-1}\) by the unary identity and \(BP_3\subset
Z_m\). For \(k\le m-8\) we likewise have
\(X^k v\perp Z_{m-k}\): append the clock factors and subtract the
polynomial remainder \(BP_{k+2}\subset Z_m\). The case \(k=0\)
is immediate.

## No five-dimensional top test space

Write \(L_{12}\) for the monic hull of the reverse clocks and
\(K_i=1/[B(X_i)L_{12}'(X_i)]\). On twelve distinct sites,
annihilating \(BP_d\) is equivalent to having the form
\(K P_{10-d}\), for \(d=3,4,\ldots,9\). Indeed the indicated
coefficient products have degree at most ten and their
barycentric sum vanishes; the \(d+1\) weighted Vandermonde rows
are independent, so dimensions give equality.

Suppose five independent marked vectors \(K m\), \(m\in P_6\),
annihilate \(BP_4\) and their actual transposes lie in \(K P_7\).
Choose \(p\in P_6\) and \(m\) in the five-dimensional mark space
to solve
\[
                  b_i p(X_i)=K_i m(X_i)
\]
on the first eleven chronological reverse labels. There are
twelve coefficients and eleven homogeneous equations. A nonzero
solution has \(p\ne0\): if \(p=0\), a degree-six \(m\) vanishes
at eleven live \(K_i\). The two paired inputs have identical
actual transpose outputs on the first eleven by causality.
Every scalar \(p\in P_6\) has
\(N^T(bp)=bJp+D_p\), with \(D_p\in K P_7\) since each
\(D_j\perp BP_3\). Thus on the first eleven
\[
                        b_i F(X_i)=K_i U(X_i),
                 \quad F=Jp\ne0,\quad U\in P_7 .
\]
This argument is raw; there is no division by weights in this
rank step.

Set \(\Phi(X)=B(X)(X-X_{12})\) and let \(L\) be the eleven-label
retained hull. Then \(\Phi(X_i)K_i=1/L'(X_i)\) there.
All four omitted scalar sites are roots of \(\Phi\).
Signed scalar exactness and leading cardinal coefficients give
\[
 \begin{aligned}
 \int_0^1\Phi F a
   &=\sum_{i\le11}\frac{U(X_i)a(X_i)}{L'(X_i)}=0
                       &&(a\in P_2),\\
 \int_0^1\Phi F'a
   &=\sum_{i\le11}\frac{m(X_i)a(X_i)}{L'(X_i)}=0
                       &&(a\in P_3).
 \end{aligned}
\]
The two integrand degrees are \(4+7+2=13\) and \(4+6+3=13\);
the numerator degrees are at most \(7+2=9\) and \(6+3=9\),
so the degree-ten coefficient of interpolation on eleven
sites is zero. Integration by parts uses \(F(0)=\Phi(1)=0\)
and gives \(\int \Phi'F P_3=0\). Since \(\Phi\) is
squarefree, \(\Phi P_2+\Phi'P_3=P_6\): the dimensions are
three and four with zero intersection (a nonzero common
multiple has degree at least seven). Test with \(F/X\in P_6\)
to get the impossible equality
\(\int_0^1 X(F/X)^2=0\).

In particular \(\dim Z_8^\perp\le4\): its members annihilate
\(BP_4\), and their transposes annihilate \(Z_7\supset BP_3\).
No chosen coupling of scalar dual directions is used here.

## Actual order forces the common four-mark low flag

If \(D_0\ne0\), then its \(K\)-numerator has degree at most
one (\(D_0\perp BP_9\)), so it is nonzero on at least eleven
sites. The six directions \(D_0 X^k\), \(0\le k\le5\),
are independent and lie in \(Z_8^\perp\) by clock padding.
Likewise \(D_1\ne0\) would have numerator degree at most
two, support at least ten, and give five directions
\(D_1 X^k\), \(0\le k\le4\). Thus \(D_0=D_1=0\).

Now divide by the live weights to use the scalar-normalized
matrix \(\widehat A_{ij}=N_{ji}b_j/b_i\). At its first row,
the two exact equations pay \(1,X\); its single diagonal is
the first clock and its square must equal half the square
of that clock. Hence the first clock is \(0\) and the
diagonal is zero. The scalar and marked transposes at this
row are zero. At the first proper clock \(x\ne0\),
the exact \(1,X\) row is trapezoidal on \(0,x\).
Consequently \(H=D_2\) has \(H_i/b_i=x^3/6\ne0\) there.

The nonzero \(H\) annihilates \(Z_{11}\), hence is in
\(K P_3\) and has at least nine live values. Clock padding
puts \(H P_3\) inside \(Z_8^\perp\); its four directions
are independent, so \(Z_8^\perp=H P_3\).
For \(2\le j\le5\), padding \(D_j\) by all powers through
\(5-j\) puts the resulting directions in \(H P_3\).
In particular \(D_j=H T_j\), and the highest pad gives
\(\deg T_j\le j-2\), by equality at the nine or more
nonzero sites of \(H\) and the degree bound six.
For \(0\le q\le2\), similarly
\(S_q=N^T(H X^q)\perp Z_{10-q}\). Padding through
\(2-q\) proves \(S_q=H R_q,\ \deg R_q\le q+1\).
Thus the actual low equations, with \(h_i=H_i/b_i\), are
\[
 \widehat A p=Jp+h\mathcal T p\quad(p\in P_5),\qquad
 \widehat A(h X^q)=h R_q\quad(q=0,1,2),
\]
where \(\mathcal T X^j=T_j\in P_{j-2}\) for \(2\le j\le5\),
\(T_0=T_1=0,T_2=1\). In addition \(H\perp BP_7\).
Only these low equations and this annihilation will be used.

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
The global profile contradicts \(H\perp BP_7\):
test \(H\) against \(B^2\) and use degree-thirteen
quadrature to get \(c\int_0^1 X^k B^2=0\).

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
contradicts \(H\perp BP_7\) by testing against \(q B^2\)
and using scalar quadrature. Thus \(\omega\ne0\).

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
This closes the fully live repeat-free fixed fold,
without assuming a particular constant-cofactor flag,
a diagonal sign, or a quadrature parameter. Repeated
clocks, a different old copy/decoder identity, or a
different stage budget are outside the result.
