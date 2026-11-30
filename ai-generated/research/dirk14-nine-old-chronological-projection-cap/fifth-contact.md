# Exact fifth-contact exclusion used by the repeat-free corollary

Assume the actual normalized lower-triangular reverse laws
\[
 A p=Jp+h T(p)\ (p\in P_5),\qquad A(X^j h)=h R_j\ (j=0,1,2),
\]
with \(T(1)=T(X)=0,T(X^2)=1\), \(\deg T(X^j)\le j-2\),
and \(\deg R_j\le j+1\). The distinct chronological sites
start at zero. In the full scalar rule assume \(H=b_{\rm late}h
\perp B P_7\), where \(B\) is the cubic hull of the old weighted
sites and quadrature is exact through degree thirteen. We give
the purely local algebra and the two scalar traps.

The first four proper \(h\)'s are live. If a first zero
occurred there, the \(h,Xh,X^2h\) outputs kill all taps on the
at-most-three earlier live heights. The remaining zero-origin
and self inputs cannot give the exact scalar \(X,X^2\) reads
at a nonzero clock with \(h=0\).

Let \(M_4\) be the hull of the origin and the first three
proper sites, \(p_0\) the cubic height interpolant there,
\(n=[X^3]p_0\). Set
\[
 U=R_0-T(p_0),\quad U_1=R_1-T(Xp_0-nM_4),\quad T_m=T(M_4),
 \quad W=XU-U_1+nT_m,\quad \lambda=1+U'.
\]
The actual low reads give exact divisions
\[
 Jp_0=p_0U+\beta M_4,\quad JM_4+p_0T_m=M_4 C_b,\quad
 J^2p_0=p_0 W+M_4 B_b,
\]
where \(\beta\) is constant and \(C_b,B_b\) are affine.
Differentiating the first gives
\(\lambda J^2 p_0=U Jp_0+\beta JM_4\), hence at the three
earlier live labels \(\lambda W=U^2-\beta T_m\).
Both sides have degree two, so the identity is global and
\(\beta(U+C_b)=\lambda B_b\).

If \(\beta=0\), \(Jp_0=p_0U\) forces \(p_0=aX^k\), \(1\le
k\le3\): the order at zero makes \(U\) proportional to \(X\),
and differentiation compares powers. The true adjusted
marks for \(p_0,Xp_0\) are \(X/(k+1),X^2/(k+2)\).
At a first departure of height \(e\ne0\), only the self
can see the surplus. Its two equations force its self
coefficient both \(X/(k+1)\) and \(X/(k+2)\), impossible
at a nonzero clock. So the monomial relation persists on
the whole late block. Testing \(H\) by \(B^2\) would then
give \(a\int X^k B^2=0\), impossible; old sites drop out
and the degree is at most nine.

Assume \(\beta\ne0\). At the fourth proper clock \(v\), let
\(\alpha=(h(v)-p_0(v))/M_4(v)\). The true scalar hull and two
marked surplus reads give
\[
       d=C_b+\alpha T_m,\quad (U-d)\alpha=\beta,\quad
       B_b=\alpha W
\]
at \(v\). For the last equation subtract the \(Xh\) read
from \(v\) times the \(h\) read using \(JM_4+hT_m=dM_4\).
The previous polynomial identities imply
\(\beta d=U(U\alpha-\beta)+\lambda(B_b-\alpha W)\).
Thus \(d^2\alpha=0\), so \(d=0,\ \beta=\alpha U(v)\).

Put \(p=p_0+\alpha M_4,\ M=(X-v)M_4,\ \mu=v+n/\alpha\),
\(q=X-\mu,\ F=qp-\alpha M,\ G=JF\). Then \(\deg F\le3\);
it is the actual \(qh\) polynomial on the first five labels.
Set \(C=R_1-\mu R_0-T(F)\) and \(U_0=R_0-T(p)\). The
true old reads give the divisions \(G=pC+MB_1,\ Jp=pU_0+MB_0\)
with affine \(B_1,B_0\), quadratic \(C,U_0\).
The identity \(\alpha G=p(\alpha C+qB_1)-F B_1\) shows
\(\omega=\alpha C+qB_1\) is constant, since \(\deg p=4\).
Let \(\Delta=B_1'-\alpha\). Direct differentiation gives
\((B_1G)'=\Delta G+\omega p\).
The actual mark \((\Delta Xq-\omega)h\) has earlier scalar
representative \(\Delta XF-\omega p\), primitive
\((\Delta X-B_1)G\), and adjusted output ratio
\((\Delta X-B_1)C\): the last identity is checked at the
four earlier live sites with degree at most three.

If \(\omega=0\), \(JF=-(B_1/\alpha)F\) forces the nonzero
\(F=aX^k\) for \(1\le k\le3\), by the same monomial argument.
Then \(qh=F\) persists globally by the two-mark self
comparison on \(qh,Xqh\). Testing \(H\) by \(q B^2\) gives
\(a\int X^k B^2=0\), again impossible; \(\deg(q B)=4\le7\)
and the scalar degree is at most nine. Thus \(\omega\ne0\).

At a fifth proper site set \(E_q=hq-F,\ E_0=h-p,\ V_q=hC-G\).
The two actual comparisons give
\(dE_q=V_q\) and
\(d(\Delta XE_q-\omega E_0)=(\Delta X-B_1)V_q\).
Since \(B_1E_q-\omega E_0=-\alpha V_q\), this implies
\(dV_q=0\), hence \(V_q=0\). Also
\(CE_q-qV_q=M\omega\) is nonzero at a separated site.
Thus \(d=0\), \(hU_0=Jp\), and the polynomial
\[
                         K_5=B_1 U_0-C B_0
\]
must vanish at the new clock, by the two primitive divisions.

The degree of \(K_5\) is at most two, because
\(M K_5=G U_0-Jp C\) has degree at most seven.
At zero it vanishes: \(B_1(0)=-p'(0)C(0)/M'(0)\) and
\(B_0(0)=-p'(0)U_0(0)/M'(0)\). At \(v\), define
\[
 b_c=(\beta-\alpha U)/(X-v),\quad
 c_c=(C_b+\alpha T_m)/(X-v),\quad
 d_c=(B_b-\alpha W)/(X-v).
\]
They are polynomials, and \(U_0=U-\alpha T_m,\ B_0=b_c+\alpha c_c\).
Since \(F=(X-\mu)p_0-nM_4\), at \(v\) we have
\(C=qU_0-W,\ B_1=qB_0-d_c\). With
\(\beta c_c=-U b_c+\lambda d_c\) we obtain
\[
 \lambda K_5(v)
 =\lambda(W B_0-d_c U_0)(v)
 =[(\alpha U-\beta)(T_m b_c+U c_c)](v)=0 .
\]
If \(\lambda=0\), then \(U'=-1,T_m=U^2/\beta,C_b=-U\);
\(b_c=\alpha,c_c=-\alpha U/\beta\) give \(U_0(v)=B_0(v)=0\)
directly, so again \(K_5(v)=0\).

Finally \(K_5\) is not identically zero. Otherwise
\(B_1(\alpha U_0+q B_0)=\omega B_0\), where the parenthesis
has degree at most one from \(\alpha Jp=p(\alpha U_0+q B_0)-FB_0\).
If \(B_1\) is nonconstant, the parenthesis must be constant;
then \(B_0,U_0\) are proportionate to \(B_1,C\) and \(Jp\)
to \(G\), contrary to their degrees. If \(B_1=0\), then
\(C=\omega/\alpha\ne0\), \(B_0=0\), \(Jp=pU_0\), so
\(p\propto X^4\) and \(F=Cp'\). This makes
\(M=(qp-F)/\alpha\) have a multiple origin. If \(B_1\) is a
nonzero constant, \(Jp=L G\) with \(L=B_0/B_1\) affine
nonconstant and \(\deg G=4\). Then
\((1-\omega L/B_1)G'=(\omega L'/B_1-\alpha/B_1)G\).
The order at zero forces the affine coefficient of \(G'\)
to vanish there; comparing powers gives \(G\propto X^4\).
Again \(p,F\) vanish to order at least three, and \(M\) would
have a multiple origin. These contradictions exhaust the cases.

The only two roots of \(K_5\) are therefore zero and \(v\).
Neither is an allowed separated fifth proper clock.
