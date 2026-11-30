# A regular rank-four old bank never reaches its seventh physical row

This is a scoped real DIRK14 obstruction before any late-row or
quadrature search. It concerns the degree-six, ten-old, four-copy
bank with zero first scalar defect, an actual grade-six defect
rank three, and an actual grade-seven defect rank four. We assume
at least four distinct dirty clock labels and **no dirty clock
zero**. A zero-height clean row at clock zero is required and is
not excluded. Zero-dirty, fewer dirty labels, or a nonzero first
defect are not covered. No stage lower bound is asserted.

## Reduction to literal scalar and marked rows

For the actual causal bank \(A\), with \(c=A1\), put
\(h=A c^2-c^3/3\), and let \(F_j\) be the span of true
rooted deviations through size \(j\). Assume \(Ac=c^2/2\).
Clock multiplication and unary graft send \(F_j\) into \(F_{j+1}\).
The four independent clock pads of \(h\) then give
\(F_6=hP_2,\ F_7=hP_3\) by the stated ranks. Also \(h^2\in F_7\):
expand the true two-size-three-child profile
\((A c^2)^2=c^6/9+2c^3h/3+h^2\).
Thus a single cubic has the \(h\)-values at every dirty site.

The degree-six decoder reproduces the seven scalar columns and kills
\(F_6\), so those columns together with \(h,ch,c^2h\) form a
basis of the ten old coordinates. In particular no two rows can
give the same pair \((c,h)\). There are therefore six distinct
dirty clocks (a repeated dirty clock would have the same cubic
height), and the zero-height sites are exactly the four literal
evaluation copies. The first row has clock zero, since \(Ac=c^2/2\)
at its one-tap row forces \(c_1=0\). An exact copy at a nonzero
clock cannot appear before four dirties: its three marked zero
outputs kill all at-most-three dirty taps by Vandermonde, after
which origin and self alone cannot integrate \(X\) and \(X^2\).

Let \(X\) in this packet denote the original old clock, \(J=\int_0^X\),
and \(P_d=\mathbb R[X]_{\le d}\). The actual conditions imply
\[
 A q=Jq+h T(q)\ (q\in P_5),\quad T(1)=T(X)=0,\quad T(X^2)=1,
 \quad \deg T(X^j)\le j-2\quad(2\le j\le5),
\]
and \(A(X^j h)=h R_j\) with \(\deg R_j\le j+1\) for \(j=0,1,2\).
Here and below polynomial expressions on physical coordinates
are evaluated at the actual clocks. The degree caps follow from
\(F_4=\langle h\rangle,F_5=hP_1,F_6=hP_2,F_7=hP_3\):
if a smaller flag had an additional independent vector, its
clock pads cannot fit these spaces on six distinct dirty
clocks. Explicitly \(F_a\subset hP_2\) for \(a=4,5\); multiplying
by \(X^{6-a}\) and comparing degrees on the six live labels gives
\(F_a\subset hP_{a-4}\). The stated reads are unary grafts of
scalar bushes or actual deviation inputs.

## The first clean must repeat the fourth dirty clock

Let \(M_4\) be the hull of the origin and first three dirty
clocks, and \(p_0\in P_3\) their interpolated height. Set
\(n=[X^3]p_0,\ U=R_0-T(p_0),\
U_1=R_1-T(Xp_0-nM_4),\ T_m=T(M_4),\
W=XU-U_1+nT_m,\ \lambda=1+U'\).
The four actual donor labels give the exact divisions
\[
 Jp_0=p_0U+\beta M_4,\qquad JM_4+p_0T_m=M_4 C_b,\qquad
 J^2p_0=p_0 W+M_4 B_b .
\]
Here \(\beta\) is constant and \(C_b,B_b\) are affine.
Differentiating the first identity gives
\(\lambda J^2p_0=U Jp_0+\beta JM_4\).
At the three live earlier sites this gives, by degree two,
\(\lambda W=U^2-\beta T_m\); subtracting gives
\(\beta(U+C_b)=\lambda B_b\).

If \(\beta=0\), \(Jp_0=p_0 U\) forces \(p_0=dX^k\) for
\(1\le k\le3\): differentiation and the order at zero
force \(U\) to be proportional to \(X\), then compare
coefficients. The two adjusted mark ratios for \(p_0,Xp_0\)
are \(X/(k+1),X^2/(k+2)\), by their three earlier live
samples and degree caps. At a first departure from this
height shape, only the new self can see the departure \(e\).
Its two equations are \(d_{\rm self}e=Xe/(k+1)\) and
\(d_{\rm self}Xe=X^2e/(k+2)\). A nonzero clock cannot
depart, so a nonzero clean row cannot occur. All zero
clocks except the initial origin are excluded here by the
zero-dirty and no-identical-row hypotheses.

Thus \(\beta\ne0\), so \(n\ne0\). At the distinct fourth
dirty clock \(v\) put
\(\alpha=(h_v-p_0(v))/M_4(v)\) and let \(d\) be its self.
Its actual scalar hull and two leading marks give, at \(v\),
\[
 d=C_b+\alpha T_m,\qquad (U-d)\alpha=\beta,\qquad
 B_b=\alpha W .
\]
The third follows by subtracting the \(Xh\) equation from
\(v\) times the \(h\) equation and using the scalar hull
read \(JM_4+hT_m=d M_4\). The earlier polynomial identities
give \(\beta d=U(U\alpha-\beta)+\lambda(B_b-\alpha W)\),
so \(d^2\alpha=0\). Since \(\alpha\ne0\), \(d=0\) and
\(\alpha=\beta/U(v)\).

Write \(p=p_0+\alpha M_4,\ M=(X-v)M_4,\
\mu=v+n/\alpha,\ q=X-\mu,\ F=qp-\alpha M\in P_3,\
G=JF,\ C=R_1-\mu R_0-T(F),\ U_0=R_0-T(p)\).
The paid height is \(p\) and the paid \(qh\) is \(F\)
on all five earlier labels. In particular
\[
 G=p C+M B_1,\qquad Jp=pU_0+M B_0
\]
with \(B_0,B_1\) affine and \(C,U_0\) quadratic. Since
\(\alpha G=p(\alpha C+qB_1)-F B_1\), the polynomial
\(\omega=\alpha C+qB_1\) is constant. With
\(\Delta=B_1'-\alpha\) we get \((B_1G)'=\Delta G+\omega p\).
The mark \(h(\Delta Xq-\omega)\) has the earlier scalar
representative \(\Delta X F-\omega p\), primitive
\((\Delta X-B_1)G\), and adjusted ratio
\((\Delta X-B_1)C\) by the four earlier live samples and
degree three. This holds also when \(\Delta=0\).

If \(\omega=0\), \(G=-(B_1/\alpha)F\) forces
\(F=aX^k\) by the same monomial argument. It is nonzero
because \(qh\) is not zero on four different live labels.
The marks \(qh,Xqh\) then propagate \(qh=F\) by the same
two incompatible self coefficients at a nonzero first
departure, including at a repeated clock. This forbids a
nonzero clean row. We may assume \(\omega\ne0\).

At the next physical row put \(E_q=hq-F,\ E_0=h-p,\
V_q=hC-G\) at its clock. The true two marked comparisons
and the raw polynomial identity give
\[
 dE_q=V_q,\quad
 d(\Delta X E_q-\omega E_0)=(\Delta X-B_1)V_q,\quad
 B_1 E_q-\omega E_0=-\alpha V_q .
\]
Thus \(d V_q=0\), and then \(V_q=0\) in the reals.
For a clock outside \(M\), \(C E_q-qV_q=M\omega\)
forces \(E_q\ne0\), so \(d=0\) and the \(h\) read gives
\(hU_0=Jp\). Consequently
\[
 K_5=B_1 U_0-C B_0=0
\]
there, from the two primitive divisions. For a clean row at
an earlier dirty clock, \(V_q=0\) implies \(G=0\) and
\(C=0\) since \(p\ne0\). Then \(\omega=q B_1\ne0\) gives
\(E_q=-qp\ne0\), so again \(d=0,\ Jp=0,\ U_0=0\).
In particular \(K_5=0\) in the repeated case too.

The polynomial \(K_5\) has degree at most two, by the
top degree terms of the two primitive divisions. It vanishes
at \(0\) because
\(B_1(0)=-p'(0)C(0)/M'(0)\) and
\(B_0(0)=-p'(0)U_0(0)/M'(0)\).
To check it at \(v\), divide the vanishing numerators at
\(v\) to form
\[
 b_c=(\beta-\alpha U)/(X-v),\quad
 c_c=(C_b+\alpha T_m)/(X-v),\quad
 d_c=(B_b-\alpha W)/(X-v).
\]
Then \(U_0=U-\alpha T_m,\ B_0=b_c+\alpha c_c\);
at \(v\), \(C=qU_0-W,\ B_1=qB_0-d_c\), from
\(F=(X-\mu)p_0-nM_4\).
Using \(\beta c_c=-U b_c+\lambda d_c\) we get
\[
 \lambda K_5(v)=\lambda(W B_0-d_c U_0)(v)
       =[(\alpha U-\beta)(T_m b_c+U c_c)](v)=0.
\]
If \(\lambda=0\), \(U'=-1,T_m=U^2/\beta,C_b=-U\);
then \(b_c=\alpha,c_c=-\alpha U/\beta\), so \(U_0(v)\)
and \(B_0(v)\) are both zero.

Finally \(K_5\) is nonzero. If it were zero,
\(B_1(\alpha U_0+q B_0)=\omega B_0\).
The parenthesis has degree at most one (use
\(\alpha Jp=p(\alpha U_0+q B_0)-F B_0\)).
If \(B_1\) is nonconstant, the parenthesis must be
constant and then \(B_0,U_0\) are proportional to
\(B_1,C\). This contradicts \(\deg Jp>\deg G\).
If \(B_1=0\), then \(C=\omega/\alpha\ne0\), \(B_0=0\),
and \(Jp=pU_0\) gives \(p\propto X^4\); \(F=Cp'\)
then gives a multiple origin in \((qp-F)/\alpha=M\).
If \(B_1\) is a nonzero constant, set \(L=B_0/B_1\).
One has \(Jp=L G\) with \(L\) affine nonconstant and
\(\deg G=4\). Differentiating and using
\(F=(\omega p-\alpha G)/B_1\) yields
\[
 (1-\omega L/B_1)G'=(\omega L'/B_1-\alpha/B_1)G.
\]
The order at zero and coefficient comparison force
\(G\propto X^4\), and again \(p,F\) vanish to order at
least three at zero, giving the same contradiction.

Thus the fifth post-origin row cannot be separated. It
cannot be a repeated dirty row by the feature guard, nor
another zero clock by the hypotheses. It is a clean row
repeating \(v\), with self zero as proved above.

## Exact shape forced by that clean row

Rescale the nonzero \(v\) to \(1\), denote \(U=u+\ell X\),
and keep \(p_0\) with arbitrary nonzero cubic leading factor.
Let \(m_j=\int_0^1 X^j(1-X)p_0(X)\,dX\).
The clean row integrates \(P_5\) and has no self, so on the
five previous scalar donors it requires all four true moments
\(JM(1)=Jp(1)=J(Xp)(1)=J(X^2p-\alpha X M)(1)=0\).
Here the last polynomial is obtained by canceling the sole
degree-six term and still agrees with the true input on
the old donors. Substituting
\(p=[Jp_0+\ell(1-X)p_0]/(u+\ell)\) and
\(\alpha M=(X-1)(Jp_0-U p_0)/(u+\ell)\) converts them to
\[
 (1/2-u)m_0-(1/2+\ell)m_1=0,\quad
 (1+\ell)m_0=0,\quad m_0/2+(1/2+\ell)m_1=0,\quad
 m_0/2+(1/2-u)m_1=0.
\]
The already live \(u+\ell=U(1)\) forces \(m_0=m_1=0\).
For the monic cubic factor this gives exactly
\(P=X(X^2-X+1/5)\). Rescale the height by its nonzero
leading factor in the following zero tests. Put
\(K=JP-(u+\ell X)P,\ M_4=K/(1/4-\ell),\
L_4=(X-1)M_4/X,\ M=XL_4,\
\alpha=(1/4-\ell)/(u+\ell),\ p=P+\alpha M_4,\
H=p-\alpha L_4\).
The true dirty cubic is \(H\), up to the same factor.
We have \(u\ne0\) by the constant coefficient of \(K/X\)
and the three distinct nonzero earlier dirty clocks;
also \(4\ell-1\ne0,\ u+\ell\ne0\) and \(H\) is invertible
modulo the squarefree \(L_4\) by the live heights.

## The seventh physical row cannot be dirty

At a proposed fifth dirty \(t\) its height is \(H(t)\).
All dirty donors use \(H\); the two clean donors at \(0,1\)
can differ. Define \(S_j=R_j-T(X^j H)\) in the original
height units (ratios are unchanged by the common scaling).
Let \(m_0,m_1\) denote the taps on those clean donors
times \(H(0),H(1)\). The actual marked comparisons are
\[
 J(X^j H)(t)-H(t)S_j(t)=m_0\,0^j+m_1,\quad j=0,1,2,
\]
with \(0^0=1\). Subtracting \(j=1\) from \(j=2\)
gives the gate \(J(X(X-1)H)-H S=0\), where
\(S\) is the cubic interpolant of \(J(X(X-1)H)/H\) at
the first four dirty labels. On those earlier rows the
clean donor \(1\) is not yet available, and the origin
term is zero for \(j=1,2\).

For the remaining gate put \(F_j=J(X^j H)-H S_j\).
The actual \(j=0\) minus \(j=1\) gives
\(F_0(t)-F_1(t)=m_0\). The polynomial \((X-t)L_4\)
is supported only on the first origin when sampled on
all available rows. Since \(H(0)=-\alpha L_4(0)\),
the scalar law therefore gives
\[
 t m_0=\alpha [J+H(t)T]\big((X-t)L_4\big)(t).
\]
In original units \(\alpha\) and \(H\) carry the common
height factor; the displayed zero test is homogeneous.
Use \(p=H+\alpha L_4\) and \(XJp-J(Xp)=J^2p\).
The resulting necessary gate is
\[
 J^2p(t)-H(t)R(t)+(1-t)F_1(t)=0 ,
\]
where \(R\) is the cubic interpolant of \(J^2p/H\) at
the first four dirty labels. Also \(S_1\) is the quadratic
interpolant of \(J(XH)/H\) there. Both facts follow
by evaluating the actual early \(h,Xh\) on their
polynomial representatives \(p,Xp\) and \(XH\).
The \((1-t)F_1(t)\) term is needed for the unpadded
true mark; omitting it gives a spurious real curve.

The two gate polynomials are divisible by \(L_4\).
On a genuinely new dirty label \(L_4(t)\ne0\).
The exact replay computes the two quadratic quotients
using inverse of \(H\) modulo \(L_4\); their resultant is
\[
                  \frac{u^2(4\ell-1)^4}{921600(u+\ell)^6}\ne0.
\]
This excludes every dirty seventh row in the regular flag,
including a leading-coefficient degree drop.

## The seventh physical row cannot be clean either

A new clean clock \(y\) differs from \(0,1\) by the live
features. Write \(q=(X-1)p,\ r=X(q-\alpha M)\), each
of degree at most five. On the six earlier physical
rows they are the actual inputs \((X-1)h,\ X(X-1)h\),
including the repeat at \(1\). A clean self \(d\) must
therefore obey the **unsquared** equations
\[
 JM(y)=d M(y),\quad Jq(y)=d q(y),\quad Jr(y)=d r(y).
\]
At a separated \(y\), elimination of \(d\) gives the two
quotients of \(M Jq-JM q\) and \(M Jr-JM r\) after removing
only powers of \(y,y-1\):
\[
 (4\ell-1)(5y^2-5y)+4\ell-2=0,\qquad
 (60u+5)y^2-60u y+12u=0.
\]
They choose
\(\ell=(5y^2-5y+2)/(4(5y^2-5y+1))\) and
\(u=-5y^2/(12(5y^2-5y+1))\); the denominator is live by
the first numerator equation. Substitution gives
\[
 K/X=-(X-y)(3X^2-2Xy-2X+y)/(12(5y^2-5y+1)).
\]
Thus the allegedly separated clock is an earlier dirty
clock after all.

At an actual repetition at \(y\ne0,1\), \(M(y)=0\) and
\(r(y)=yq(y)\) give \(JM(y)=0,\ Jr(y)-y Jq(y)=0\);
we do not divide by \(M(y)\). The two remaining linear
equations in \(u,\ell\) have determinant
\(16(y-1)^2(5y-3)\) after harmless nonzero factors.
Their numerators eliminate to
\(16(y-1)^2(5y-3)(u+\ell)=0\), so \(u+\ell\ne0\) is
impossible unless \(y=3/5\). At \(3/5\) the same two
numerators require \(4(u+\ell)+1=0\) and
\(20(u+\ell)+3=0\), inconsistent.
This rules out the second nonzero clean seventh row
without treating a collision as a limit of the separated solve.

No seventh row remains. The proof uses the true low rooted
flags, actual causal donor comparisons and old decoder visibility
through the feature basis. It does not use late weights or a new
order condition inferred from numerical residuals.

Replay with Python and SymPy:

~~~sh
PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
