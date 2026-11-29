# Two grade-five clean flag gates in the four-clean nonhalf ERK11 chart

**Result.** Two new paid equations go beyond the grade-four clean-edge model.
Either independently excludes, in characteristic zero, (i) the entire
linear carrier-profile slice \(t=2\), and (ii) the one exceptional chart in
solving the chronological primitive for \(t\). The exclusions therefore
also hold over the reals. The generic nonhalf family and the overall
ERK11 stage interval 17–18 remain open.

## Premises and physical order

Continue the [four-clean nonhalf chart](../erk11-nonhalf-four-clean-tail/README.md)
and its inherited maximal endpoint hypotheses. The six physical clean rows
have clocks \(0,r,s,u,\theta,1\) in that order; \(r,s,u\) are mutually
distinct and nonzero but are not put in scalar order. Here
\(y=1-\theta\ne0\), \(Q=2(t-2)(1-X)^2+3y(1-X)-ty^2\), and \(U\) is the
literal clean selector of grade two, with model \(Q\). Thus \(U=0\)
at carriers and \(U_i=Q(c_i)\) at every clean row. Clean rows are forward
point exact through grade four, and the inherited weighted adjoint
\(A^*=B^{-1}A^{\mathsf T}B\) integrates \(U\) and \(CU\) backward
there. These adjoint reads use the original method's paid grades;
no order is assumed of a reversed method.

Let \(d_i=b_iQ(c_i)\) at a clean row and write
\(I_j(x)=\int_0^x z^jQ(z)\,dz\), \(J_j(x)=\int_x^1 z^jQ(z)\,dz\).
The earlier paid chronological condition is \(I_1(r)=0\).

## 1. Forward pressure without an edge pivot

The actual vector \(f=A(C^2 U)-I_2(C)\) is pure of grade five.
Pair it with the grade-five vector \(UP(C)\), with
\(P(X)=(X-u)(X-\theta)(X-1)\). The total grade is ten. The
carriers contribute zero by \(U\), the last three clean rows by \(P\),
and the origin because \(f_0=0\). At \(r\) only the clock-zero
clean donor precedes it, so \(f_r=-I_2(r)\).
At \(s\) the preceding clean clocks are 0 and \(r\), so
\[
(A(C^2 U))_s=r(A(CU))_s=r I_1(s),\qquad
f_s=r I_1(s)-I_2(s).
\]
In particular the paired equation is \(L_r f_r+L_s f_s=0\) for
\(L_r=d_rP(r)\), \(L_s=d_sP(s)\). The scalar models of \(UCP(C)\)
and \(UC^2P(C)\), of grades six and seven, separately give
\[
rL_r+sL_s=M_1,\quad r^2L_r+s^2L_s=M_2,\qquad
M_j=\int_0^1 X^j Q(X)P(X)\,dX .
\]
Combining these three equations yields the necessary polynomial
\[
\boxed{s(sM_1-M_2)f_r+r(M_2-rM_1)f_s=0.} \tag{F}
\]
The left side is \(rs(s-r)(L_r f_r+L_s f_s)\). No mass \(L_i\)
has been divided out, and the identity holds including \(r=s\) or
zero masses; only an implication is claimed in such specializations.
In this particular chart \(r,s,s-r\) are known nonzero, but \(P(r)\)
and \(P(s)\) can be zero and we never cancel them.

## 2. Backward pressure without reverse order

The actual vector \(g=A^*(C^2U)-J_2(C)\) annihilates \(E_5\);
it need not be in \(F_5\). Indeed for \(v\in E_5\),
\(\langle v,A^*(C^2U)\rangle_b=\langle Av,C^2U\rangle_b\).
The right side is paid with grades six plus four and model
\(\int_0^1(\int_0^X \operatorname{model}(v)(z)\,dz)X^2 Q(X)\,dX\),
which after exchanging integration order equals
\(\langle v,J_2(C)\rangle_b\), paid as five plus five.

Choose \(\widehat P(X)=X(X-r)(X-s)\), so \(U\widehat P(C)\in E_5\).
Pairing it with \(g\) leaves only the rows \(u\) and \(\theta\):
the origin and the next two clean rows are roots of \(\widehat P\),
carriers have \(U=0\), and at endpoint 1 both terms of \(g\) are zero.
At \(\theta\), the only subsequent clean donor is at 1, so
\(g_\theta=J_0(\theta)-J_2(\theta)\).
At \(u\), the subsequent clean clocks are \(\theta,1\). On these two
donors \(X^2=(1+\theta)X-\theta\), giving
\[
g_u=(1+\theta)J_1(u)-\theta J_0(u)-J_2(u).
\]
Use the same multiplied identity from `1 with
\[
v=1-u,\quad w=1-\theta,\qquad
N_j=\int_0^1(1-X)^j Q(X)\widehat P(X)\,dX .
\]
The two moments are paid by grade six and seven selectors as before:
\[
\boxed{w(wN_1-N_2)g_u+v(N_2-vN_1)g_\theta=0.} \tag{B}
\]
No division by \(v,w,w-v\) or by the two masses is used. In particular
coincidences \(u=1\) or \(u=\theta\) do not give a stronger assertion than
the displayed necessity. This adjoint projection is not the automatic
grade-four mirrored primitive.

One can see why these directions are new on the distinct-clock part
of the older rank-14 clean-edge model. Its one-dimensional homogeneous
edge direction is a rank-one matrix on rows 4–6 and columns 1–3,
with each vector in the nullspace of \(1,X\). On distinct labels
the pairing against the \((2,2)\) monomial is nonzero and fixes that
direction once paid. The two independently available paid classes
\((3,2)\), \((2,3)\) after this adjustment give (F) and (B),
respectively: each degree-three mask annihilates the relevant half
of the homogeneous block. This is an abstract compatibility count,
not a claim of algebraic independence on every width stratum.

## 3. All linear profiles and the exceptional earliest pivot are gone

Use the earlier deflated hull equation
\(\int_0^1 X^j (X-r)(X-s)(X-u)X(1-X)(X-\theta)Q(X)\,dX=0\)
for \(j=0,1,2\). Set
\[
m_j=\int_0^1 X^j(X-r)X(1-X)(X-\theta)Q(X)\,dX,\quad
L=\det(m_{i+j})_{i,j=0}^2.
\]
Its necessary vanishing did not assume a pivot. To reconstruct
the surviving quadratic, put
\[
D=m_0m_2-m_1^2,\quad S=m_0m_3-m_1m_2,\quad
T=m_1m_3-m_2^2.
\]
The first two hull equations imply \(D(s+u)=S\) and \(Dsu=T\).
The exact replay checks \(\gcd(L,D)=1\) separately on each
slice below before any division. Thus there one can substitute
\(u=S/D-s\) in the multiplied polynomial and reduce against
\(D s^2-Ss+T\), clearing only powers of the certified nonzero \(D\).
Let \(A_0+A_1s\) be the resulting polynomial of degree at most one in \(s\).
A common root forces \(D A_0^2+S A_0A_1+T A_1^2=0\).
This identity remains necessary even if \(A_1=0\); no leading term
in \(s\) is canceled. The script then takes the exact univariate gcd
with \(L\).

**Linear profile \(t=2\).** Its true earliest primitive gives
\(r=3/2-y\), \(\theta=r-1/2\). Rescale \(Q\) and the selector by the
nonzero \(y\), so the scalar model is \(2r-3X\).
The *specialized deflated Hankel determinant*, before any padded
resultant, has primitive numerator \((4r-3)P_8(r)\), where
\[
\begin{aligned}
P_8(r)={}&9408r^8-56448r^7+144368r^6-205128r^5+176792r^4\\
 &{}-94542r^3+30682r^2-5577r+447 .
\end{aligned}
\]
This retains the linear factor; it is not discarded by assuming
two distinct quadratic roots of the earliest primitive. The exact
replay finds each of the three gcds (reconstruction pivot, forward,
backward) is 1. Hence no real or complex width on this slice survives.

**Singular earliest coefficient of \(t\).** From the general profile
the earliest equation is
\[
(t-2)A(r)+6y(3-2r)-6ty^2=0,\qquad A(r)=6r^2-16r+12.
\]
If \(A(r)-6y^2=0\), the same equation implies \(2y+2r-3=0\)
because \(y\ne0\). Substituting in \(A(r)-6y^2=0\) gives
\(r=y=3/4\), and \(\theta=1/4\). Here the primitive determinant is
\[
(t-2)(1366267t^2-1976236t+449872).
\]
Again the three gcds are 1, with the \(t-2\) factor kept in the
computation. Thus every still-live chart has a genuinely quadratic
profile, and
\[
 t=\frac{2A(r)+6y(2r-3)}{A(r)-6y^2}
\]
with denominator nonzero. The same conclusion applies if an early
clean clock coincides with late \(\theta\) or 1: the input was (F),
(B) with no scalar-clock cancellation across the physical blocks.

## Replay

Run `python replay.py` using `python-flint==0.9.0` with assertions active.
It regenerates the rational Hankel determinants, divided powers,
denominator-cleared substitutions, remainder eliminants, and exact
gcds. `python replay.py --emit` additionally writes the small
modular Bézout checks. These checks retain the first polynomial's
leading coefficient mod the designated prime, so there is no lost
common factor by degree drop, and give a separately checkable
coprimality certificate for the exact polynomials constructed.
Stock Lean checks the modular convolution arithmetic in
`ERK11NonhalfNextFlagArithmetic.lean` and the denominator-free identities
in `ERK11NonhalfNextFlag.lean`. It does not formalize the full RK
graded support bridge.
