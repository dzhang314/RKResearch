# Chronology of the first retained DIRK14 origin endpoint

**Scoped result.** Use the normalized real ordinary order-14
width-20, terminal-one \(C(2)\) chart with \(t=18\) (the last
nonzero entry of \((I-C)b\)), forward core rank \(z=1\), \(f_5=4\),
reverse core rank \(k=2\), and prefix \(r_8=15\).
In the origin subchart the reverse core contains a row \(e_0\)
supported at forward clock zero with \(e_0(H^2)\ne0\), where
\(H\) is the moving column from the saturated fifth-space proof.
After the genuine causal projection off the first pivot of the
reflected cubic \(d\), the first nonzero endpoint entry of the
projected \(e_0\) has a nonzero coordinate in the projected
ordinary base \(B\). This need not be a nonzero raw weight \(b_i\).

This covers an escape of the
noncore fourth-column square at forward clock zero: that
column is \(HL(C)\) with \(\deg L\le1\), so a local nonzero
\(e_0((HL)^2)\) implies \(e_0(H^2)\ne0\).
If additionally no nonzero forward clock in the prefix has a
clean row (\(T_i=H_i=0\)), **this actual origin chart is impossible**.
The pure first-endpoint exclusion uses only the origin
axis premise; the full exclusion uses the added no-clean
hypothesis. This is a written chart proof with exact arithmetic,
not a Lean stage-bound certificate. The separate
[saturated rank-15 subcell proof](../DIRK14-SATURATED-FIFTH-R8-15.md)
forces this inlet by excluding the nonzero exceptional clock.
Other width-20 charts are not addressed here; the unrestricted
real DIRK14 interval remains 20–21.

## The shared one-endpoint bank

Use the prefix of eighteen rows for \(F_j,E_j\) (true pure and
modeled grade spaces) and \(M_j=\operatorname{Ann}E_{13-j}\).
The core \(V\) is the largest clock-invariant subspace of \(M_6\).
The [two-terminal result](../DIRK14-TWO-TERMINAL-ROWS.md) gives
\(r_6=12,r_7=13\), both omitted clocks equal to 1, and injectivity
on full \(F_7\) into the prefix. The [local-cubic flags](../DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#1-the-two-flags-on-the-first-eighteen-stages)
and [saturated mask proof](../DIRK14-SATURATED-FIFTH-MASK.md) give
\[
 \begin{gathered}
 F_j=\mathbb RT+H\mathcal P_{j-3}\quad(5\le j\le7),\qquad
 TH=0,\quad CT=\tau T,\quad G(c)=G(\tau)T+S(c)H,\\
 M_3\subset V,\quad M_4\subset V+\mathbb R q,\quad
 M_6=V+q\mathcal P_2,\quad M_7=V+q\mathcal P_3.
 \end{gathered}
\]
Here \(q\) is the reverse generator, the powers are clock
multiples, \(T\in F_3\) is the cubic indicator at the first
nonzero forward clock \(\tau\), and the seven roots of
\(G=x L_7'/56\), together with 1, are the ordinary Lobatto sites.
The \(M_7\) statement is also immediate from the clock shift of
\(M_6\) and \(18-r_6=6\). The local trace of
\(\operatorname{Ann}V\) on each clock block is spanned by \(1,T,H\).

Strict growth and \(r_8=15\) give dimensions \(1,2,3\) in
\(M_3,M_4,M_5\). The [two-detector argument](../DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md#4-transfer-to-the-fixed-five-forward-and-three-reverse-evaluations)
forbids \(M_4=V\): it would give two independent directions
in \(M_5/V\), but that quotient has dimension one. Hence
\(M_3=\mathbb R d\), with \(d\) clock-local because \(d,Cd\)
could otherwise span \(V\) inside \(M_4\).
For any \(r\in M_4\setminus V\) we have
\(M_4=\langle d,r\rangle\) and \(M_5=\langle d,r,Cr\rangle\):
the latter three are independent by the moving polynomial
flag and its clock multiplication.

The actual head \(W_0=wH\), \(w=(I-C)b\), belongs to \(M_4\).
Indeed, \(W_0,CW_0\in M_5\) by pairing the full pure columns
\((I-C)H,(I-C)CH\in F_5\) against \(E_8\) through order
fourteen; they both vanish on the omitted pair. The \(F_5\)
claims lift because \(H,CH,C^2H\) are in prefix \(F_5\)
and full \(F_7\) restricts injectively. The \(q\)-multiplier of
\(W_0\) in \(M_5\) is affine; its clock shift is again affine
in the direct \(q\mathcal P_2\) part of \(M_6\). Therefore
it is constant and \(W_0\in M_4\). Also \(wT\in M_3\) by
testing \((I-C)T\) against \(E_{10}\).

In fact \(W_0\notin\mathbb R d\). Otherwise the two rows
\(wH,wT\) are in the local \(d\)-line. The localized clock
identity for \(G\) puts every ordinary weight block off the
Lobatto sites in the \(d\)-line: use
\(G(c)w=G(\tau)wT+S(c)wH\) and divide by \(1-c\) off label 1.
Since \(d\) kills the unit, the ordinary pooled moments
are then exactly the positive eight-node Lobatto weights
by Vandermonde. Eliminate the first physical \(d\)-pivot by
the construction below. Only the seven nonzero reflected
Lobatto labels remain weighted, all with preserved positive
pooled sums. The actual head \(\pi r\) spans the projected
\(M_4\) and its clock shift spans projected \(M_5\) together
with it. In this contradictory bank only, make the causal
same-clock shear from the cited calculation to combine the
scalar entries at each label into its first weighted entry;
conjugate the matrix and transport \(\pi r\) by the same shear.
The weighted labels and chronological order of their first
entries are unchanged; no quadrature is needed after the shear.
This is precisely the [three-site reverse cubic
calculation and fixed-root replay](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md#3-the-genuine-three-weighted-debut-gate-including-when-y1-occurs):
the two exact mates, cubic and quartic primitive caps, and
cubic commutator apply to these projected grades irrespective
of width. Its bracket is nonzero on all 105 assignments of the
first three such labels, a contradiction. We use only the
calculation and its existing replay, not the width-19 theorem's
hypotheses or conclusion.

### Actual projection, endpoint support, and paid degrees

In physical reverse order let \(Y=I-C\) and \(N=A^{\mathsf T}\)
with the same reversal. Write \(x\) for the reflected clock
variable and use the full ordinary weight vector. The padded \(d\) is \(N(x^2b)-x^3b/3\) and
\(N(xb)=x^2b/2\). At the first nonzero entry of \(xb\), at
clock \(s\ne0\) and index \(i\), the diagonal of \(N\)
is \(s/2\) and \(d_i=s^3 b_i/6\ne0\). Earlier \(d\) entries
are zero. Thus the map \(\pi\) subtracting \((z_i/d_i)d\)
from \(z\) and omitting the pivot commutes with the clock
and is causal. Let \(\iota\) reinsert zero there. Set
\(N'=\pi N\iota,\ B=\pi b,\ W=\pi W_0,\ E=\pi e_0\).
This is not an RK stage deletion. The retained triangular
matrix and scalar moments are genuine:
\(\iota\pi z=z-(z_i/d_i)d\) and \(d\) kills every local
scalar sum. All products with \(x\) below are diagonal.

Since \(d\) kills \(H^2\in F_{10}\), \(d,e_0\) span \(V\).
At forward clock zero the local trace is \(\operatorname{span}(1,H)\)
and has dimension two; \(e_0(H^2)\ne0\) forces at least
three distinct amplitudes. Thus there are exactly \(2+\dim
(V|_{c=0})\) raw origin rows. Deletion removes one of that
block precisely when \(\dim(V|_{c=0})=2\), leaving exactly
three retained origin rows. The \(d\)-projection preserves
their \(1,H,H^2\) pairings with \(E\). Consequently the
retained \(H\)-amplitudes are distinct, and the row \(E\)
has nonzero entry at all three by Vandermonde. All its other
entries are zero. Call that nonzero reflected label \(\theta\)
(initially \(\theta=1\)).

**Off-endpoint entries are ordinary-weighted.** For every
retained row with \(c_i\ne0\), \(W_i=(1-c_i)H_i B_i\).
If \(d\) is at forward zero, or the row is at a different
clock from \(d\), this is immediate because the two inputs
there are unchanged. Otherwise the raw fibre at the
nonorigin \(d\)-clock has local annihilator
\(\operatorname{Ann}\mathbb R d=\operatorname{span}(1,T,H)\).
The genuine \(H^2\) lies in \(F_{10}\), hence in this local
trace since \(d\in M_3\). On the unmasked rows \(H\) therefore
satisfies a common monic quadratic; the mask rows are a
single extra class with \(H=0\). The indicated trace is all
functions of the at most three classes \((T,H)\). If there
are \(m\) classes, the raw fibre has \(m+1\) rows by
codimension one, a single duplicate pair. As \(d\) kills
each class indicator, it is the balanced difference of
that pair, so \(H_i=H_h\) on its support (with \(h\) its
pivot). The literal formulas
\[
 B_i=b_i-b_h d_i/d_h,\qquad
 W_i=(1-c_i)b_iH_i-(1-c_h)b_hH_h d_i/d_h
\]
then prove the claim because the clocks agree on that
support. In particular outside the endpoint there are
no nonzero head entries with zero anchored scalar input
(including at reflected zero).

Write \(Jp(x)=\int_0^x p(t)\,dt\), \(K=xN'-N'x-(N')^2\),
and \(\mathcal P_i=0\) for negative \(i\). The primitive caps
for \(\deg p\le m,\deg q_h\le m-4\) are
\[
 N'(Bp-Wq_h)-BJp\in
 \begin{cases}
 W\mathcal P_{m-3}, &m=3,4,\\
 W\mathcal P_{m-3}+\mathbb RE, &m=5,6.
 \end{cases}
\]
The full scalar discrepancy lies in padded \(M_{m+1}\)
by pairing with \(E_{12-m}\): reverse Fubini identifies
the two exact scalar integrals, and total stage grade is
at most thirteen. It is zero on the two initial reflected
zero rows even for unanchored inputs: there \(b p(x)=p(0)b\)
on the causal prefix and \(Nb=(I-C)b\). The ideal primitive
is zero there. For the head input use clock and true operator
advance from \(W_0\in M_4\) to \(M_{m+1}\); insertion
only adds an advance of \(d\) in \(M_4\).
Projection of the four relevant \(M_j\) gives the displayed
spaces, since \(W_0\notin\mathbb R d\) and \(V=\langle d,e_0\rangle\).
For \(m=3\), \(K(Bp)\in W\mathcal P_1\); for \(m=4,5\),
\(K(Bp)\in W\mathcal P_{m-2}+\mathbb RE\).
To check the top degrees, expand with \(xJ-Jx=J^2\), and
use \(N'E\) in projected \(M_7\), paid by \(V\subset M_6\).
Thus all upper reads are those of the original operator.

### Zero-prefix payment and same-clock reads

For a matched input \(z=Bp-\Omega q\) in grade \(m=3,4,5\), let
\(\Omega\) be any nonzero multiple of \(W\); \(q=0\) in grade
three. For \(m=4,5\), \(Kz\in\Omega\mathcal P_{m-2}+\mathbb RE\):
the scalar cap is above, and the head term takes at most two
paid advances. Triangularity makes \(Kz\) zero on the matching
prefix. Two distinct live heads kill its affine multiplier in
grade three; in grades four and five \(m-1\) distinct live heads
off the endpoint and one nonzero \(E\)-entry kill both parts.
Alternatively, two same-clock matched endpoint rows independent
in \((\Omega,E)\) kill the endpoint coefficient and give one
moving root; then only \(m-2\) distinct off-endpoint live heads
are needed.
At the first nonzero row \(i\) of any such refunded input,
\(0=-(N'_{ii})^2 z_i\). Thus \(N'_{ii}=0\), and **every** input
zero strictly before \(i\) has zero output through \(i\), including
clock multiples whenever their primitive grade is paid.

Write a zero primitive read as \(BJp-\Omega L+\epsilon E=0\).
If it is zero at two endpoint rows, subtract \(E_i/E_e\) times
the earlier read at \(e\), with \(E_e\ne0\). All tested reads use
the same effective pair \((B_i,\Omega_i)-(E_i/E_e)(B_e,\Omega_e)\).
It is nonzero at a genuine mismatch of an input matched at \(e\);
at a weighted row after a pure endpoint it retains \(B_i\ne0\).
A nonzero pair annihilating two reads forces their determinant
to vanish. At an off-endpoint repeat, an earlier nonzero matched
pair and a later failing pair are independent, so each common
zero read gives \(Jp=L=0\); a paired determinant then has a
double root. The rank-two argument also applies to an \(E\)-free
read at an endpoint, not to the individual upper reads there.

### Chronological entrance

A weighted debut is the first actual nonzero \(B\)-entry
at a distinct nonzero clock, irrespective of any earlier
weight-zero occurrence. There are at least seven weighted
labels: the ordinary quadrature otherwise misses the
positive degree-at-most-thirteen integral of reflected
\(x\) times the squared nodal hull. The first nonzero
\(E\)-row, \(i_e\), is at or before the fourth debut,
by applying the [weighted pre-quadrature four-knot theorem](../../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md#weighted-single-head-extension-then-true-reverse-projection)
on any prefix before \(i_e\). There can be no first
\(E\)-row with \(B_{i_e}=W_{i_e}=0\): for degree-five
inputs the coefficient of \(E\) in the primitive error is
a linear function of the input prefix through \(i_e\).
Indeed a zero input on that prefix has zero output there,
where the other two terms are also zero. Extend that
function linearly to a row on the prefix. Subtracting the
resulting causal rank-one \(E\)-correction refunds the
primitive caps (the lower coefficients were zero). The
commutator caps follow by \(xJ-Jx=J^2\). The same
four-knot theorem then contradicts the preserved weights.
The \(E\)-coefficient is independent because the moving
multipliers in \(M_6/V=q\mathcal P_2\) are independent.

Here are the first two weighted reads without a shear of
repeated labels. For a nonzero scalar multiple \(R\) of
\(W\) the exact identities are
\[
 N'(Bx)=Bx^2/2-R,\qquad N'(Bx^2)=Bx^3/3-sR.
\]
They follow from the unprojected \(D_2,D_3\) and the
compensation by \(Nd\); the multiplier is nonzero since
the first weighted diagonal cannot be both \(a/2,a/3\).
At the first weighted label \(a\), \(a\ne s\) and
\(R_a/B_a=a^3/[6(a-s)]\). On the entire strict prefix
before the second weighted debut \(b_*\), subtract \(a\)
times the first mate from the second. Since \(Bx^2=aBx\)
there, \(R\) is this fixed multiple of \(B\) on the
\(a\)-rows and zero elsewhere. If \(R_{b_*}=0\), the
paid \(N'R\in R\mathcal P_1\) kills the aggregate tap
from the \(a\)-rows there, and the mates demand the
incompatible diagonals \(b_*/2,b_*/3\).
Thus both head entries are nonzero.

In particular a first endpoint row with \(B_{i_e}=0\)
and at most one older weighted label has \(W_{i_e}=0\)
by the same mates (if none, the first mate suffices).
With exactly two, use the zero input \(Bx(x-a)(x-b_*)\)
through \(i_e\). Its constant head correction is nonzero:
otherwise its primitive would vanish at both older
weighted labels, whereas the two values
\(a^3(2b_*-a)/12,\ b_*^3(2a-b_*)/12\) cannot both
vanish. This again forces \(W_{i_e}=0\).
So a putative pure first endpoint lies strictly between
the third and fourth weighted debuts.

## Common three-debut data

In both cuts below, the first three weighted labels \(a,b,c\)
debut strictly before the first endpoint row, so all are
off-endpoint. Use \(b\) for the earlier \(b_*\).

Put \(p_3=x(x-a)(x-b)\) and \(F=Jp_3\). Its actual input is zero
through \(b\) and its constant error multiplier \(\lambda\) is nonzero
by the two primitive values above. Rescale to \(\Omega=-\lambda W\).
The grade-three zero-prefix payment at \(a,b\) gives zero
diagonal at \(c\) and zero outputs there for the inputs
\(Bp_3,Bxp_3,Bx^2p_3\).
If \(\Omega_c=0\), their integrals there would all vanish because
\(E_c=0\), contradicting the nonzero integral of the real test
\(x(x-a)^2(x-b)^2\) from zero to \(c\) (also nonzero when \(c<0\)).
Now \(\Omega/B=F\ne0\) at all three weighted debuts, and
\(J[xp_3]/F\) equals an affine polynomial \(A_1\) there.

Divide \(x,N'\) by the nonzero \(a\) and \(\Omega\) by \(a^4\), so
\(\Omega/B=F\) remains literal with the rescaled cubic. Henceforth
\(a=1\), and \(b\) denotes the ratio of the original first two clocks.
The formulas for \(A_1\) at 1 and \(b\), and its read at \(c\), give
\[
 D=b^2-4b+1,\qquad c=-b(b+1)/D,\qquad
 m=[x]A_1=\frac{6(b-1)^2}{5(1-2b)(2-b)}\ne0.
\]
The determinant here is the three-site read: after the nonzero
prefactor it is \(cD+b(b+1)\). In particular \(D\ne0\); \(D=0\)
would require \(b=0\) or \(-1\). The rescaled endpoint \(\theta\) is
not assumed to be 1 (it was 1 before rescaling).

Let \(p_4=(x-c)p_3,\ U=Jp_4,\ V=J[xp_4]\), and
\(L=A_1-c=m(x-t_0)\). Let \(Q_2\) be the quadratic fit of
\(V/F\) on \(1,b,c\). These three values fix it. Then
\[
 I=b^2-3b+1,\quad P_*=5b^2-14b+5,\quad
 t_0=-\frac{b(b+1)(3b^2-7b+3)}{2(b-1)^2D},\quad
 \eta=\frac{D}{10(b-2)(2b-1)}=\frac15-\frac m4.
\]
The shared guards \(b,b\pm1,b-2,2b-1,D,P_*\) are nonzero
by distinct nonzero knots and the nonzero values of \(F\)
at the three debuts. The scalar replay supplies the formulas
and the identities used below. In particular
\(U=LF+\eta xp_4\): the difference \(U-LF\) has leading
coefficient \(\eta\) and roots \(0\) (double), \(1,b,c\).

## Direct cut at a pure first endpoint

Suppose \(B_{i_e}=0\). The shared bank gives \(W_{i_e}\ne0\)
strictly between the third and fourth weighted debuts.
The input \(Bp_4\) is zero on the strict pre-fourth prefix;
its genuine quartic read is \(BU=\Omega L\) there.
At the pure endpoint this gives \(L(\theta)=0\), so
\(\theta=t_0\).

### The fourth clock and head are forced

All strict pre-fourth rows at labels \(1,b,c\) have
\(\Omega=BF\); all other nonzero head-only entries have clock
\(\theta\). A weighted zero clock also has head zero: \(Jp_4(0)=0\)
but \(L(0)\ne0\). The three live heads and \(E_{i_e}\) pay
the zero diagonal at the first nonzero \(Bp_4\)-pivot \(d_4\).

If \(d_4=\theta\), the true quartic read at \(d_4\) forces
\(Jp_4(\theta)=0\), but the exact identity
\[
 \frac{Jp_4(\theta)}{\theta^2(\theta-1)(\theta-b)(\theta-c)}
       =\frac{D}{10(b-2)(2b-1)}
\]
contradicts this. All factors are nonzero. Thus \(d_4\ne\theta\).
Write \(u_r=\Omega_r/B_r\) at the four weighted debuts. The
quartic and quintic scalar reads give
\(Jp_4(r)=u_r L(r)\) and \(Jp_5(r)=u_r Q_2(r)\) there for a
quadratic \(Q_2\). Pair these two actual primitive reads to
eliminate the head amplitude at \(d_4\). The exact rational identity
\[
 L Jp_5-Q_2 Jp_4
 = \frac{(b-1)^2D}{5(b-2)(2b-1)(5b^2-14b+5)}\,
          x^2(x-1)(x-b)(x-c)^2(x-(2\theta-c))
\]
has nonzero prefactor, by \(F(c)\ne0\) and the factorization of
\(F(c)\) in the rational formulas for \(c\). All other factors apart
from the last are nonzero at the fourth weighted label. Hence
\(d_4=2\theta-c\), and \(u_{d_4}=Jp_4(d_4)/L(d_4)\).

Finally \(u_{d_4}\ne0\). In the opposite case the two paid, zero-actual
primitive reads give \(Jp_4(d_4)=J[x^2p_4](d_4)=0\), because \(d_4\) is
off the endpoint. After nonzero guards, the former numerator
reduces to the sextic \(h_6\) in the rational replay; the latter
numerator is coprime to \(h_6\). This step uses no information
about the sign of the weights.

### A fifth read with the same effective head

Let \(g\) be the fifth weighted nonzero label in chronological order.
Set \(v_5=(x-d_4)p_4\), \(U_5=Jv_5\), \(U_6=J[xv_5]\).
The four off-endpoint live heads and the pure endpoint pay
the zero diagonal at the first nonzero \(Bv_5\)-pivot \(g\).
The primitives of \(v_5,xv_5\) give the quadratic and cubic fits
\(Q_5,Q_6\) defined by
\[
 U_5(r)=u_r Q_5(r),\qquad U_6(r)=u_r Q_6(r)
 \quad (r=1,b,c,d_4).
\]
In particular \(Q_5=Q_2-d_4L\). On the strict pre-fifth prefix at any
off-endpoint row the same reads hold with \(B_rJv_5(r)\),
\(B_rJ[xv_5](r)\) in place of their ordinary-normalized values and
\(\Omega_r\) as head. The rational replay shows that
\(Q_5(r),Q_6(r)\) are not both zero at any of the four old weighted
labels; thus every repeat at those labels still has
\(\Omega_r=B_r u_r\). The off-endpoint identity in the
shared bank ensures that all other strict pre-fifth
off-endpoint rows have zero head whenever their anchored
scalar input is zero.

The remaining mixed inputs vanish strictly before \(g\), hence
their outputs vanish there. The common receiving amplitude is
\(\Omega_g/B_g\) off the endpoint, and
\((\Omega_g-(E_g/E_{i_e})\Omega_{i_e})/B_g\) at \(g=\theta\)
by the same-clock read. Neither case divides by the amplitude.

### A paired quintic finish

Use \(q=x-\theta\) and \(P=qF+\kappa p_4\), with
\(\kappa\) chosen so \(P(d_4)=q(d_4)u_{d_4}\). The actual input
\(BP-\Omega q\) is zero strictly before the fifth debut: the four
weighted labels match, pure heads can only be at the endpoint,
and \(P\) is anchored. Its genuine degree-five read fixes a
quadratic \(Q_P\) by \(JP(r)=u_r Q_P(r)\) at the four old weighted
debut rows. At the fifth row both \(JP(g)=u_g Q_P(g)\) and
\(U_5(g)=u_g Q_5(g)\) hold, by the effective amplitude above.
Their direct bilinear eliminant has the exact factorization
\[
 Q_5JP-Q_PU_5
   =-\frac{D}{6(5b^2-14b+5)}
       x^2(x-1)(x-b)(x-c)^2(x-d_4)^2 .
\]
It is nonzero at \(g\). No primitive fit of the old quartic
is asserted at the fifth clock; only these two actual quintic
zero-prefix reads are used.

## Shared second-root read for a matched quartic

Let \(z=BP-\Omega\), \(P(0)=0,\deg P\le4\), vanish on the actual
prefix through four distinct nonzero weighted debuts, three off-endpoint with
live head. Assume \(Kz=0\) and its first failure is the distinct
fifth debut \(g\). Write \(N'z=BJP-\Omega L_P\), \(L_P=\ell x+b_0\),
and let \(v_5\) be \(x\) times the four-label hull. The zero
diagonal at \(g\) pays the zero outputs of \(z,Bv_5,xz\)
through \(g\). At the three old off-endpoint labels, and at
\(g\) if off the endpoint, the true fits obey
\(JP=uL_P,\ Jv_5=uQ,\ J[xP]=uM\), with \(u=\Omega/B\).

Put \(k_0=[P]_4,\ \gamma=1+\ell,\ \delta=(6/5-\gamma)k_0\)
and \(\xi=B_gv_5(g)/z_g\). In the applications \(g\) is
off the endpoint and \(P=F+\kappa p_4,\ v_5=(x-d)p_4\), with
\(JP=L_PF+K_0xp_4,\ A_*=K_0 x-\kappa L_P\),
\(K_0\ne0\), \(A_*(d)=0\), \(A_*'\ne0\). Then \(L_P(g)\ne0\)
by the true \(JP\) read and
\((P(g)-u_g)L_P(g)=-p_4(g)A_*(g)\) gives \(\xi=-L_P(g)/A_*'\).

The inputs \(z_1=(x-g)z,\ z_2=Bv_5-\xi z\) match through \(g\).
Their scalar primitive and quadratic head fits are
\[
 F_1=J[(x-g)P],\quad L_1=M-gL_P,\qquad
 F_2=J[v_5-\xi P],\quad L_2=Q-\xi L_P .
\]

The vector
\[
 \gamma xz+\delta Bv_5-(xz+N'z)+b_0 z
\]
is a scalar input \(Bp\) of anchored degree at most four:
its head cancels, as does the scalar leading coefficient
\((\gamma-6/5)k_0+\delta\). It vanishes through the four old
weighted debuts, hence is identically zero. At \(g\), using
\(z_g\ne0\), \((N'z)_g=0\) and both matches, this gives
\(\gamma g+\delta\xi=g-b_0\). Consequently the exact vector
identity and its primitive, using \(Kz=0\), are
\[
 \gamma z_1+\delta z_2=(x-g)z+N'z,\qquad
 \gamma N'z_1+\delta N'z_2=(x-g)N'z.
\]
The scalar equation \(p=0\) now gives \(\gamma(x-g)P+\delta(v_5-\xi P)=(x-g)P+JP\),
the derivative of \((x-g)JP\). Applying \(N'\) to the vector
identity and using \(Kz=0\) gives the corresponding head equation.
Together they yield
\[
 \gamma F_1+\delta F_2=(x-g)JP,\qquad
 \gamma L_1+\delta L_2=(x-g)L_P .
\]
The three old off-endpoint live heads determine the quadratic
head equation independently of \(E\). With \(D_Q=Q\,JP-L_PJv_5\)
and \(D_M=L_PJ[xP]-M\,JP\), these identities give
\(\gamma D_M=\delta D_Q\). If \((\gamma,\delta)\ne(0,0)\)
(as holds for \(k_0\ne0\)), the paired determinant \(L_2F_1-L_1F_2\)
is \(x-g\) times \(D_Q/\gamma\) if \(\gamma\ne0\), or
\(D_M/\delta\) otherwise.

If the first four debuts include a nonzero \(E\)-entry and \(g\)
is off the endpoint with live head, the four off-endpoint live
heads and the endpoint refund both quintics. Their first later
failure pays the zero reads of both and their clock multiples;
the paired determinant vanishes by the same-clock rule. This
failure occurs by the sixth weighted debut, since matching both
at a sixth distinct label \(h\) would give \(v_5(h)=0\).

If the failure is a genuinely new off-endpoint live label \(h\),
the paired combination gives \(JP=u L_P\) there algebraically.
Then the two actual zero reads give \(J[xP]=uM,\ Jv_5=uQ\).
No zero output of \(z\) or \(xz\) at \(h\) is asserted. The two
paid clock-multiple reads, adding back \(gM,\xi M\), give cubic
fits of \(Jf/u\) at the three old off-endpoint labels and \(g,h\),
for \(f=x^2P,xv_5\).

For a quadratic \(H\) with roots \(g,h\), let \(D_3\) be the
three-old-label hull and \(Q_f^0\) the genuine quadratic fit
of \(Jf/u\) on those labels. The cubic differs from \(Q_f^0\)
by a constant multiple of \(D_3\). Consequently
\[
 j=JP/x^2,\qquad V_f=(L_PJf-JP Q_f^0)/(x^2D_3)
\]
have the same ratio \(V_f/j\) at both roots if \(j(g)j(h)\ne0\).
The anchored inputs and three old fits make the division exact.
Reduce \(V_f,j\) modulo \(H\): their linear remainders have
zero determinant.
In the above pencil \(L_P(h)\ne0\) by the same lower identity
as at \(g\), so nonzero \(u\) gives \(j(g)j(h)\ne0\).

## Direct cut at a weighted fourth endpoint

In this part, assume the stated no-clean-row condition and
suppose the first endpoint is the fourth weighted debut
\(\theta\). Every weighted nonzero nonendpoint row is head-live:
\(\pi(wT)=xBT=0\), since \(T\) is constant on the off-origin
duplicate support of \(d\) and is zero on the origin fibre.
Thus \(xB\ne0\) off the endpoint forces \(T=0\), and \(H=0\)
would be a clean row at nonzero forward clock.

### All old blocks match through the fifth debut

The two scalar tests \(p_4,xp_4\) have zero input strictly
before the fourth and give \(BU=\Omega L,\ BV=\Omega Q_2\).
At the old labels \(1,b\), the quadratic \(Q_2\) is nonzero
by its definite real quadratic numerators; at \(c\) it is
nonzero unless \(I=0\). If \(I=0\), then \(c=1+b>0\),
\(c^2=5b\), \(L(c)=Q_2(c)=0\). With \(y=x(c-x)\) one has
\(p_4=y(y-b)\), \(U(c)=V(c)=0\), and
\[
 J[x^2p_4](c)=-\int_0^c y(y-b)^2\,dx<0 .
\]
The paid scalar sextic \(x^2p_4\), still zero as an input
before the fourth, therefore prevents an incompatible \(c\)
repeat even in this resonance. Thus the three old ratios
are compatible on the entire strict pre-fourth prefix.

Choose \(\kappa\) so that \(P=F+\kappa p_4\) matches the head
ratio \(u_\theta=\Omega_\theta/B_\theta\) at the fourth.
For \(z=BP-\Omega\), its true degree-four head fit is
\[
 L_P=x-c+(\kappa-1)L,\quad JP=L_P F+(\kappa-1)\eta xp_4,\quad
 (\kappa-1)\eta\theta=\kappa L_P(\theta).
 \tag{1}
\]
The last equation is the fourth primitive read, and excludes
\(\kappa=0,1\). This matched input refunds its commutator.
The rank-two repeat read gives \(JP=L_P=0\) at any
first mismatch on an old clock, since the quartic read
is \(E\)-free. At \(\theta\) this
would give \(\kappa=1\) by (1). At an off-endpoint repeat
the degree-five read of \(xz\) also gives \(M_P=0\), with
\[
 M_P=(x^2-c^2)/2-cL/2+(\kappa-\tfrac12)Q_2
\]
fitted by \(J[xP]/F\) on \(1,b,c\).
At \(1,b\), substitution of \(L_P=0\) into \(M_P\) leaves
nonzero rational prefactors times respectively \(R(b)\),
\(b^4R(1/b)\), where
\[
 R(b)=(5b^2-19b/10)^2+(639b^2/100-5b+1)>0 .
\]
The substitution denominators are nonzero since \(L_P(r)=0\)
and \(r\ne c\) require \(L(r)\ne0\). At \(c\), \(L_P(c)=0\)
requires \(I=0\); the scalar sextic \(x(x-\theta)p_4\) is
zero as input strictly before the fifth, and at two
incompatible \(c\)-rows its true read would force the same
nonzero integral \(J[x^2p_4](c)\) to vanish.

Thus all four old blocks stay compatible up to the next
weighted debut \(g\), even when \(I=0\). If the next debut
also matched, (1) would hold at \(g\ne\theta\). But its
affine difference
\(A_*=(\kappa-1)\eta x-\kappa L_P\) is not identically zero:
the slope and constant have guarded numerators proportional
to
\((4\kappa+1)(3(b-1)^2\kappa+D)\) and
\((9b^2-21b+9)\kappa+D\). Joint vanishing would force
either \(b^2-b+1=0\) or \((b-2)(2b-1)=0\).
Hence \(g\) is the first mismatch and has zero actual diagonal.

### The fifth pin and the two matched quintics

Set \(v_5=(x-\theta)p_4,\ Q_5=Q_2-\theta L\),
\(K_0=(\kappa-1)\eta\), \(A=(V-Q_2F)/(xp_4)\), and
\(T_1=-c\eta/2+(\kappa-\tfrac12)A\).
At \(g\) the true reads of \(JP,J[xP],Jv_5\) share one
head amplitude. The two paired eliminants, after dividing
by \(xp_4(x-c)\), give
\[
 A(g)+(\kappa-1)C_0(g-d_0)=\theta\eta,\qquad
 (\kappa-\tfrac12)\bigl(A(g)+(\kappa-1)C_0(g-d_0)\bigr)
       =\eta[c+(\kappa-1)(g+c)]/2,
\]
where \(d_0=2t_0-c\) and
\(C_0=(b-1)^2D/[5(b-2)(2b-1)P_*]\).
The factorizations use
\(LA-\eta Q_2=C_0(x-c)(x-d_0)\) and
\(J[xP]-M_P F=xp_4 T_1\). Therefore
\[
 g=\frac{(2\kappa-1)\theta-\kappa c}{\kappa-1}.
\]
In particular \(\kappa\ne\tfrac12\) since \(g\ne c\).
Apply the borrowed-quintic transfer with \(s_*=A_*'\),
\(Q=Q_5,\ M=M_P\). It gives \(\xi=-L_P(g)/s_*\ne0\) and
a first later failure by the sixth debut, at which the
paired determinant vanishes, including at the endpoint.

In fact the exact determinant is
\[
 L_2F_1-L_1F_2=-\frac{A'}2\,xp_4(x-c)(x-g)^2,\qquad
 A'=[x]A=D/(3P_*)\ne0 .
\]
After division by \(xp_4\) it is \(L_2t_1-L_1t_2\), with
\(t_1=T_1-gK_0,\ t_2=A-\theta\eta-\xi K_0\).
The earlier fifth eliminants \(K_0L_2-L_Pt_2\) and
\(L_Pt_1-K_0L_1\) vanish at \(c,g\); multiplying by
\(t_1,t_2\) and adding proves those two roots without
dividing by \(L_P(c)\). The cubic leading coefficient is
\(-A'/2\), and the replay checks constant \(A'cg^2/2\), giving
the repeated \(g\) root. A failure at the endpoint or any
new weighted clock is impossible.

The rank-two repeat read excludes the simple roots \(1,b\).
At \(g\), the exact identity \(L_1(g)=-g(2\kappa-1)A'L_P(g)/(2\kappa)\)
excludes failure. At \(c\) with \(I\ne0\), the two
conditions \(L_1(c)=L_2(c)=0\) give
\(Q_2(c)/L(c)=2\theta-c=\theta+(\kappa-1)\xi\).
Consequently \(g-\theta=\kappa\xi\), while
\(s_*\xi=-L_P(g)=-K_0\theta/\kappa-\kappa L_P'\xi\)
forces \(\xi=-\theta/\kappa\), so \(g=0\), impossible.
With \(I=0\), \(J[xP](c)=0\) because \(M_P(c)=0\).
The paid sextic \(xz_2\) also has zero output through the
failing row, so its two incompatible \(c\)-reads force
\(J[x(v_5-\xi P)](c)=J[x^2p_4](c)=0\), again contradicting
the signed integral. This exhausts all possible first
failures and excludes the weighted fourth endpoint.

## Direct cut at a headless weighted third endpoint

Assume the same no-clean-row condition as in the weighted
fourth proof. Suppose the first endpoint is the third
weighted debut \(c=1\) and \(\Omega_c=0\); here keep the
literal reflected clock. The live heads at \(a,b\) pay the
grade-three pivot for \(p_3=x(x-a)(x-b)\) even at the endpoint.
As its third head is zero, the cubic and quartic reads give
\(Jp_3(1)=J[xp_3](1)=0\). Thus \(a+b=6/5,\ ab=3/10\). Define
\[
 R=x^2-6x/5+3/10,\quad F=x^2(x-1)(5x-3)/20,\quad
 p_4=x(x-1)R,\quad U=Jp_4=LF-xp_4/5,\quad L=(8x-7)/5.
\]
Here \(F=Jp_3\) and the head is normalized by the cubic
read on \(a,b\). The reflected proper Lobatto polynomial
has residue \((3967-7758x)/25000\bmod R\), so it is coprime
to \(R\). The forward identity \(G=G(\tau)T+SH\) at these
two non-grid labels fixes their active \(H\)-amplitude;
the mask has zero projected base off reflected zero.
Thus the blocks at \(a,b\) stay compatible globally.

For the endpoint block, \(B,\Omega,E\) have local rank
three. Here is the needed rank argument. On \(X=\operatorname{Ann}V\)
the weighted form with \(w=(I-C)b\) has the mask \(T\) in
its radical and the scalar \(\mathcal P_6\) positive
definite. The four mutually isotropic directions \(H\mathcal P_3\)
are orthogonal to it and independent modulo the radical:
the pooled \(wH\) has at least eleven nonzero numerical
entries, by its zero moments through nine. If all these
pools were zero, the reverse generator \(q\) would also
have all scalar pools zero since \(wH\) is a nonzero
multiple of \(q\) modulo \(V\). Then its \(qH\) pools
would be confined to the at most four roots of \(S\)
by the clock identity, and the moments through six
would kill them (use \(q\mathcal P_3\subset M_7\) against
\(H\mathcal P_3\)). The polynomial \(S\) is nonzero
since there are at least eight active head labels and
\(G\) has seven roots. This would put \(q\) in \(V\) by
the local \(1,T,H\) trace. Hence the Gram rank is at
least \(7+2\cdot4=15\); in dimension sixteen its only
radical is the mask. At origin the local \(1,H\) Gram
is nondegenerate and reads \(B,W\), while \(E\) kills
both local columns. The projection preserves these
reads; rescaling \(W\) to \(\Omega\) does not change
independence.

Before the fourth, \(BU=\Omega L\) on all physical
rows, so every endpoint row there is headless
(\(U(1)=0,L(1)=1/5\)). The first endpoint coefficient
\(\alpha\) of the scalar degree-five primitive is
nonzero: \(Bx^2p_3\) has zero output through that row,
giving \(\alpha E_c/B_c=-\int_0^1 xR(x)^2\,dx\).
If a second endpoint row occurred before the fourth,
the zero input \(Bxp_4\) would force \(\alpha=0\) by the
two independent \(B,E\) readings (their heads vanish).
Thus only the first endpoint appears on that prefix.

### A matched fourth and the fifth quadratic

Let \(d\) be the off-endpoint fourth debut. Match its
head ratio with \(P=F+\kappa p_4\), so \(BP-\Omega\) is
zero through that row. The true lower read is
\[
 L_P=((8\kappa-3)x+2-7\kappa)/5,\qquad
 -(\kappa-1)d/5=\kappa L_P(d),\qquad
 d=\frac{\kappa(7\kappa-2)}{(4\kappa+1)(2\kappa-1)} .
\]
In particular \(\kappa,\,\kappa\pm1,\,(4\kappa+1)(2\kappa-1)\)
are nonzero, by the unsolved matching equation and \(d\ne0,1\).
The commutator refund uses \(a,b,d\) and the endpoint.
A first mismatch at a repeat of 1 or \(d\) would give
\(JP=L_P=0\) there by the two lower reads, contradicting
\(L_P(1)=(\kappa-1)/5\) or the equation at \(d\).
The fixed head ratios rule out a first mismatch at \(a,b\).
A new fifth debut \(g\) cannot match, since then the
nonzero affine lower matching equation for \(d\) would
have two roots. Thus its diagonal is zero.
A second endpoint before this fifth would be compatible;
the two reads of the zero scalar hull \(v_5=(x-d)p_4\)
would again kill \(\alpha\).

Fit \(Q,M\) on \(a,b,d\) as above. The fifth determinant
\(Q\,JP-L_P Jv_5\), divided by \(x^2R(x)(x-d)\), is a
nonzero guarded constant times
\[
 \begin{split}
 H_\kappa(x)={}&
 (268\kappa^4-132\kappa^3-168\kappa^2-2\kappa+9)x^2\\
 &+(-516\kappa^4+260\kappa^3+303\kappa^2+3\kappa-10)x\\
 &+246\kappa^4-129\kappa^3-132\kappa^2 .
 \end{split}
\]
It vanishes at \(g\) by the borrowed-quintic transfer.

### The two roots cannot both be new clocks

The transfer uses \(\gamma=(8\kappa+2)/5\ne0\) and forces
\(H_\kappa(h)=0\) at a new mismatch. It also excludes an
endpoint mismatch: \(H_\kappa(1)=-(\kappa-1)(\kappa+1)^2
(2\kappa-1)\ne0\). The rank-two repeat read leaves only
\(d,g\), since \(a,b\) are compatible. For a repeat at \(d\)
the two quintic zeros give
\(g=J[xP](d)/JP(d)\) and \(J[v_5-\xi P](d)=0\).
Substitution into the latter and \(H_\kappa(g)\) gives
exact numerator gcd \(\kappa\), forbidden. For a repeat
at \(g\) the \(z_1,xz_1\) zeros give \(J^2P(g)=J^3P(g)=0\).
Solving the affine \(J^2P(g)/g^3=0\) in \(\kappa\)
(its coefficient and constant are coprime) and substituting
into \(J^3P(g),H_\kappa(g)\) gives exact gcd \(g\), also
forbidden.

Thus \(g,h\) are distinct new roots of \(H_\kappa\).
Apply the cubic-fit remainders with \(D_3=R(x)(x-d)\);
the replay uses the equivalent undivided ratios
\((L_PJf-JP Q_f^0)/(JP D_3)\). The two exact numerators have
gcd, up to constants,
\[
 \kappa^6(\kappa-1)^4(\kappa+1)^{10} A^2 B,\qquad
 A=H_\kappa(0)/(3\kappa^2),\quad
 B=(100/3)\operatorname{Res}_x(H_\kappa,R).
\]
All remaining factors are forbidden-root tests:
\(A=0\) would put 0 among the two roots, and \(B=0\)
would put \(a\) or \(b\) among them. Neither can be a new
weighted label. This excludes the headless third endpoint.

## Direct cut at a live-head nonresonant third endpoint

Assume the same no-clean-row condition as in the other
weighted cuts. Suppose the first endpoint is the third
weighted debut at literal reflected clock 1, with nonzero
head. Write \(a,b\) for the first two literal reflected
labels, \(S=a+b,\ T=ab\). The grade-three zero-prefix
payment also applies at this endpoint pivot. The three-debut
calculation gives
\(S^2-6T+ST=0\) and, in literal clock,
\[
 \begin{gathered}
 T=S^2/(6-S),\quad R=x^2-Sx+T,\quad F=J[xR],\quad
 p_4=x(x-1)R,\\
 L=[6(S-2)x+15-9S]/[5(2S-3)],\quad
 \eta=S/[10(2S-3)],\quad Jp_4=LF+\eta xp_4 .
 \end{gathered}
\]
The displayed fit follows from \(J[x^2R]/F\) at \(a,b\)
and the third read. The first three head ratios equal
\(F\) and are nonzero. Here \(S,6-S,2S-3\) are nonzero; \(S=3/2\) would make one
of the first two reflected clocks 1. Assume \(S\ne1\), equivalently \(L(1)\ne0\).

### Genuine fifth diagonal and a shared second-root test

The zero-input quartic read of \(p_4\) matches repeats at
1 strictly before the fourth because \(L(1)\ne0\). At
\(a,b\) use the true degree-five read of \(xp_4\): its
values of the quadratic head fit at these two clocks are
the same nonzero ones as in the weighted fourth proof,
even though the fit can differ at the endpoint.
With \(d\) the fourth weighted label, the anchored
quartic \(P=F+\kappa p_4\) now matches all four old
blocks; \(z=BP-\Omega\) has fit \(L_P=x-1+(\kappa-1)L\)
and \(JP=L_PF+(\kappa-1)\eta xp_4\). Its lower match
\((\kappa-1)\eta d=\kappa L_P(d)\) is
\[
 \begin{gathered}
 dD_1+D_0=0,\quad D_1=-(4\kappa+1)Z_2,\quad
 Z_2=3(S-2)\kappa+S,\quad D_0=2\kappa[S+3(3S-5)\kappa].
 \end{gathered}
\]
Here \(D_1\ne0\): joint vanishing with \(D_0\) would
give \(S=3\) or \(S=3/2\). The former is impossible by the
real distinct pair discriminant \(S^2(2-S)/(6-S)>0\),
and the latter was already excluded. Also \(\kappa\ne0,1\)
by the fourth lower match and \(d\ne0,1\).

The matched quartic is refunded. The rank-two repeat read
would force \(L_P=0\) at \(1,d\), against \(L(1)\ne0\) or
the match equation at \(d\); at \(a,b\) it would also make
the genuine \(J[xP]\) head fit zero, which the positive-quartic
test excludes using only those two off-endpoint values. A compatible fifth new clock would be
a second root of the same nonzero affine lower match.
Therefore the first failure is the new fifth \(g\), with
zero actual diagonal. Everything through that row uses
the original operator.

Use the transfer at \(a,b,d,g\), with
\(\xi=-10(2S-3)L_P(g)/D_1\) and \(\gamma D_M=\delta D_Q\).
At the earlier endpoint \(JP(1)=F(1)L_P(1)\ne0\).
The actual zero reads of \(Bv_5,xz\) there express
\(D_Q(1),D_M(1)\) as nonzero scalar multiples of
\(\alpha,\, [P]_4\alpha+\beta\), respectively, where
\(\alpha[p]_5+\beta[q]_1\) is the degree-five \(E\) coefficient.
These cannot both vanish: otherwise the ordinary four-knot
caps hold (recover the degree-four commutator cap using
\(xJ-Jx=J^2\)), a contradiction. Thus use \(D_Q\) if
\(\gamma\ne0\), and \(D_M\) if \(\gamma=0\); the selected
minor is nonzero at 1. Its quotient by \(x^2R(x)(x-d)\)
has degree at most two and vanishes at \(g\). Since
\([P]_4\ne0\), the shared determinant applies and a same-clock
endpoint mismatch would force the selected minor to vanish at 1.

### Old repeat failures are impossible

At an incompatible off-endpoint repeat \(r\), the rank-two
read kills every tested ideal. Writing \(J_i=J[x^iP](r)\),
\(V_i=J[x^iv_5](r)\) gives
\(J_1=gJ_0,\ J_2=gJ_1,\ V_0=\xi J_0,\ V_1=\xi J_1\).
Moreover such a repeat must be a proper Lobatto root
\(D_L(r)=0\): distinct nonzero amplitudes \(H\) at this
unmasked clock force both scalars in the local identity
\(G=SH\) to vanish. Below \(D_L\) is the degree-six
shifted Legendre derivative divided by 56.

* At \(d\), \(dD_1+D_0=0\) solves the literal sum
  \(S=N/A\) with coprime coefficient and constant over
  \(\mathbb Q[d]/D_L\). Clear \(A(6A-N)\) in all scalar
  polynomials. Then \(J_0J_2-J_1^2,\ J_0V_1-J_1V_0\),
  and \(V_0-\xi J_0\) (use \(g=J_1/J_0\)) give
  degrees 10,9,7 in \(\kappa\) and exact gcd one.
  Here \(J_0=P(d)L_P(d)\ne0\).
* At either old \(a,b\), the repeated proper root \(r\)
  gives \((r+1)S^2-r(6+r)S+6r^2=0\).
  At prime 103 the degree-six clock polynomial is
  irreducible and \(r+1\) is a unit, so \(r,S\) are
  integral. In the full degree-six by degree-two
  residue quotient, \(6-S\) is a unit. The quadratic
  \(J_0J_2-J_1^2\) and cubic \(D_1(J_0V_1-J_1V_0)\)
  have unit pseudo-resultant there. For a quadratic
  \(aX^2+bX+c\), if \(UX+V\) is the cubic remainder
  scaled by \(a^2\), the test is
  \(aV^2-bUV+cU^2\), zero also when \(a=0\).
  It is a condition on integral coefficients; no
  integrality assumption on \(\kappa\) is needed.
* At \(g\), \(J^2P(g)=J^3P(g)=0\) follows from the
  \(z_1,xz_1\) zeros. After removing the harmless
  powers of \(g\) and scaling by \(6-S\), write these
  affine tests \(A\kappa+B=0,C\kappa+E_0=0\).
  All four coefficients are polynomials of degree
  at most two in \(S\). Thus \(AE_0-BC\) has degree
  at most four, and its reduction at 103 has degree
  four and unit leading coefficient in the six-root
  field. This makes \(S\) integral. In the full
  degree-six by degree-four quotient, \(A\) and the
  denominators for \(\kappa=-B/A,d,\xi\) and the
  inverse of \(F\bmod R\) are units. Put
  \(Q_{\rm aff}=Jv_5/F\bmod R\). Then the numerator
  of \(Q(g)-\xi L_P(g)\), after multiplying by
  \(P(d)R(d)\), is a unit. But this head fit must
  vanish at the repeat, impossible.

Therefore the next mismatch is a genuinely new sixth
label \(h\). A second endpoint before it would have
matched the two quintic inputs (which impose the old
head ratio at 1); the two independent top coefficient
pairs \(([P]_4,1),(1,0)\) would then kill
\(\alpha,\beta\), since \(B,E\) are independent on a
compatible endpoint pair by the local Gram rank above.
This is the same four-knot contradiction.

### The dual-root sextic obstruction

Use the transferred reads at \(a,b,d,g,h\), including the
cubic fit of \(J[x^2P]/u\).

In the literal variable let \(j=JP/x^2\), a cubic.
Set \(i_0=Jv_5/x^2\) if \(\gamma\ne0\), and
\(i_0=J[xP]/x^2\) otherwise; set \(i_1=J[x^2P]/x^2\).
The selected nonzero quintic minor is a nonzero constant
times \(x^2R(x)(x-d)(x-g)(x-h)\). The paid sextic minor
is an affine multiple of that same hull. Subtracting
gives \(L_P(i_1-A_0 i_0)\equiv0\bmod j\) for an affine
\(A_0\). If \(L_P,j\) are coprime, the remainders of
\(i_0,xi_0,i_1\) are dependent. The exact degree-three
pseudo-remainder determinants, after the nonzero
scalings in the replay, are up to constants
\[
 \kappa^2(4\kappa+1)^6 Z_2\,\Delta_d^2 S^6(S-6)^7
 \begin{cases}
 (3(S-2)\kappa+7S-9)^2,&i_0=Jv_5/x^2,\\
 1,&i_0=J[xP]/x^2,
 \end{cases}
 \qquad \Delta_d=S+6(S-1)\kappa .
\]
Every factor is nonzero in its branch: the extra
factor is proportional to \(\gamma\) and \(d-1=
(\kappa-1)\Delta_d/[(4\kappa+1)Z_2]\).

If \(L_P,j\) share a root, \(j-L_PF/x^2=
(\kappa-1)\eta(x-1)R\) makes it an old \(a,b\);
\(L_P(1)\ne0\) in the literal clock. Rescale by the
offending old label, naming it 1 and the other \(b\)
algebraically, without moving any physical row.
The endpoint is now \(c=-b(b+1)/D\), \(D=b^2-4b+1\);
\(\kappa=1+(c-1)/L(1)\) is fixed by \(L_P(1)=0\)
and this \(L(1)\ne0\) since \(c\ne1\).
Use the nonzero combined fifth minor
\(D_Q+D_M/k_0\), \(k_0=[P]_4\ne0\), divided by
\(x^2(x-1)(x-b)(x-d)\) as \(H\). Its two distinct
roots are the new \(g,h\), hence its leading coefficient is
nonzero. Use the cubic-fit remainder test with
\(D_3=(x-1)(x-b)(x-d)\), without cancelling \(L_P\).
The two exact rational numerators have gcd, up to constants,
\[
 b^4(b-1)(b+1)^3(2b-1)^2(3b-1)(5b-2)
 (b^2+2b-1)(5b^3-28b^2+18b-3)^2 .
\]
The old three-read guards exclude \(b,b\pm1,2b-1\).
The last four factors are excluded by nonzero
lower-match slope, \(\kappa\ne0\), \(P(d)\ne0\),
and \(d\ne c\), respectively, by the replayed
formulas. Thus the live-head nonresonant third
endpoint is impossible.

## Direct cut at a live-head resonant third endpoint

Keep the same actual-origin and no-proper-clean assumptions
as in the nonresonant third cut, now with \(S=1\).
The literal first two clocks are the roots of
\(R=x^2-x+1/5\). They remain compatible on all physical
repeats: \(D_L\bmod R=11/125\), so the non-Lobatto
forward identity fixes the active \(H\)-amplitude at each.
Use \(F=J[xR]\), \(p_4=x(x-1)R\).
At the first endpoint the head ratio is \(F(1)=1/60\),
and the lower fit is \(Jp_4=LF-xp_4/10\), \(L=6(x-1)/5\).
The endpoint moments are
\[
 Jp_4(1)=J[xp_4](1)=JF(1)=J[xF](1)=0,\qquad
 J[x^2p_4](1)=-1/2100 .
\]

**Sextic endpoint test.** If two genuine quintic zero outputs
have independent top pairs \(([p]_5,[q]_1)\) and their
ideal primitives vanish at 1, at least one of their
endpoint coefficients \(\alpha[p]_5+\beta[q]_1\) is nonzero.
Indeed \((\alpha,\beta)\ne(0,0)\) by the weighted four-knot
theorem (recover the fourth commutator from \(xJ-Jx=J^2\)).
The zero read forces \(\Omega\) proportional to \(E\) on
any two endpoint rows in the prefix. A genuine sextic
zero output with nonzero ideal value at 1 would force
\(B\) into the same line. Such two rows have rank one,
against rank three of \(B,\Omega,E\) on the three
retained endpoint rows.

Before the fourth debut the quintics \(Bxp_4,(x-1)(BF-\Omega)\)
and the sextic \(Bx^2p_4\) have zero input. Their scalar
parts are anchored, \(\Omega=0\) at reflected zero, and
\(B=0\) off the endpoint implies \(\Omega=0\), so the two
old weighted labels and the endpoint account for all rows.
The quintics have top pairs \((1,0),(1/4,1)\); their two
ideal zeros and the sextic nonzero moment exclude a second
endpoint before the fourth.

Choose \(P=F+\kappa p_4\) to match the fourth head ratio
at \(d\). The input \(z=BP-\Omega\) is zero through \(d\).
The genuine lower fit and match are
\[
 L_P=\ell(x-1),\quad \ell=(6\kappa-1)/5,\quad
 JP=L_PF-(\kappa-1)xp_4/10,\quad
 -(\kappa-1)d/10=\kappa L_P(d).
\]
The lower match has nonzero constant \(\kappa\ell\) since
\(d\ne0,1\); its slope \((4\kappa+1)(1-3\kappa)/10\) is
therefore nonzero. In particular \(k_0=[P]_4\ne0\) and
\(\delta=(6/5-(1+\ell))k_0\ne0\).
The quartic commutator is refunded by \(a,b,d\) and the
first endpoint. A first mismatch at a \(d\)-repeat would
force \(L_P(d)=0\) by the two independent lower reads,
against the match (\(\kappa=1\) would give \(d=1\)).
The \(a,b\) blocks cannot mismatch. At a second endpoint
before the fifth, \(xz\) has zero output, whether \(z\)
matches there or that row borrows a zero diagonal.
Together with \(Bv_5\), \(v_5=(x-d)p_4\), it gives top pairs
\((k_0,1),(1,0)\) and both ideal values zero at 1. The
sextic \(Bxv_5\) still has zero input and ideal value
\(-1/2100\), so the same endpoint test excludes that row.

The fifth debut \(g\) must fail the match, since the affine
lower match cannot have another root. It has zero diagonal.
The actual fits \(L_P,Q,M\) to \(JP,Jv_5,J[xP]\) agree with
a common head ratio on \(a,b,d,g\). For
\(D_Q=Q JP-L_PJv_5\), \(D_M=L_PJ[xP]-M JP\),
the shared identity gives \((1+\ell)D_M=\delta D_Q\).
After division by \(x-1\) the two endpoint values are
\(Q(1)/60,-M(1)/60\), since \(P(1)=1/60\). They are not
both zero: the first endpoint reads for \(Bv_5,xz\) would
kill \(\alpha,k_0\alpha+\beta\). Thus \(M(1)\ne0\) by
\(\delta\ne0\). The degree-seven bound and all known roots
now give
\[
 D_M=A x^2 R(x)(x-d)(x-1)(x-g),\qquad A\ne0 .
\]

Use the shared pair \(z_1=(x-g)z,\ z_2=Bv_5-\xi z\).
Their first later failure must occur by the sixth debut,
and both quintic and both clock-multiple sextic outputs
are zero through it by the commutator refund. A second
endpoint through this prefix again fails the endpoint
test: the paired quintics have independent top pairs
and zero ideal values at 1, and \(B(x-g)v_5\) has zero
input through that endpoint (even at a failure, since
\(v_5(1)=0\)) and ideal value \(-1/2100\).

The paired determinant is \((x-g)D_M/\delta\).
No new clock is a root; an incompatible old off-endpoint
repeat requires a double root because both ideal/head
pairs vanish separately. Thus only a repeat of \(g\)
could fail. On such a repeat the zero reads of \(z_1,xz_1\)
give \(J^2P(g)=J^3P(g)=0\), by integrating
\((x-g)P,x(x-g)P\). But
\[
 \frac{J^2P(x)}{x^3}=\frac{(x-1)^2(4\kappa(x-1)+x)}{120},
 \qquad
 \left.\frac{J^3P(x)}{x^4}\right|_{\kappa=-x/[4(x-1)]}
   =\frac{x(10x^2-28x+21)}{50400(x-1)}.
\]
At \(g\ne0,1\) the first forces the substitution and
the second is nonzero (discriminant \(-56\)).
This excludes the resonant third endpoint too.

## A double advance with two matched quintics

Let \(y=Bp-\Omega q\) be a paid quartic with \(Ky=0\), and
put \(z=N'y,\ v=(x-\lambda)y\) for a constant \(\lambda\).
Suppose both quintics are matched on a physical prefix
that refunds \(Kz=Kv=0\). Then \(K(xy)=0\) as well, and
the exact operator identities are
\[
 \begin{aligned}
 N'v+N'z&=(x-\lambda)z,\\
 N'[(x-\lambda)(x-g)y]
    &=(x-\lambda)(x-g)z+(\lambda+g)N'z-2N'(xz).
 \end{aligned}
\]
Indeed \(N'(xy)=xz-N'z\) by \(Ky=0\); applying \(K(xy)=0\)
and \(Kz=0\) gives \(N'(x^2y)=x^2z-2N'(xz)\).
If the first later failure of either quintic is at a
new \(g\ne\lambda\), the first identity and the zero
diagonal give \(z_g=0\), so \(z\) stays matched. At its
next failure the zero diagonal pays the second identity
whenever its sextic input was zero strictly earlier:
then the failing clock must be \(\lambda\) or \(g\).

Let \(U=Jp,V=J[xp]\) and write the true reads
\(z=BU-\Omega L_y,\ N'(xy)=BV-\Omega Q+\epsilon E\).
Any off-endpoint weighted row where \(z,N'z\) vanish
is a root of \(QU-L_y V\), since there \(N'(xy)=0\).
At an incompatible off-endpoint repeat of \(z\), if the
zero diagonal pays \(N'z,N'(xz)\), their individual
ideal zeros give \(JU=J^2U=0\) by the independent
same-clock base/head reads and \(J[xU]=xJU-J^2U\).
These are actual paid outputs, not a sextic commutator.

## The second endpoint cannot precede the fourth debut

Suppose the first endpoint is the first or second
weighted nonzero debut and the second endpoint is
strictly before the fourth debut. As in the other
weighted cuts assume there are no proper clean rows.
Name the first two literal labels \(1,b\) algebraically
in either physical order, and let \(c\) be the third.
Use the common \(p_3,F,p_4,U=Jp_4,V=J[xp_4],L,m,D\).
In particular \(N'(Bp_3)=BF-\Omega\) and
\(N'(Bp_4)=BU-\Omega L\). A compatible endpoint pair
would make \(B,E\) independent there. Then any two
zero-output quintics with independent top pairs would
kill \(\alpha,\beta\), impossible by the weighted
four-knot theorem.

Strictly before the third, \(Bp_3\) is zero, so
\(BF-\Omega=0\) and the endpoint pair would be
compatible. The matched \(Bxp_4,x(BF-\Omega)\) exclude
this by their independent top pairs. Strictly before
the fourth, \(y=Bp_4\) is zero everywhere (including
reflected zero and weight-zero rows). If \(L(1)\ne0\),
the zero lower output \(BU-\Omega L\) would give a
compatible endpoint pair. The matched \(xy,N'y\)
have independent top pairs \((1,0),(1/5,m)\),
so \(L(1)=U(1)=0\). The exact old fits give
\[
 L(1)=\frac{3A(b)}{5(2b-1)D},\qquad
 A(b)=5b^3-6b^2+4b-1,\qquad
 V(1)=\frac{(2b-1)(2b^2-2b+1)}{30D}\ne0.
\]
The zero output of \(xy\) at the endpoint pair
makes \(\Omega,E\) independent there: otherwise
\(V(1)\ne0\) would put \(B\) in their line, against
the local rank three on the three endpoint rows.

Hence \(Ky=0\) by the two off-endpoint labels \(b,c\)
and the independent pair. Its first failure is the
fourth debut \(d\), with zero actual diagonal. The
quintics \(z=N'y,\ v=(x-d)y\) match through \(d\);
the labels \(b,c,d\) and the pair refund both. Apply
the double advance with \(\lambda=d\) and \(L_y=L\).

At the first later failure of either quintic, \(v\)
cannot fail at an old clock and both quintics vanish
on all endpoint rows (\(U(1)=L(1)=0\)). A failing old
off-endpoint repeat would force \(J^2p_4=J^3p_4=0\)
by the double-advance read. This is impossible: clear
the two anchored polynomials as \(60D J^2p_4/x^3\) and
\(840D J^3p_4/x^4\), with \(Dc=-b(b+1)\). They are
integer polynomials in \(x,b\); their \(x\)-resultant
has remainder \(-4b^2-4b-3\) modulo \(A\) in
\(\mathbb F_{11}\), where \(A\) is irreducible (no
residue root). Hence the primitive \(A\) cannot divide
the integer resultant and \(A(b)=0\) excludes a
common nonzero clock root. No integrality of the actual
clock is assumed.

The fifth debut \(g\) must fail (\(v_g\ne0\)), and
\(z\) still matches there by the first identity.
The quintic minor \(QU-LV\) has roots \(b,c,d,g\)
and a double zero at 0. It has a simple zero at 1
since \(U(1)=U'(1)=L(1)=0\) but its derivative is
\(-mV(1)\ne0\). The degree bound seven precludes any
new weighted root, so \(z\) must fail by the sixth
debut. Strictly before that failure the sextic
\((x-d)(x-g)y\) is zero on all weighted labels.
The second identity restricts the failing clock
to \(d\) or \(g\), where the same nested-integral
test excludes an incompatible repeat.

## The second endpoint cannot lie between fourth and fifth

Keep the same first/second placement and literal labels.
Before \(d\), the weighted-fourth compatibility checks at
\(b,c\) still apply: the quartic and quintic scalar hulls,
or the signed sextic at \(c\) when \(I=0\), only use values
off the endpoint. Match \(P=F+\kappa p_4\) through \(d\)
and now put \(y=BP-\Omega\). Its true lower fit is
\(L_P=x-c+(\kappa-1)L\), with
\((\kappa-1)\eta d=\kappa L_P(d)\), \(\kappa\ne0,1\).
The three off-endpoint heads and the first endpoint
refund \(Ky=0\). No earlier first mismatch can repeat
\(b,c,d\): use the same weighted-fourth lower and higher
reads at those off-endpoint sites, including the signed
\(Bx(x-d)p_4\) read when \(I=0\) at \(c\).

If the second endpoint were compatible, the matched
\(B(x-d)p_4,xy\) would kill both endpoint coefficients.
It is therefore the first mismatch, with zero diagonal.
The two lower reads force \(JP(1)=L_P(1)=0\), giving
\(L_P=\ell(x-1)\) and
\(\kappa=-(5b-2)D/(3A)\), where \(A\ne0\).
The affine lower match at \(d\) has nonzero constant
\(\kappa\ell\), so its slope
\(-(\kappa+1/4)(4/5+L'(\kappa-1))\) is nonzero and
\(k_0=[P]_4\ne0\). The genuine zero read of \(xy\)
on the two endpoint rows gives \(\Omega,E\) independence
as before: \(12A\,J[xP](1)\) is the positive real
quartic from the off-endpoint guard divided by 30.

Now \(z=N'y,v=(x-1)y\) match through that second endpoint,
and \(b,c,d\) and the independent pair refund both.
Use the double advance with \(\lambda=1\).
Let \(T=12AP=12AF-4(5b-2)Dp_4\).
A failing old off-endpoint repeat of \(z,v\) has
independent base/head reads; the paid \(z,xz\) reads
force \(J^2P=J^3P=0\) as before. Its clock must also
be a proper Lobatto root by the no-clean forward
identity. This time the \(b\)-resultant of
\(60J^2T/x^3,\ 840J^3T/x^4\) has degree 19 in \(x\)
and is coprime to \(D_L\), excluding the repeat.

Both matches at a new fifth would give \(y=z=0\)
there, a second root of the lower affine match besides
\(d\). Thus the first failure is at \(g\), and the first
double-advance identity gives \(z_g=0\), and hence
\(N'(xy)_g=N'v_g+z_g=0\). Now write
\(U=JP,V=J[xP]\). The minor \(QU-L_PV\) has the
same degree bound and seven roots counted with
multiplicity as in the earlier subcell. Here it is
nonzero by the exact scalar check: otherwise
\(JT/[x^2(x-1)]\) would divide \(J[xT]/x^2\).
The two pseudo-remainder coefficients have gcd
\(b^2(b^3-14b^2+8b-1)\) up to a constant, forbidden
by \(b\ne0\) and \([T]_4=-5(b^3-14b^2+8b-1)\ne0\).
The divisor stays quadratic under this guard.

Thus \(z\) must fail by the sixth debut. The mixed
sextic \((x-1)(x-g)y\) is zero strictly before that
failure: it vanishes at \(1,g\), and a matched \(z\)
on \(b,c,d\) preserves the old \(y\) match since
\(U(r)=P(r)L_P(r)\) and \(L_P(r)\ne0\) at those old reads. Reflected zero and all
unweighted off-endpoint rows are silent. The second
identity restricts failure to 1 or \(g\). But \(z\)
always vanishes at 1, and a repeat of \(g\) is
excluded by the same proper-root resultant.

## The second endpoint must also follow the sixth debut

Keep the same first/second placement and no-proper-clean
assumption, with the second endpoint now after the fifth.
The off-endpoint \(b,c,d\) checks of the preceding cut
give \(y=BP-\Omega\) matched through \(d\) and refunded
\(Ky=0\); no earlier repeat can fail. The nonzero affine
lower match \(A_*\) makes the distinct fifth \(g\) the
first mismatch of \(y\), with zero diagonal. Use the
shared pair \(y_1,y_2\), and put \(z=N'y\), \(U=JP\),
\(V=J[xP]\). The shared vector identities give
\(z=(\gamma-1)y_1+\delta y_2\) and
\(\gamma N'y_1+\delta N'y_2=(x-g)z\). In particular
\(Kz=K(xy)=0\).

At a first paired failure repeating \(b,c,d\), the old
and failing base/head pairs are independent (a failure
there is a mismatch of \(y\)). The shared outputs give
\(z=0\) at both rows, hence \(U=L_P=0\). At \(d\) this
contradicts the lower match. At \(b\), the individual
\(y_1\) zero primitive gives \(V(b)=0\), contradicting
the positive-quartic check where \(L_P(b)=0\).
At \(c\) the only possibility is \(I=0\); the paid
scalar sextic \(B(x-g)v_5=(x-g)y_2+\xi y_1\) then
has ideal \(J[x^2p_4](c)\ne0\), against the two zero reads.

**The fifth repeat.** If the first paired failure repeats
\(g\), the two incompatible reads of \(y_1,xy_1\) yield
\(J^2P(g)=J^3P(g)=0\), and the two reads of \(y_2\)
give \(Q(g)-\xi L_P(g)=0\). The incompatible off-endpoint
repeat forces the proper Lobatto equation \(D_L(g)=0\).
Write
\[
 A_2=60D\,J^2p_4(g)/g^3,\quad A_3=840D\,J^3p_4(g)/g^4,\qquad
 B_2=120J^2F(g)/g^4,\quad B_3=2520J^3F(g)/g^5 .
\]
The nested moments give
\(\kappa A_2=-DgB_2/2,\ \kappa A_3=-DgB_3/3\).
Their \(b\)-eliminant \(2A_2B_3-3B_2A_3\) has degree
four and leading coefficient \(-7(3g^2-10g+15)\),
a unit in the degree-six proper-clock field modulo 103.
As in the earlier fifth-repeat probe, the entire
degree-six by degree-four residue quotient is used.

Use \(\kappa=-DgB_2/(2A_2)\), \(d=\kappa L_P(0)/A_*'\),
and \(\xi=-L_P(g)/A_*'\). The genuine fit \(Q\) here
uses \(b,c,d\): set \(R=(x-b)(x-c)\) and
\(q_0=(Jv_5/F)\bmod R\). Its necessary cleared head zero is
\[
 P(d)R(d)\bigl(q_0(g)-\xi L_P(g)\bigr)
 +\bigl(Jv_5(d)-P(d)q_0(d)\bigr)R(g)=0 .
\]
The replay verifies that all used denominators and the
displayed expression are units in the whole residue
quotient, without inverting \(P(d)R(d)\) there.
Since the two monic equations make \(g,b\) integral at
the prime, any physical solution would reduce in a
nonzero quotient of this bank. The unit excludes it.

**An endpoint failure.** If a second endpoint matched both
quintics before their first failure, it would be compatible
and the independent top pairs would kill the two endpoint
coefficients. A first failure must occur by the sixth
distinct weighted debut. With the old repeats excluded,
a second endpoint before that debut must itself be the
first failure. At that row \(y\ne0\) (because \(v_5(1)=0\)
and \(1\ne g\)), but the shared outputs force \(z=0\).
The two independent quartic endpoint reads then give
\(U(1)=L_P(1)=0\). This is precisely the singular scalar
parameter in the preceding cut. The input \(z\) is now
matched through the second endpoint: it is already a
linear combination of the matched pair on the strict
prefix, and zero on the failing row itself.

The same middle-cut pseudo-remainder proves
\(M U-L_P V\ne0\); its roots from \(b,c,d,g\), the double
anchor and the endpoint exhaust degree seven. A new
matched \(z,N'z\) at the sixth would give another root,
using \(N'(xy)=xz-N'z\). At its first failure by the
sixth, the mixed sextic \((x-1)(x-g)y\) is zero on the
strict prefix: it vanishes at \(1,g\), and at \(b,c,d\)
a matched \(z\) preserves \(y=0\) by
\(U(r)=P(r)L_P(r)\), \(L_P(r)\ne0\). Reflected zero
and off-endpoint weight-zero rows are silent.
The double-advance identity restricts the failing clock
to 1 or \(g\), since the genuinely borrowed zero
diagonal pays the sextic and \(N'z,N'(xz)\).
The lower fit \(z\) is identically zero at 1, and an
incompatible \(g\) repeat would give the two nested
zeros excluded by the preceding cut's singular
proper-Lobatto resultant. This excludes a second
endpoint before the sixth distinct weighted debut.

## A genuinely new sixth cannot fail in the first/second placement

The early endpoint can no longer occur through the
sixth debut, and the paired inputs must first fail
by that debut. All earlier incompatible repeats
have been excluded, so suppose their first failure
is a genuinely new sixth \(h\). In the literal clock
the five actual off-endpoint labels are \(b,c,d,g,h\),
not the first pair and the three new labels.
Let \(U=JP,V=J[xP]\). The shared transferred reads
give \(U=uL_P,\ Jv_5=uQ,\ V=uM\) at all five.
The paid clock multiples also give cubic fits of
\(J[x^2P]/u\) and \(J[xv_5]/u\) there.

### Coprime cubic test on the actual five-label hull

Put \(j=U/x^2\) and first suppose \(\gcd(L_P,j)=1\).
Since \(p_4(1)=0\), the old identity for \(U-L_PF\)
gives \(L_P(1)\ne0\) and \(U(1)\ne0\) at the actual
endpoint. Its two true zero reads of \(Bv_5,xy\)
make \(D_Q(1),D_M(1)\) proportional, up to a nonzero
common factor, to \(\alpha,-(k_0\alpha+\beta)\).
Thus the shared dependence selects a nonzero \(D_Q\)
when \(\gamma\ne0\), and a nonzero \(D_M\) otherwise.
After removing \(x^2\), that minor is a nonzero
constant times \((x-b)(x-c)(x-d)(x-g)(x-h)\); the
sextic minor is an affine multiple of the same hull.
As in the third-endpoint proof this makes the
remainders of \(i_0,xi_0,i_1\) dependent modulo \(j\),
where \(i_0=Jv_5/x^2\) or \(V/x^2\) according to the
selected minor, and \(i_1=J[x^2P]/x^2\).

Now normalize the **arithmetic** third clock by \(X=x/c\).
Scale \(F,P,p_4,u\) by \(c^{-4}\), \(v_5\) by \(c^{-5}\),
\(L_P\) by \(c^{-1}\) and the quadratic and cubic head
fits by \(c^{-2}\) and \(c^{-3}\), evaluating at \(cX\).
Integration from zero preserves all the scalar identities,
also when \(c<0\). The three true old fits have clocks
\(b/c,1,d/c\), and the physical endpoint is \(1/c\).
The normalized **scalar first pair** \(1/c,b/c\) has
sum \(w=(1+b)/c\) and product \(t=b/c^2\), with
\(w^2-6t+wt=0\) by the formula for \(c\). The scalar
coefficients of the published generic checker are
therefore exactly the normalized coefficients with
\(S=w\). The first-pair quadratic used by that checker
defines the scalar primitives only; it does not replace
the actual five-label hull already canceled.

The normalized affine slope is \(-Z/[10(2w-3)]\),
\(Z=(4\kappa+1)(3(w-2)\kappa+w)\ne0\).
We have \(w\ne0,6\) and \(2w-3\ne0\) (otherwise
one first-pair root would equal the normalized
third, 1). The factor \(\Delta=w+6(w-1)\kappa\)
is nonzero because \(d/c-1=(\kappa-1)\Delta/Z\ne0\).
The additional factor in the \(Jv_5\) determinant
is proportional to \(\gamma\) and used only when
\(\gamma\ne0\). The other guards are unchanged.
Thus the published pseudo-remainder determinant
is nonzero, a contradiction. This scalar transfer
does not require \(w\ne1\).

### Shared-root multiplicity and the true singular fit

Since \(j-L_PF/x^2=K_0(x-1)(x-b)(x-c)\), a shared
root is at \(1,b\) or \(c\); \(L_P\) is nonzero by
its value at \(d\). If it is the actual endpoint 1,
the middle singular pseudo-remainder check makes
\(D_M\ne0\), yet \(U(1)=L_P(1)=0\) adds an eighth
root counted with multiplicity to that minor.
If it is \(c\), then \(I=0,\ c=1+b\) and the scalar
third-clock normalization has \(w=1\). The resonant
third scalar moment identities give
\(U(c)=V(c)=Jv_5(c)=0\), so the true off-endpoint
fits give \(Q(c)=M(c)=0\). Both minors are at least
double at \(c\). At least one is nonzero by the
first endpoint detection (\(L_P(1)\ne0\)), so the
eighth multiplicity is again impossible.

For the remaining shared root, scale by that old
off-endpoint first-pair label, now named 1; the
physical endpoint in this variable is \(b\).
The published singular scalar formulas still apply,
since \(L_P(1)=0\) at a first-pair root. But the
genuine old interpolation is now at \(1,c,d\), with
head ratios \(F(1),F(c),P(d)\). The endpoint reads
detect a nonzero canonical minor \(D_Q+D_M/k_0\)
as before. Divide by \(x^2(x-1)(x-c)(x-d)\) to get
the genuine quadratic with distinct new roots
\(g,h\). The same cubic-fit remainder test for
\(x^2P,xv_5\) applies using the true old hull.
Its two exact numerators have gcd equal to the
earlier singular guard product times
\((b^2-3b+1)(5b^2-14b+5)\), up to constants.
All earlier guards remain in force. Of the new
factors, \(b^2-3b+1\) divides the guarded numerator
of \(P(d)\), and
\[
 F(c)=\frac{c^2 b(b-2)(2b-1)(5b^2-14b+5)}{12D^2}
\]
is nonzero on the live third row. This eliminates
the last singular case.

The required first paired failure has no possible
clock. Together with the pure, third and fourth
cuts this exhausts the stated actual no-proper-clean
origin chart.

## Exact replays

For the shared and pure arithmetic, run:

    python3 -B scalar.py

For that same replay plus the weighted fourth identities, run:

    python3 -B weighted_fourth.py

The headless third uses fixed literal clocks and one remaining
parameter. Check its three exact branches separately:

    python3 -B headless_third.py repeat-d
    python3 -B headless_third.py repeat-g
    python3 -B headless_third.py second-root

The live-head nonresonant third shares the old scalar fits and
second-root chronology. Its five small checks run separately:

    python3 -B live_third.py repeat-ab
    python3 -B live_third.py repeat-d
    python3 -B live_third.py repeat-g
    python3 -B live_third.py generic
    python3 -B live_third.py singular

The resonant live-head third uses only the elementary
fixed-clock integrations and a quadratic sign test:

    python3 -B live_third.py resonant

The first/second placement cuts use the same double advance and
small exact nested-integral resultants:

    python3 -B live_third.py early-second
    python3 -B live_third.py second-between
    python3 -B live_third.py delayed-repeat-g

The delayed-repeat-g mode drives the same proper-Lobatto
head-fit check with the actual old off-endpoint labels \(b,c,d\).
The new-sixth generic cut uses the same generic replay above;
its remaining off-endpoint shared root changes the three old
labels in the singular replay:

    python3 -B live_third.py early-off-endpoint-singular

The repeat-ab and repeat-g checks use complete, integral
degree-six clock quotients at prime 103, not samples of
numeric clocks. The other checks are characteristic zero.

All use SymPy exact rationals and polynomial gcds. In the
pure case the additional guards \(I\) and \(h_6\) are nonzero
respectively by \(\theta=t_0\ne c\) and by the fourth-head
test; the weighted proofs do not remove \(I=0\).
The earlier fixed Lobatto replay cited above is reused unchanged.
