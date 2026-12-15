# The first retained DIRK14 origin endpoint has nonzero projected base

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
This is a written chart restriction with one exact replay, not
a theorem that the exceptional clock is always zero, a Lean
certificate, or an exclusion of the remaining weighted case.
The unrestricted real interval remains 20–21.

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

## Direct cut at a pure first endpoint

Suppose \(B_{i_e}=0\). The shared bank shows \(W_{i_e}\ne0\)
and exactly three earlier weighted labels \(a,b,c\), in
chronological order (rename \(b_*=b\)). None equals \(\theta\)
because \(E\) is nonzero on every retained endpoint row.

### The fourth clock and head are forced

Put \(p_3=x(x-a)(x-b)\) and \(F=Jp_3\). Its actual input is zero
through \(b\) and its constant error multiplier \(\lambda\) is nonzero
by the two primitive values above. Rescale the head to
\(\Omega=-\lambda W\); all caps are unchanged. The true commutator
on \(Bp_3\) is zero through those two weighted debuts. Its affine
head multiplier therefore vanishes identically, and the first
nonzero \(Bp_3\)-pivot at \(c\) has zero diagonal, by the
diagonal-square commutator formula. The primitives of
\(p_3,xp_3,x^2p_3\) all have zero actual output through this row.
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

Put \(p_4=(x-c)p_3\), \(p_5=xp_4\). The quartic actual scalar input is
zero through the first endpoint and until the fourth weighted
debut. With our head sign its ideal primitive on that zero input is
\(BJp_4=\Omega L\). The first three reads give \(L=A_1-c\), and the
pure endpoint read gives \(L(\theta)=0\). Consequently
\[
 L=m(x-\theta),\qquad
 \theta=-\frac{b(b+1)(3b^2-7b+3)}{2(b-1)^2D}.
\]
All strict pre-fourth rows at labels \(1,b,c\) have
\(\Omega=BF\); all other nonzero head-only entries have clock
\(\theta\). A weighted zero clock also has head zero: \(Jp_4(0)=0\)
but \(L(0)\ne0\). The commutator of \(Bp_4\) is zero through
\(i_e\); three live head reads force its quadratic part to vanish,
and the nonzero \(E_{i_e}\) kills the remaining endpoint coefficient.
Thus the fourth weighted debut \(d_4\) has zero diagonal.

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
The commutator on \(Bv_5\) is zero on its physical prefix through
the first four weighted debuts, and at the earlier endpoint.
The four nonzero head reads at these distinct off-endpoint labels
kill its cubic part, and the endpoint entry kills its \(E\)-part.
Thus the fifth weighted debut too has zero diagonal. The primitives
of \(v_5,xv_5\) therefore give the quadratic and cubic fits \(Q_5,Q_6\)
defined by
\[
 U_5(r)=u_r Q_5(r),\qquad U_6(r)=u_r Q_6(r)
 \quad (r=1,b,c,d_4).
\]
In particular \(Q_5=Q_2-dL\). On the strict pre-fifth prefix at any
off-endpoint row the same reads hold with \(B_rJv_5(r)\),
\(B_rJ[xv_5](r)\) in place of their ordinary-normalized values and
\(\Omega_r\) as head. The rational replay shows that
\(Q_5(r),Q_6(r)\) are not both zero at any of the four old weighted
labels; thus every repeat at those labels still has
\(\Omega_r=B_r u_r\). The off-endpoint identity in the
shared bank ensures that all other strict pre-fifth
off-endpoint rows have zero head whenever their anchored
scalar input is zero.

All remaining mixed inputs will vanish strictly before the fifth
debut. Because its diagonal is zero, their outputs there vanish
as well. If \(g\ne\theta\), their primitive equations simply use
\(u_g=\Omega_g/B_g\). If \(g=\theta\), use the same equations with
\[
 u_g=\frac{\Omega_g-(E_g/E_{i_e})\Omega_{i_e}}{B_g}.
\]
Indeed at the earlier pure endpoint \(B_{i_e}=0\), so its zero
primitive read fixes the coefficient of \(E\) from the head
multiplier at \(\theta\). Subtract this read, scaled by
\(E_g/E_{i_e}\), at the fifth row. This works for each tested
primitive with the **same** \(u_g\), and uses only actual
prefix-zero inputs, not a new projection. It does not divide by
\(u_g\).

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

## Exact replay

The rational guard is the product of
\(b,b+1,b-1,b-2,2b-1,D,b^2-3b+1,5b^2-14b+5\).
They are nonzero respectively by nonzero distinct weighted
labels and \(c\ne0\), the two nonzero first primitive ratios,
the formula for \(c\), \(\theta\ne c\) (factorization of
\(\theta-c\)), and \(F(c)\ne0\) (its numerator is a nonzero
prefactor times \(5b^2-14b+5\)). The sextic guard \(h_6\)
is then nonzero by the fourth-head test. Distinctness of
\(1,b,c,d_4\) supplies the interpolation denominators.
The replay uses exact rational functions and exact polynomial
gcds, not floating-point or order-pattern samples.

Run the exact replay from this directory with Python and SymPy:

    python3 -B scalar.py

The earlier fixed Lobatto replay cited above is reused unchanged.
