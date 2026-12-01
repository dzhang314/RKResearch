# Original real DIRK14 M6: three fourth directions fail with two forward cores and constant reflected factor

**Exact scope.** Real ordinary order-14 lower triangular
RK of width 19, full E11, original M6 double gain E7 to E8,
k=0,z=2, nonzero numerical q pools, actual reflected cubic
d proportional to q (normalize d=q), and f4=3. This cell
is impossible. The f4=2 or affine reflected alternatives
with nonzero pools are not included. The
[zero-pool two-forward-core proof](../dirk14-m6-corefree-two-forward-zero-pool-exclusion/README.md)
is independent. No unrestricted stage bound is changed.

## 1. The two pure axes are literal physical ghosts

Use the [original M6 marks and strips](../dirk14-m6-original-low-core-exits/README.md)
with literal first zero and literal marked terminal
e_s at 1, Ae_s=0, both ordinary and reflected low
conditions, k=0 and z=2. In this constant-reflected
case M3=R q, M4=q P1, M5=q P2, M6=q P4 and M7^0=q P5.
In particular q is the actual d killing E10.
The nonzero scalar q pool kills through degree 11
and has at least 13 distinct supported labels.
The true numerical spine gives at least nine head
labels, and at z=2 the backward cap and rank f4=3 give
**actual** F4=U_f+R w. Thus each member of U_f, and w,
really has grade four.

Let g be any localized member of U_f at one clock.
The genuine product q g is in M7^0=q P5 because
q=d annihilates E10 and testing against E6 costs
6+4=10. Its q-multiplier vanishes at all the other
at least twelve q support labels, so q g is
literally zero. Similarly b g∈q P4 even using its
grade-six allowance, due to the genuine rooted
weighted pairing; its localization forces b g=0.
Clock invariance lets g range over the local
components of every U_f vector. Thus at each
physical row touched by U_f, its b and q entries
are both zero.

Here is why each such row is an actual coordinate
axis of U_f (not a nominal representative).
A nonendpoint axis e_i with b_i=q_i=0 annihilates
M7^0, so e_i=p(c)+f+λ e_s for deg p<=6, f∈F6.
At literal origin p(0)=0. Pair with the genuine
b(1−c)P5. The left side is zero, f is pure and
the terminal is killed. The positive x(1−x) Gram
for p/x gives p=0. The literal terminal coordinate
then gives λ=0, since F6 is zero there. Hence e_i
is a real vector of F6, and the line spanned by it
is clock-invariant, so e_i∈U_f. Both literal
endpoints vanish on U_f from the true F6 marks.
It follows that U_f has exactly two touched physical
rows and is **the span of their two coordinate axes**:
if it touched more, their independent axes could not
fit; if fewer its dimension would be too small.
They may share their numerical clock without merging
any raw operation. Write those actual grade-four
axes H1,H2, with respective clock τ1,τ2.
Both b,q vanish there, and w vanishes pointwise
there by local orthogonality. The same exact axis
criterion shows every actual head is q-live: if
w_i!=0 and q_i=0, then bw∈qP4 gives b_i=0, forcing
e_i into U_f contrary to w⊥U_f.

## 2. A fixed quintic with fourteen distinct q-live labels

Since the true w has grade four, the genuine signed
q w belongs to M7^0=qP5. Thus q w=q P(c) for a
polynomial of degree <=5, and w=P(c) on every actual
head. The literal terminal formula is
e_s=G(c)+u_s+w S(c), G=xD, deg S<=3. Off the two
pure ghost axes, the literal terminal equation at
every head gives G+SP=0, so by at least nine distinct
head labels and degree <=8 it is an identity.
Hence P divides G up to scale and degree at least
four. The following is a true clean-only grade-five
contrast, even if τ1=τ2:

    R=P(c)−w−P(τ1)H1−P(τ2)H2.

Its physical q product is zero everywhere (qghost=0,
q w=qP); at each proper fixed root r with P(r)!=0, the
bR Lobatto cardinal reads force the genuine quiet clean
mass at r (total degree at most 12).
The [q-silent clean lemma](../dirk14-m6-corefree-affine-quintic-clean-exclusion/README.md)
allows at most one such proper root. Hence P is a
fixed quintic proportional to D/(x−a) omitting one
proper root a; normalize it monic by scaling w.
Its sole supported proper clean is the **first**
proper clean a, with positive ordinary fixed mass.
R is supported on exactly the literal clean 0,a,1.
The two literal endpoints and a are q-silent; the
two ghosts are separate physically q-silent rows.
Every other row is a q-live head or proper clean:
no other proper clean can be q-silent by the lemma,
and the full k=0 local trace (1,U_f,w) gives only
one clean at a numeric label.

Thus precisely fourteen raw q-live rows. Their
numerical labels are distinct: w=P on heads,
the same nonzero amplitude at each head label
so two such rows at one clock would have identical
local physical evaluations; present extra cleans
must be P-roots, disjoint from head labels.
Potential clean/head coincidence at 0,a,1 does not
change q-live counting, and ghost axes still differ.

The true q scalar moments kill through 11, and
qw through seven by M7^0 paired with true wP2.
As q w=qP pointwise this also kills degree 12
using the leading coefficient of P. Therefore
the nonzero numerical q weights are the sharp
η/(P_T K)' on the fourteen labels, η!=0,
with P_T the hull of the t present P-root cleans
and K the hull of the 14−t head labels.
Put P_U=P/P_T.

## 3. Exact two-cut product with one fewer numerical head degree

The literal bound bw∈M4=qP1 now writes bw=qB(c),
deg B<=1. At present P-root cleans B vanishes
because q is live and w=0, so B=P_T B1 (possibly
zero). On actual heads b/q=B1/P_U. Hence actual
ordinary deviation from fixed Lobatto has residues

    η B1/(P K)

on P K: these match head weights from the sharp q
law, and the only possibly coexisting clean weights
at 0,a,1 were already fixed. Its numerator degree
<=1−t and denominator degree 19−t give zero
ordinary moments through 13. The difference from the
actual ordinary deviation is supported only on five
P-roots and vanishes by moments. Thus at a missing
root the ordinary deviation is −β^0, and at a present
one it is b−β^0, without fake physical stages.

Use T=J[xP], S_int(x)=∫_x^1(1−t)P(t)dt.
The actual F=A(CR) is genuine E7, pure head cap
wP3, and the actual first proper clean diagonal
is δ_a=T(a)/(aP(a))!=0. Its nonzero first-pivot
square gives a nonzero scalar coefficient to the
actual F8 vector K_A(CR), K_A=CA−AC−A².
To check the scalar cap, in this constant-reflected
case E8=B9=P7(c)+U_f+wP5, not B8, by the exact M5
annihilator qP2. Even if the whole head cap wP5
is not separately pure F8, it kills bP5 by
b w=qB, giving total polynomial degree
<=1+5+5=11 in q. The ghost part also pairs to zero.
The true F8 scalar model is then orthogonal to P5
and anchored at the origin, so lies on H8=L6+L7.
Normalize the actual commutator by its nonzero
H8 coefficient. These are genuine cut profiles,
not an assumed higher-stage-order row.

Let Ω and Λ hull the heads with physical index
before and after the first clean at a, j=deg Ω,
K=ΩΛ. The forward/head zero values give

    T+P U3=Ω A_*,      H8+P U5=Ω C_*,

with degree caps 8−j and 10−j. The actual
grade-six weighted b(1−C)R advances in reverse
to the raw row at a up to nonzero factor,
with true model b S_int+q R5, deg R5<=5 by
integration by parts against E6 and zero literal
terminal coordinate. That row is zero on every
late head and later P-root clean. Thus

    R_*=B1 S_int+P_U R5 = Λ B_*,
                           deg B_*<=j−4.

The degree of R_* is at most 10−t by the **true**
M7^0 cap, and deg Λ=14−t−j. The root compensation
from the ordinary deviation and genuine later
reverse clean zero gives
R_*(r)=−β_r^0 P'(r)K(r)S_int(r)/η at each P-root,
whether present or missing: in the former use
R5=−b S_int/q, in the latter P_U(r)=0.
Multiplying by T(r) gives the true polynomial
product η A_* B_*=F_a with degree exactly four
and same fixed nonzero five values as the
[earlier chronology proof](../dirk14-m6-corefree-fixed-quintic-seven-head-chronology/README.md).
At the same five roots C_* T=A_* H8.

Now write j*=j+1 (a degree notation, **not** an extra
physical row). We have 5<=j*<=9, exact A and B
degrees 9−j*,j*−5, and C cap 11−j*. Thus the scalar
factors of the product are the same as in the
[coprime fixed fit proof](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md),
but the physical tests below repay them in **this**
two-forward-core architecture.

## 4. Actual low tests exclude all effective counts

At j*=5 the earlier head hull Ω is monic degree
four. The true grade-five input with scalar xΩ
and both ghost coordinates cleared vanishes on
the strict prefix before a. Its true F7
commutator zero at the clean and the nonzero
actual diagonal force Ω(a)=0. Use another
genuine grade-five input with scalar
Ω−Ω(0)P/P(0) and pure head addition
Ω(0) w/P(0), with the ghost entries cleared.
It evaluates to Ω on actual heads and has anchor
zero at origin, so its true commutator at the
same first clean gives Ω(a)−Ω(0)P(a)/P(0)=0.
Thus Ω(0)=Ω(a)=0. At every P-root
Ω(r)=T(r)/A_*(r), with A_* proportional to
F_a in this count. Its degree <=4, zero anchors,
and these samples are exactly the forbidden
constant-forward-factor instance of the fixed
2×2 anchored degree guard. This proof never
treats either ghost as an ordinary-positive row.

For j*=6,7,8 consider (R0,D2) with deg R0<=6,
R0(0)=R0(a)=0, deg D2<=2, mapped to R0+P D2 in P7.
Both dimensions eight. A kernel would have
R0=−P D2, making D2 affine by deg R0<=6
and then zero by the two anchors. Set the target
to actual Ω of degree j*−1<=7. The true E6 input
R0(c)+w D2(c) minus its ghost-coordinate values
is zero through the whole actual earlier prefix
and a. Both ghost corrections have actual grade
four. Its real grade-seven A-image has scalar
J R0 and head cap wP3. At earlier heads it is
zero, so its modeled head polynomial
J R0+P U3' of degree <=8 is divisible by Ω.
At the five P-roots R0=T/A_* from the true
forward cofactor, hence A_*(r)J R0(r)/T(r)
has a true interpolant of degree <=8−j=9−j*.
These are the exact cubic, quadratic, and
linear cofactor tests pinned in the coprime proof.
No unearned wP3 input at grade six occurs here:
the input is wP2; wP3 is used only in the
actual grade-seven A-image.

For j*=9 the ratio C_*T=A_*H8 with A_* constant
and C_* degree <=2 directly contradicts the
fixed nonzero degree-four coefficient of H8/T
on the five P-roots. This is the existing
fixed-ratio guard, paid here by the actual
grade-eight scalar projection of §3.
The disjoint effective count cases exhaust
the stated original cell.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

This packet pins the established exact fixed
tests and original grade premises, without
adding a finite census or compiler build.
