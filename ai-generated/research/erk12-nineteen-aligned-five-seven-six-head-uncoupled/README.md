# The uncoupled six-primal, five-adjoint full spread is impossible

**Result.** No real strict nineteen-stage ordinary rooted
order-twelve ERK tableau satisfies the protected aligned
full-spread \((f_5,f_6)=(5,7)\) chart with genuine
\(\dim L_4=4,\dim L_5=5,\ r=6,q=5\), and \(Bw=0\).
Together with the separate
[coupled dispatch](../erk12-nineteen-aligned-five-seven-cubic-reflected-row/DISPATCH.md)
this excludes **all** \(r=6,q=5\) in that chart, as
recorded in the [narrow join](DISPATCH.md).
Other \(q\), other primal heads, and other width-nineteen
charts remain outside the result; the unrestricted real
interval is still **19–21**.

All indices below are original physical positions.
Write \(C=\operatorname{diag}(c),Y=I-C,B=\operatorname{diag}(b)\),
\(G_0=\ker B\). A raw row has \(b_i=0\); a living row has
\(b_i\ne0\). Grades are rooted size minus one. Use the true
[forward spread and unit marker](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
and [dual spread](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank):
\[
 \begin{gathered}
 F_6=U+wP_5(C),\quad \dim U=1,\quad
 F_5\subset U+wP_4(C),\quad f_4=3,\\
 W=\operatorname{Ann}(E_6)=L_5=sP_4(C),\quad L_4=sP_3(C),\\
 F(c)=e_{19}+u_0+wQ(c),\quad u_0\in U,\quad Q\in P_5,\qquad
 F=XD,\quad
 D=132X^5-330X^4+300X^3-120X^2+20X-1 .
 \end{gathered}
\]
Here \(U\) is the maximal clock-invariant subspace of the
actual \(F_6\), \(bA=bY,\ b_{18}Y_{18}\ne0\),
\(c_{19}=1,\ b_{19}=1/42\), and \(\Xi=Z(D)\) consists of
five distinct interior roots. In this packet the row \(s\)
is genuinely independent of the zero row \(Bw\); it is
**not** identified with \(Bw\).

## 1. Exactly one excess raw slot

The true \(BF_5\subset W\) and full spread give
\(BF_6\subset W+CW=sP_5\). This last row space has no
nonzero one-clock row: there are at least seven
effective active labels from the dual spread. Since
the invariant line \(U\) is supported at one clock,
\(BU=0\). The assumed \(Bw=0\) therefore makes the
whole actual \(F_6\) raw.

Let \(z\) be the number of raw physical rows and
\(g\) the number of distinct raw labels at which
\(s\) has a nonzero physical read. The exact
\(\beta=bY=bA\) scalar rule with density \(1-X\)
through degree ten needs at least six distinct
scored nonunit labels: otherwise the square of
their hull has integral strictly positive against
that density, but zero discrete read. The living
unit terminal is extra, hence \(z\le12\).

Inside the raw coordinate space, \(E_6\cap G_0\)
is the annihilator of \(s|_{G_0}P_4\). Its
origin-zero part is precisely \(F_6\). Indeed,
such a vector has true model \(XP\), \(\deg P\le5\)
by its anchor. The six paid \(bC^j\) moments at
\(0\le j\le5\) vanish, giving \(\int_0^1 XP^2=0\).
Thus
\[
                z-\min(5,g)=7+\epsilon,\qquad
                  \epsilon\in\{0,1\},
\]
where \(\epsilon\) counts a possible origin read.
If \(g\le5\), the restriction of \(W\) to raw
coordinates is clock-invariant by interpolation.
Its invariant annihilator intersected with
origin-zero then makes \(F_6\) invariant, forbidden
by the true forward gain in the terminal ledger.
Thus \(g\ge6,\ z=12,\ \epsilon=0\).
A raw origin would now have its coordinate row
in \(s|_{G_0}P_4\) since \(E_6\cap G_0=F_6\)
is anchored. This is impossible for \(g\ge6\)
by the degree bound for a localized row (and
immediate if \(s\) itself is zero there).
So original origin is living.

The invariant core of \(F_6=E_6\cap G_0\) inside
the raw coordinate space is exactly the sum of
the local \(s\)-kernels on each numerical fibre.
To see this, localized raw vectors in \(F_6\)
are precisely the vectors with zero local
\(s\)-read, and any invariant subspace decomposes
into such local pieces by spectral interpolation.
Its dimension is \(z-g\). Since this is the true
one-dimensional \(U\), \(g=11\).
Thus either eleven raw rows have nonzero \(s\),
each at a distinct active label, and \(U\) is the
axis of the one other raw row; or all twelve
raw rows are \(s\)-active and exactly one label
has two peers, with \(U\) their genuine neutral
contrast. The silent axis in the first form may
share its clock with an active raw row.

In either case every \(s\)-active raw coordinate
outside the \(U\) support has \(w_i\ne0\):
its coordinate functional cannot be in
\(s|_{G_0}P_4\), so some \(F_6\) value reads
nonzero there and \(U_i=0\). At the paired
\(U\) label the projections of \(w\) and a
generator of \(U\) onto the two peers are
independent. Otherwise the local projection
of \(F_6\) would have less than two dimensions,
giving a nonzero local row in \(s|_{G_0}P_4\),
which the other ten active labels forbid.

All seven living rows are honestly zero on
\(F_6\). The unit marker requires their clocks
to be in \(\{0,1\}\cup\Xi\); the six distinct
scored nonunit values and literal terminal
therefore occupy **every one** of those labels
exactly once among living rows. This does not
exclude a raw peer at a living clock.
Each living row is honest through six for
forward primitive tests; its coordinate axis
is not presumed to be in \(E_6\).

## 2. The nonzero quadratic head

Write the genuine \(d=Ac-c^2/2\) as \(u+wR(c)\).
Its first four additional actual clock marks
lie in \(F_6\), so \(\deg R\le1\): already at
the at least ten distinct \(s\)-active raw labels
outside the clock supporting \(U\), a first
overflowing degree six cannot agree with \(P_5\).
If \(R\ne0\), there are at least nine dirty
labels outside that clock. Consequently the
genuine \(d,Cd,C^2d\) span \(F_4\), and the true
square gives \(d^2=dP(c)\) with \(0\ne P\in P_2\).
Each physical dirty read is literally \(P\).
On the stated nine dirty labels the true marker
then gives \(FR=PQ\), which is exact in degree
at most seven.

Call a nonzero raw label missed if a physical
peer reads \(d=0\) but \(P\ne0\). Apart from the
one \(U\) clock, such a label must be a root
of \(R\), hence at most one more. If such an
off-core missed label \(a\) occurs, \(Q(a)=0\)
by the exact fit, and the original marker gives
\(F(a)=0\), so \(a\in\Xi\).

Let \(x\in\Xi\) be the first original nonzero
living receiver. If no nonzero missed label
precedes it, the original grade-three and
grade-four inputs \(C^j(P(c)-d)\), \(j=1,2\),
clear the whole strict prefix, including any
missed zero. The two true primitives there
force \(P\) proportional to
\(10X^2-12xX+3x^2\). This polynomial is coprime
to \(F\) by the
[fixed root test](../erk12-nineteen-aligned-five-seven-maximal-double-head/README.md#2-the-actual-quadratic-its-square-and-its-missed-raw-clocks).
Then \(FR=PQ\) would imply \(P\mid R\), impossible
with \(\deg R\le1\).

If exactly one nonzero missed label \(a_*\)
precedes \(x\), at its first **missed physical
peer** the actual \(C(P(c)-d)\) has zero strict
predecessors, and the true grade-four pure read
is zero there (\(F_4=dP_2\)). Thus \(J[XP](a_*)=0\).
At \(x\) the actual \(C^j(C-a_*I)(P(c)-d)\),
\(j=1,2\), also clear all strict predecessors
and give the two genuine zero primitives.
These are precisely the three-moment system
of the
[positive one-bad determinant](../erk12-nineteen-aligned-five-seven-maximal-primal-bad-clock-timing/README.md#2-exactly-one-bad-nonzero-predecessor-is-impossible-over-the-reals);
its real sum of squares guards every
\(a_*/x\ne0\), including an arbitrary \(U\)
clock or repeated raw physical peers.

Thus both distinct nonzero labels precede \(x\):
one off-core \(a\in\Xi\) and one at the \(U\)
clock \(z_0\). Since \(R(a)=0,\ P(a)\ne0\),
\(P\mid F\). The first missed physical label
cannot be \(a\), because its genuine primitive
\(J[XP](a)=0\) violates the fixed omitted-factor
gate. At the first missed \(z_0\) the same
primitive gives \(J[XP](z_0)=0\).
At \(x\) the true grade-five
\(C(C-aI)(C-z_0I)(P(c)-d)\) clears all
strict predecessors. Its true primitive
gives \(M_1=z_0 M_0\), where
\(M_j=J[X^{j+1}(X-a)P](x)\).
These are exactly the hypotheses of the
[coupled quadratic homogeneous replay](../erk12-nineteen-aligned-five-seven-six-head-coupled-quadratic/README.md#4-a-division-free-finite-scalar-contradiction):
\(a,x\) fixed, \(P\mid F,\ P(a)\ne0,\ \deg P\le2\),
and \(z_0\ne0\). Its 480-case mod-479 product
forbids the resulting division-free relation,
even if both moments vanished. This is an
original forward transfer with its guards paid,
not a claim that the raw core was removed.

## 3. The literal solitary or paired cubic inlet

It remains \(d\in U\). Original \(c_2\ne0\),
since otherwise physical 2 is an exactly
mergeable origin copy and the real
width-eighteen floor is contradicted.
Thus \(d_2=-c_2^2/2\ne0\), so \(U=\mathbb R d\)
is the silent raw axis at 2 or a same-clock pair
including physical 2. Put \(v=Ad\in F_3\).
In the paired case \(v_2=0\) by strictness.
If the other peer \(g_*\) had \(v_{g_*}\ne0\),
the true product \(d\odot v\in F_5\) would
be a nonzero multiple of its single coordinate
axis (both \(d\) peers nonzero). That would
give an invariant line in \(F_6\) not contained
in \(U\), contradiction. Hence \(v\) vanishes at
both peers.

The other peer cannot be physical 3: then \(v_3=0\)
would give \(A_{32}=0\) and \(c_3=c_2\), so physical
2 and 3 are exact copies (both rows use only origin
with the same tap), allowing a width-eighteen
merge. Otherwise \(d_3=0\). If \(c_3=0\), it
forces \(A_{32}=A_{31}=0\), another exact
origin copy. Thus \(A_{32}=c_3^2/(2c_2)\ne0\)
and \(v_3=d_2 A_{32}\ne0\).

In the silent-axis case choose the harmless
\(w_2=0\) gauge. In the paired case, the genuine
local independence of \(d,w\) from §1, and the
zero reads of \(v\) and \(v^2\) on the pair, give
\[
                  v=wR(c),\qquad v^2=w S(c)
\]
literally, with \(R,S\) both zero at the paired
clock \(\lambda=c_2\). There is no \(U\)-part in
either expression: on the pair it would
violate the stated independence, and on a
silent axis it vanishes by the gauge and
\(v_2=0\). The true marks of \(v\) through
grade six give \(0\ne R\in P_2,\ S\in P_5\),
by the same overflowing-degree comparison.
At raw \(s\)-active labels off the pair, use
\(w_i\ne0\) and the true square and marker to
obtain \(FR^2=QS\). If the paired label is
present, the equality there holds because
\(R=S=0\). Thus it holds at all eleven distinct
raw active labels in degree at most ten, and
is an exact polynomial identity. In the silent
case an active raw peer at the same label as
the silent axis uses its own \(U_i=0\) marker,
so does not cost a root.

The protected actual \(h=2bYA-bY^2\ne0\)
has \(h=sL(c),\ 0\ne L\in P_1\), by the real
\(hC^3\in W\) and these eleven labels.
As before \(h\) annihilates \(E_9\). The actual
product \(h\odot v\in W\) gives \(h\odot v=sH(c)\),
\(H\in P_4\), and hence \(L(c_i)v_i=H(c_i)\)
at every \(s\)-active row. The true square
then gives \(RH=LS\) in degree at most six:
use the ten or eleven off-pair labels, where
\(w\ne0\), and if needed \(R=S=0\) at the pair.
\(H\ne0\) since \(v\) is nonzero on at least
eight off-core raw active labels and \(L\) has
at most one root. Also \(h\odot d\in L_4=sP_3\):
\(E_7\) times the true grade-two \(d\) is in
\(E_9\), and \(L_4=\operatorname{Ann}(E_7)\).
This product row supported only at the one
\(U\) clock must be zero. In the paired case
it forces \(L(\lambda)=0\), since \(s\) and \(d\)
are nonzero on both peers.

## 4. Transfer of the exact scalar fits, including the genuine paired correction

The two polynomial identities of §3 are the
same as those of the
[variable-cubic fit](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md),
with one possible change in the raw masking.
Here are all its original-stage guards.

In the regular case \(L\mid H\) let \(P=H/L\).
A failed read \(v_i\ne P(c_i)\) at any
\(s\)-active raw row can occur only at
\(L(c_i)=R(c_i)=0\), by the two actual fits;
off the \(U\) pair there is no zero \(w_i\)
at an active raw row. If this failure is
away from the pair, the usual exact fit
\(FR=PQ\) and original marker force it to be
a fixed root of \(F\). It is masked if
nonzero by the same single linear \(B_0\);
if zero it is handled by the actual zero
mark, or already zero when \(P(0)=0\).
A silent raw axis is cleared by subtracting
its actual raw coefficient times the genuine
\(e_2\in F_2\).

At the paired label \(\lambda\), if \(P(\lambda)=0\)
there is no mismatch. Otherwise \(Q(\lambda)=0\)
by \(FR=PQ\) and \(R(\lambda)=0\).
If \(F(\lambda)=0\), its nonzero clock is a
fixed interior root, and the same factor
\(B_0=X-\lambda\) clears both peers.
If \(F(\lambda)\ne0\), the literal original
marker on those two raw rows is
\(F(\lambda)\mathbf1_{\mathrm{pair}}\in U\),
since \(Q(\lambda)=0\) and terminal is not
on the pair. Thus the whole mismatch is
cleared by **subtracting an actual \(F_2\)
vector** supported on the pair, not by
choosing one representative. Every later
clock mark of this subtraction remains in \(U\).
In every case there is at most one remaining
nonzero missed label, and it is fixed and
disjoint from the roots of \(P\), just as in
the degree bound for \(B_0\).

For a genuine pole \(L\nmid H\), \(L\) is affine
nonconstant and its root has \(H\ne0\). No pair
is then possible: its clock \(\lambda\) has
\(L(\lambda)=0\) and the actual read gives
\(H(\lambda)=0\). The sole silent axis is
cleared by \(e_2\) as above, and the actual
\(H(c)-L(C)v\) clears every other raw row.

Thus each original marked input has exactly
the scalar model and grade cap preserved in
§§1–2 of the variable fit, including any
zero clock retained by that proof. Choose the
first **living** nonzero receiver where the
corrected scalar \(G\) is nonzero; it exists
since all five interior sites and terminal are
living and \(\deg G\le4\) in nonconstant
cases. Earlier living nonzero labels with
\(G=0\), the anchored living origin, and all
raw rows clear the same strict predecessor
tests. All pure outputs through grade six
vanish at this living receiver. Therefore the
Hankel moment proof applies exactly as stated,
including the primitive with \(j=0\) only
when \(G(0)=0\), and the four forms I–IV
are the only remaining nonconstant cases.

For constant \(R\) the pole is impossible
by \(RH=LS\), and a pair is impossible by
\(R(\lambda)=0\). In the regular fit \(P\mid F\),
\(\deg P\le4\), with no head mismatch.
The true \(C(P(c)-v)\), after clearing the
silent axis, is available through grade five.
There is a first living nonzero \(x\) where
\(P(x)\ne0\). Its strict primitive gives
\(J[XP](x)=0\), violating the fixed omitted-factor
gate. This excludes the constant case directly
without the distinct-head conclusion used in
the separate coupled case.

## 5. The last four forms, using only original reads

In I, II and IV, the surviving polynomial
\(G\) is proportional to \((X-\eta)Z\),
\(Z\mid D\) a cubic; the first exact primitive
and the fixed 180-gate replay force
\(\eta\notin\{0,1\}\cup\Xi\), with no assumption
about whether it is an actual raw clock.
In I, \(H=LP\) with constant \(L\).
In II the sole visible missed linear factor
\(B_0\) is proportional to \(L\).
In IV \(G=H\) by construction.
So \(H\) is proportional to \(G\) in all three.
Now use the **original output-only marked row**
\[
                          q=bY Z(C).
\]
There is a nonzero read at original origin since
it is living and \(Z(0)\ne0\). At the latest actual
nonzero read \(i\), \(qA_i=0\) by strictness:
every raw row has zero \(q\) regardless of
its \(s\)-value or its clock. The index is
living, \(Y_i\ne0,\ Z(c_i)\ne0,\ H(c_i)\ne0\).
Since \(v_i=0\) there,
\((h\odot v)_i=s_i H(c_i)=0\) implies \(s_i=0\).
Every \(W\) row therefore vanishes there. By
the exact
[original reflected Fubini step](../erk12-nineteen-aligned-five-seven-cubic-reflected-row/README.md#2-original-strict-row-evaluation-and-its-true-grade-cap),
\(qA-b J[XZ(1-X)](Y)\in W\) at the actual
grade-five row cap. Consequently its \(i\)-read
gives \(J[XZ(1-X)](Y_i)=0\), since \(b_i\ne0\).
This is the same exact reflected cubic gate at
\(Y_i\in\Xi\cup\{1\},\ Z(c_i)\ne0\), contradiction.
No transposed ordinary tableau is used. Unlike
the coupled case, no subtraction of a raw
adjoint row is needed: \(q\) already has
purely living support.

In III, \(P/R\) is proportional to the fixed
linear factor \(Z=X-\zeta,\ \zeta\in\Xi\).
Apply the same
[exact two-primitive Cramer gate](../erk12-nineteen-aligned-five-seven-cubic-quadratic-common/README.md#1-the-first-honest-primitive-determines-the-common-factor-away-from-every-fixed-site)
to the chosen first living receiver, using the
actual inputs \(C^j(P(c)-v)\), \(j=1,2\),
with the core cleared. It ensures that \(R\)
has no root at **any** fixed Lobatto site,
including endpoints. Normalize \(w\) so that
\(w_i=Z(c_i)\) off the silent axis or pair on
all raw \(s\)-active rows. Indeed this fits
when \(R(c_i)\ne0\); at its other roots the
exact \(Q=F/Z\) (in this scale) and the original
marker fix the same read.

On an actual pair the clock \(\lambda\) is
a root of \(R\), hence nonfixed and \(Q(\lambda)\ne0\).
The literal marker there gives the exact
same value \(Z(\lambda)\) on both peers after
replacing \(w\) by \(w+u_0/Q(\lambda)\).
This is a permitted **\(U\) gauge**, not a
physical row change; it preserves \(v=wR\)
since \(R(\lambda)=0\), and it preserves
the true \(F_5=U+w\mathcal H(C)\) description,
because \(U\subset F_2\) is clock-invariant.
Here \(\mathcal H\) is the actual
four-dimensional polynomial hyperplane in
\(P_4\), not the whole comparison room.

For each \(f\in\mathcal H\cap XP_3\), the genuine
input \(Z(c)f(c)-w f(c)\), plus a subtraction of
its silent-axis read times \(e_2\) in the singleton
case, has grade at most five and is supported
on living rows, with scalar model \(Zf\).
The paired case requires no more correction
because both physical peers now match exactly.
At the first two living nonzero clocks \(x,y\)
with \(Z\ne0\), the only possible earlier
living receivers not in that pair are origin
or \(\zeta\), with numerical input zero.
Both \(x,y\) are distinct interior sites:
there are four such interior living sites with
\(Z\ne0\) before the terminal. Strictness and
actual grade-six honesty therefore give
\[
    J[Zf](x)=0,\qquad
    J[Zf](y)=A_{\mathrm{row}(y),\mathrm{row}(x)}
                 Z(x)f(x)
       \quad (f\in\mathcal H\cap XP_3).
\]
The anchored room has dimension at least three.
The
[exact three-functionals rank test](../erk12-nineteen-aligned-five-seven-cubic-quadratic-common/README.md#3-exact-finite-certificate)
on \(XP_3\) contradicts these two identities,
because the first primitive is nonzero and
its kernel would equal the room, forcing
dependence of the second primitive with the
first and evaluation at \(x\). Only genuine
grade-five inputs were used.

All exact arithmetic cited in this packet is
reused **with the same operands and guards**
from the listed primary packets. No new
finite algebra, numerical root filtering,
or native formalization is asserted.
