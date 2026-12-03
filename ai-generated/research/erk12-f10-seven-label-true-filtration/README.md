# The seven-label F10 tail has exactly one hidden early defect

For the actual [four-contact two-mean F10](../erk12-f10-four-contact-two-means)
architecture, assume an order-twelve compensated suffix with nine
raw rows and exactly seven distinct noncontact labels. Then the
first raw primitive is exact, the second defect is a **single true
same-clock hidden line**, and the first pooled defect necessarily
appears at grade three. The entire true grade-five defect span and
its rungs are stated below. This is a necessary reduction, not an
exclusion of seven labels or an improved general stage bound.

## Setup and auxiliary trace facts

Use \(M,C,\lambda,U,K_4,\ell_h,\eta_h\) as in the
[eight-label proof](../erk12-f10-eight-label-two-mean-veto):
strict raw reverse transpose, literal clock mark \(C\) at \(T=1-X\),
raw weights, group on noncontact labels, four literal folded
contacts, and two independent paired actual size-six contact
means. The scalar quadrature is exact through degree 11. The
[original forward weights](../erk12-f10-forward-output-forced)
may be arbitrary initially. Let \(L=\ker U\), now of dimension
two. The actual cofactor rule here is
\[
 K_4(1-u_i)(U\delta_w)_i=q_w(u_i)/N'(u_i),\qquad
 N(T)=\prod_{i=1}^{7}(T-u_i),\qquad
 \deg q_w\le |w|-2\quad(|w|\le5).
\]
The high covectors annihilate all true deviations \(\delta_w\)
and match the actual pure moments from \(\ell_h\) through
degree five. Set \(S_j=\operatorname{span}(\delta_w:|w|\le j)\).
Multiplication by \(C\) marks actual deviations, and \(M\)
maps a through-\(j\) deviation into \(S_{j+1}\): if its
continuous coefficient is \(aT^j\), subtract the actual defect
of \(aMC^j\lambda\) to center again. Write
\[
 D=M\lambda-C\lambda,\qquad
 \Delta=MC\lambda-C^2\lambda/2,\qquad
 g=MC^2\lambda-C^3\lambda/3,\qquad h=M\Delta.
\]
There are at least three nonzero pooled noncontact masses by
the degree-eleven nodal square argument of the eight-label
proof, which is unchanged in this topology.

We repeatedly use the following degree-safe high tests.
A grouped high covector annihilating cofactor \(\mathcal P_j\)
has the form \(K_4\mathcal P_{5-j}\), by leading interpolation
at the **seven** labels. If a nonzero direction has a
\(K_4\mathcal P_2\) high covector, positivity of
\(\int X ((K_4p-\ell_h)/X)^2\) contradicts the true primitive
contact values. When both high covectors descend, allowance
of one cubic coefficient or of one atom does not prevent
the contradiction: take a nonzero direction killing that
single extra coefficient. In particular, if the whole pooled
cofactor space is \(\mathcal P_3\), any nonzero direction
killing \(L\) is impossible. Thus the two high restrictions
span \(L^*\), and \(S_5\cap L=0\) in that case. When both
high covectors kill \(L\), a cofactor space
\((T-v)\mathcal P_2\) with \(v\) an actual group also fails:
interpolate \((T-v)\eta_h/K_4\) as a cubic on the groups.
The cubic vanishes at \(v\); one retains at most \(K_4\mathcal
P_2\) and one atom there. All of these arguments integrate
polynomials of degree at most 11, not 12.

We also use a strict quotient fact. If a one-dimensional
subspace of \(L\) is preserved by \(C,M\), the quotient admits
a strict chronological model: eliminate its earliest nonzero
coordinate and subtract its suitable multiple from the
remaining, later, same-clock coordinates. In these coordinates
\(C\) is still diagonal. Strictness holds because a column
in or after the pivot had zero entry at the pivot before
the subtraction, and an earlier column is modified only
later than its own index. The unmodified grouped masses
include a live nonzero clock. On any such strict trace exact
\(M\lambda=C\lambda\) and \(MC\lambda=C^2\lambda/2\) are
impossible together: the first live mass is at zero, but the
first live nonzero clock sees no earlier input \(C\lambda\).
Even the second pure equation alone is impossible in a strict
trace with any nonzero-clock live mass.

For the whole lost space use the section \(J\) taking the latest
physical representative in each noncontact group. It commutes
with the clock mark and \(UJ=1\). The matrix \(R=UMJ\) is
strict on the groups in order of those last representatives,
since no raw row in a group can receive from its own latest
representative, or from a later one. With
\(\bar\lambda=U\lambda,\lambda_L=\lambda-J\bar\lambda\) and
\(\bar C\) the grouped mark, for every \(j\ge0\) the true
pure primitive is
\[
 UM C^j\lambda
   =R\bar C^j\bar\lambda+(UM|_L)(C^j\lambda_L).             \tag{1}
\]
This is a decomposition of the original reads, not a fusion
of unequal raw histories. When \(UM|_L=0\), this is the
strict whole quotient.

## 1. No pooled defect of grade two

The grade-one cofactor is zero. A nonzero constant pooled
grade-two cofactor would fill \(\mathcal P_3\) by its first
four marks, so \(S_5\cap L=0\). This forces \(D=0\), and it
follows that the actual first live raw clock is zero, where
all deviations vanish. The nonzero pooled constant must
now be the cofactor of \(\Delta\). Consequently that first
raw origin is in one of the two lost slots (a retained contact
or a group with a repeat), not a singleton. By injectivity
on the true defect span, its exact relative shape is
\(\delta_w=p_w(C)\Delta\), \(\deg p_w\le |w|-2\).
This follows by marking to grade five if needed.

There are at least six nonzero rough noncontact labels,
since the constant pooled defect is live at all seven
groups. Normalize the first nonzero rough clock. The actual
ratios are exactly the five normalized equations (3) of the
[eight-label proof](../erk12-f10-eight-label-two-mean-veto):
\( \mathcal L(Yr)=Y^2r/2+1,\ \mathcal L1=k(Y-1)\),
and the next two pure primitives and the linear marked
defect with their affine/quadratic remainders. The actual
three tap tests \(\mathcal L1,\mathcal LY,\mathcal LY^2\)
are available from \(M C^j\Delta,\ j=0,1,2\). With at most
three distinct earlier rough clocks, they kill any extra
true sensor at a nonzero clock before the decisive early
gate. The degree-two pure primitive then forces that
sensor dead. With the same bound on distinct predecessors
they make a repeated rough receiver equal in effective taps
to its earlier one (padded by zeros). At a nonzero repeat
the first of the five equations then gives equal \(r\).
At a rough-zero repeat all tested \(Y^j r,\ j\ge1\), are
zero at both copies, even if the ordinary masses differ.
These are coincidences of the required original donor
features only.

For clarity, the two losses permit at most one nonzero
sensor or repeated nonzero clock once the first raw origin
is reserved, and at most two rough-zero copies (in an
origin triple). In the early rough-origin branches the
older history before the deciding read contains at most
three distinct rough clocks, including zero, so the
three-tap argument applies even if the other loss is there.
If a regular fourth nonzero clock occurs before any rough
zero, the standard normalized determinant excludes it.
If rough zero occurs first, the standard after-one,
after-two, after-three zero tests apply to its first copy
and the next fresh receiver. These tests and their true
denominators are the already pinned ones; the extra
copies cannot add a donor direction in those reads.

For \(k=0,1/2\) outside the excluded early-zero cases,
the exact propagated law is \(r=-2/Y^p\) for \(p=2,1\).
This uses the true first three distinct nonzero ratios
prior to any rough zero. The marked laws used to propagate
past that zero hold at every rough-zero copy regardless
of \(r\). A late nonzero sensor is dead by its exact pure
\(MC^p\lambda\) or \(MC^{p+1}\lambda\) read, just as in
the eight-label proof. Multiplying by an extra \(T\)
if needed, the actual ordinary rule must then integrate
\(K_4(1-T)^2 T^{p+e}\), \(e=0\) or \(1\), to zero:
the cardinal numerator \(K_4 T^e q_2\) has degree at
most 5, and thus its leading cardinal sum at seven
groups vanishes. The integral is strictly positive and
the degree at most 11. This proves \(US_2=0\).

## 2. The loss of one dimension cannot carry the first primitive

Suppose \(D\ne0\). If \(S_2\) has rank one, \(D\) spans it;
\(C D,M D,\Delta\) are all in \(S_2\). The invariant line
quotient contradicts its exact first two primitives.
Otherwise \(S_2=L\). Now \(UM|_L\) has rank at most one
because \(MD\) already has zero pool, and it is not zero
by the strict whole quotient. By the word transition it
has nonzero grade-three image.

The grade-three cofactor has degree at most one. Its first
three marks fill a three-dimensional principal space.
Any additional cofactor outside it would fill \(\mathcal
P_3\), which would forbid \(S_2=L\). Both high covectors
kill \(L\); a constant primary gives \(\mathcal P_2\)
and a cubic-coefficient contradiction, and an affine
root on a group gives the one-atom contradiction.
Thus the grade-three cofactor is a strictly affine
polynomial with off-group root. Choose its actual amplitude
\(P\) on the groups, live at **every** group.

By (1) the correction from \(L\) is a fixed multiple
of \(P\) in each pure primitive. In grades one and two
the grouped pure equations are exact; in grade three
the pure remainder is also a constant multiple of \(P\).
Thus the same strict \(R\) and three constants \(d_j\) obey
\[
 R\bar C^j\bar\lambda+d_jP
       =\bar C^{j+1}\bar\lambda/(j+1)
                    \qquad (j=0,1,2).                    \tag{2}
\]
Here \(d_1\ne0\) because the strict pure second equation
alone is impossible. The first group has \(P\ne0\), so
(2) implies its clock \(y\) and ordinary mass are nonzero.
Normalize its clock, amplitude and ratio to 1. At a second
distinct group \(s\) (in these units) all three earlier
marked input profiles are equal at the only donor.
Its single normalized weighted tap must equal
\[
             s r-1=(s^2r-1)/2=(s^3r-1)/3 .
\]
The undivided equalities imply \(s=1\); the group's
primary is nonzero, so this is an actual collision.
Therefore \(D=0\).

## 3. The first pooled defect cannot be postponed past grade three

The original \(\Delta\ne0\) since strict exact first and second
primitives are impossible. Suppose \(US_3=0\).
If \(S_3\) has rank one then \(C\Delta,M\Delta\) stay on
its line and the invariant quotient fails. Otherwise
\(S_3=L\). The first live raw zero has zero coordinate
in every deviation, so \(S_3=L\) implies it is a noncontact
singleton: a ghost or any repeated group would have some
vector of \(L\) nonzero there. Thus every pooled cofactor
has a factor \(T\). As \(M\Delta\) has zero pool, \(UM|_L\)
has rank at most one and is nonzero. The word transition
shows a nonzero grade-four group cofactor. Together
with its mark this gives a two-dimensional principal
space \(q_4\mathcal P_1\). A third direction would fill
\(T\mathcal P_2\), impossible because both high covectors
kill \(L\) and that space has the one-atom contradiction.
In particular all pure grade-four remainders have a
constant ratio to the primary: mark once to see this
even if \(q_4\) is not quadratic.

Again (1) gives three equations of form (2), now for
\(j=1,2,3\); the grade-four pure remainder is absorbed
as the last fixed amplitude. There is one literal zero
group and at most one further \(P=0\) group, because
\(T\mid q_4\) and \(\deg q_4\le2\). The zero group provides
no marked pure history. A nonzero \(P=0\) group before
a first rough nonzero group must have zero ordinary mass
by the \(j=1\) equation. At the first rough nonzero
group the second equation implies nonzero ordinary mass
since \(d_1\ne0\). A \(P=0\), nonzero-clock group between
it and the second rough group cannot transmit either:
its three pure equations on the one earlier live marked
donor would require simultaneously \(s/y=3/2\) and
\(s/y=4/3\) if its mass were nonzero. Thus the two first
genuine rough nonzero groups obey the one-donor test,
this time
\[
             (s^2r-1)/2=(s^3r-1)/3=(s^4r-1)/4.
\]
Again \(s=1\), impossible. There are enough genuine
rough groups since only the two specified roots can
be absent.

## 4. Surviving actual profiles

It follows that \(D=0, U\Delta=0\) and \(US_3\ne0\).
The first nonzero grade-three cofactor has degree at most
one and generates \(q_3\mathcal P_2\) by marks. An extra
direction would give all of \(\mathcal P_3\), contrary to
\(\Delta\in S_5\cap L\). If \(S_5\cap L=L\), the first raw
live zero would be a noncontact singleton and \(T\mid q_3\).
The resulting \(T\mathcal P_2\) with both high covectors
killing \(L\) is impossible by the one-atom argument.
Consequently \(S_5\cap L=\mathbb R\Delta\).
In particular \(C\Delta\) is proportional to \(\Delta\);
the true defect is supported on a single raw clock.
And \(U M\Delta\ne0\): otherwise \(M\Delta\) is on the
same invariant line and exact two-primitive quotient
gives the same contradiction.

Use the **actual** \(h=M\Delta\) as primary. Any through-five
deviation of grade \(j\ge3\) is
\(p(C)h+c\Delta,\ \deg p\le j-3\), by the principal
cofactor and the hidden line, marking to five as necessary.
Thus \(S_5=\operatorname{span}(\Delta,h,Ch,C^2h)\)
with actual rank four. The first nonzero raw weighted
clock lies on the support of \(\Delta\), by the original
second primitive. Normalize that clock to 1. At that
actual row
\(\Delta=-\lambda/2,\ g=-\lambda/3,\ h=0\), which
gives \(g=\alpha h+\tfrac23\Delta\) on all nine rows
for some real \(\alpha\), including \(\alpha=0\).
No repeated physical row is assumed away in this
remaining case.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

With Python 3 and SymPy, set RK_RESEARCH_DIR to the
canonical research directory if replaying outside the
repository. The checker pins and replays the original
rough-origin determinants, verifies the two new undivided
pure identities, and exactly checks the latest-section
and power-decomposition algebra for all ordered
two-loss types. The proof is a necessary actual order
condition reduction, not a Lean certificate.
