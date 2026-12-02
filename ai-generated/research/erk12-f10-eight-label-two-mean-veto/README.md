# An eight-label veto for the four-contact, two-mean F10 suffix

For the [actual F10 four-contact bank](../erk12-f10-four-contact-two-means),
no strict compensated nine-row reverse tail with **exactly eight
distinct noncontact clocks** has ordinary order 12. Thus, in that
topology, the remaining tails after the
[distinct case](../erk12-f10-nine-distinct-ideal-veto) have at most
seven noncontact labels. The result includes an extra retained-contact
slot or one repeated noncontact slot, both relative orders of an
origin repeat, arbitrary exterior clocks, and zero or signed raw or
pooled weights. It does not concern arbitrary 19-stage tableaux.

## 1. Precisely required actual equations

Use the convention of the F10 packet: the four folded-contact
ordinary weights may be collected on the actual forward contact rows.
Assume the scalar quadrature is exact through degree 11. Write its
four distinct contact labels in primal units as \(0,a,b,c\) and set
\(K_4(X)=X(X-a)(X-b)(X-c)\). Use reversed clock \(T=1-X\);
\(M\) is the strict raw transpose, \(C\) the diagonal matrix of
raw \(T\)-clocks, and \(\lambda\) their actual ordinary weights.
For a length-\(d\) word \(w\) in primitive and mark, \(W_w\) is its
true column from \(\lambda\), \(f_w\) its continuous model from 1,
and \(\delta_w=W_w-\lambda f_w(T)\).

Let \(U\) sum coordinates at each distinct noncontact clock,
and omit retained-contact raw coordinates in that sum only.
There are nine raw coordinates and eight groups. Thus
\(L=\ker U\) is either the retained-contact coordinate or one
antisymmetric same-clock line. Put \(N(T)=\prod_i(T-u_i)\)
over the eight noncontact clocks. Require the actual lower gates
\[
      K_4(1-u_i)(U\delta_w)_i=\frac{q_w(u_i)}{N'(u_i)},
      \qquad \deg q_w\le d-1,\quad d\le5.                    \tag{1}
\]
A mark multiplies a polynomial by \(T\); the interpolation is
unique. Assume the actual paired high test for each direction
\(h\) of a two-dimensional real space:
\[
 \eta_h^{\mathsf T}\delta_w=0,\qquad
 \eta_h^{\mathsf T} C^j\lambda
      =\int_0^1\ell_h(X)(1-X)^j\,dX\quad(0\le j\le5).        \tag{2}
\]
Here \(h\mapsto\eta_h,\ell_h\) are linear, \(\ell_h\) is cubic
or lower, and its evaluation at the four contacts is injective
on \(h\), with \(\ell_h(0)=0\). For F10, \(\ell_h\) interpolates
the two independent actual size-six primitive contact means.
The original rooted-tree necessity of (1) and (2), including
the paired degree-12 term, is proved in that packet. No
degree-12 scalar quadrature is assumed below.

There are at least three noncontact groups with nonzero net
mass. If there were at most two, the effective quadrature would
have at most six locations: five or fewer contradict their
squared nodal polynomial, and six requires the contact zero
to be live and contradicts \(X\) times the squares of the other
five factors. Both integrals are strictly positive and have
degree at most 11. In particular there are nonzero-clock live
groups for use below.

## 2. The high-test dimension gate and exact first primitive

If a covector kills \(L\), it is a grouped covector, with no
entry at a retained-contact raw row. If it kills grouped
cofactors \(\mathcal P_j\) for \(j=3\) or 4, its values have
the form \(K_4 p\), \(\deg p\le6-j\), at the eight groups.
This is the leading-cardinal rule
\(\sum_i p(u_i)q(u_i)/N'(u_i)=0\) when the product degree is
at most 6, followed by dimension of the annihilator.
For \(\deg p\le2\), the scalar rule and (2) say that
\(Q=K_4p-\ell_h\) is orthogonal to \(\mathcal P_5\). It has
a factor \(X\) and degree at most 6. Testing \(Q/X\) makes
\(\int_0^1 X(Q/X)^2=0\), so \(Q=0\), contradicting the
injective primitive values if \(h\ne0\).
If **both** high covectors descend as \(K_4\mathcal P_3\),
choose a nonzero \(h\) killing the one cubic coefficient,
then apply the preceding argument. If both equal a
\(K_4\mathcal P_2\) representation plus one atom at a
fixed clock, choose a nonzero \(h\) killing that atom
instead. These linear combinations are important: we
never apply the scalar rule to a product of degree 12.

The grade-one deviation \(D=M\lambda-C\lambda\) has
constant pooled cofactor. If nonzero in the groups, its
first five marks (zero through four) fill \(\mathcal P_4\).
There exists a nonzero \(h\) with \(\eta_h|_L=0\), since
\(L\) has dimension one. Its \(K_4\mathcal P_2\) form is
impossible. Thus \(D\in L\). If \(D\ne0\), both high
covectors kill \(L\). If the pooled grade-two space
contains a nonzero constant, its next three marks
span \(\mathcal P_3\), again impossible. This includes
every rank-two grade-two space, as it lies in
\(\mathcal P_1\).

It remains possible that the pooled grade-two space
is a line of one strictly affine polynomial \(q_2\).
Its marks give \(q_2\mathcal P_3\); any new through-five
cofactor outside it fills \(\mathcal P_4\), excluded.
If the root \(v\) of \(q_2\) is a noncontact group,
interpolate \((T-v)\eta_h/K_4\) as a cubic by the
cardinal rule with \(\mathcal P_3\). The cubic vanishes
at \(v\), so each descended \(\eta_h\) equals
\(K_4\mathcal P_2\) plus an atom at \(v\).
This is impossible by the preceding linear combination.
For an off-group root there can be a genuine simple pole:
it is **not** safe to apply the same degree argument.
The original chronological exclusion of that branch
is given in Section 5.

If all pooled grade-two deviations also vanish and \(D\) spans
\(L\), \(M D=\delta_{MM}-\delta_{MC}\) lies in \(L\), and
\(C L\subset L\). A strict quotient exists: \(M|_L=0\) by
nilpotence. In the equal-clock case the two original columns
are equal, with zero intermediate taps; retain the later
coordinate and sum the receiver rows through \(U\).
For a retained-contact coordinate simply delete its column.
The quotient then pays the first and second primitives exactly.
By strict causality its first live mass has clock zero, but
the first live mass at a nonzero clock cannot then pay the
second primitive \(MC\lambda=C^2\lambda/2\). This contradicts
the live groups just proved.

## 3. Grade-two onset with nonzero pooled grade-two cofactor

Suppose \(D=0\). The first live raw coordinate has \(T=0\),
and every positive-grade deviation vanishes at that literal
coordinate. Set \(\Delta=MC\lambda-C^2\lambda/2\ne0\), the
only grade-two direction by expansion of the four words.
Its nonzero follows by strict first and second primitives
on the original raw history. Let \(S\) be the span of raw
deviations through grade five.

If the first live zero is in the repeated group or is the
retained contact, \(U|_S\) is injective: every element of
\(S\) vanishes at that zero, where \(L\) has a nonzero entry.
If the pooled cofactor space is all of \(\mathcal P_4\),
the two high covectors, after discarding a possible atom
at that zero, have \(K_4\mathcal P_2\) values. Here the one raw origin can contribute
a single atom; choose a nonzero \(h\) cancelling it and
apply the degree-safe test in Section 2. Thus the pooled space has dimension at most four.

If the first live zero is a noncontact singleton, all pooled
cofactors have a factor \(T\). Here the nonzero grade-two
cofactor is a multiple of \(T\), and its marks fill
\(T\mathcal P_3\). If \(S\cap L\ne0\), both \(\eta_h\)
kill \(L\). Their grouped values then satisfy
\(T\eta_h/K_4\in\mathcal P_3\) by the leading-cardinal
rule; the values at the zero group leave a free atom,
and the polynomial has a factor \(T\). Thus each is a
\(K_4\mathcal P_2\) value plus an atom at \(T=0\),
which is impossible by the Section 2 atom argument.
Consequently \(U|_S\) is injective here as well.

In both cases, for nonzero \(q_2\) the exact cofactor
space is \(q_2\mathcal P_3\). Each true defect of grade
\(j\) is \(p(C)\Delta\), \(\deg p\le j-2\):
this follows by marking to grade five in (1), then
using the injectivity just earned. In particular
\(M C^i\Delta\), \(i=0,1,2\), are three true defects with
these relative polynomial shapes, not independent
hypotheses. Their nominal parts cancel identically.

At all nonzero \(\Delta\) coordinates normalize the first
nonzero rough clock \(Y=1\) and conjugate by the normalized
\(\Delta\). With \(r=\lambda/\Delta\) the required actual
equations are exactly (3) in the
[verified eight-slot determinants](../erk12-four-contact-eight-slot-high-label-veto):
\[
 \mathcal L(Yr)=Y^2r/2+1,\quad
 \mathcal L1=k(Y-1),\quad
 \mathcal L(Y^2r)=Y^3r/3+E,\quad
 \mathcal L(Y^3r)=Y^4r/4+F,\quad \mathcal L Y=H .
                                                               \tag{3}
\]
Here \(\deg E\le1,\ \deg F,\deg H\le2\).
The additional \(\mathcal L Y^2\) is a cubic or lower,
from the grade-five \(MC^2\Delta\). A zero-\(\Delta\) nonzero
clock is either the one possible root of an affine \(q_2\)
in the first case, or the single extra raw slot in the
singleton-origin case; there is at most one. It cannot provide
input before the forbidden early receiver: the three
\(MC^i\Delta\) equations vanish there and kill the taps on
at most three distinct earlier rough clocks by Vandermonde.
If one clock repeats, use its pooled normalized tap;
the two copies have the same \(r\) as proved next. Exact
\(MC\lambda\) then gives zero ordinary mass at that
nonzero sensor. The literal zero origin contributes nothing to the
features in (3).

The only possible repeated *nonzero rough* clock is the extra
noncontact copy in the singleton-origin case; that branch
has no additional sensor unless one copy itself has zero
\(\Delta\). If both copies are rough and the second copy
arrives before the fourth distinct rough clock, subtract the
two normalized receiver rows, padded to the later set of
histories. Their three reads on \(1,Y,Y^2\) agree at the
equal clock. The at most three earlier rough clock values
are distinct (only the later copy repeats); their Vandermonde
matrix forces identical effective normalized taps. The
\(Yr\) equation at that nonzero clock gives identical \(r\).
This is a genuine feature duplicate for these equations,
not an asserted fusion of the actual full tableau. Once
combined in donor reads, it cannot change any of the first
four distinct normalized histories.

Here (3) has exactly the hypotheses of the pinned proof:
there are at least six nonzero rough noncontact labels, and
apart from a possible rough reflected-zero copy there is no
earlier transmitting exception. For regular \(k\ne0,1/2\),
use its true third ratio, guarded by \(3ks+(1-2k)t\ne0\),
and the fourth determinant
\[
 \frac{ks Z^2(Z-1)(Z-s)(Z-t)^2}{4(3ks+(1-2k)t)} .
\]
It excludes the fourth distinct nonzero label. If the extra
raw origin is rough, use the pinned separate after-one,
after-two and after-three **actual** zero equations,
including the two undivided coefficients when the last
determinant vanishes at zero. An origin cannot be rough
before any nonzero-\(T\) history exists.

For \(k=0,1/2\) the same proof gives its \(r=-2/Y^p\)
propagation, \(p=2,1\) respectively, except the already
excluded early rough-zero cases. To carry the induction
over a late true sensor, if no rough zero has intervened,
\(C^p\lambda\) is a nonzero constant times \(\Delta\)
on every prior coordinate (up to the common clock
normalization), so the true \(MC^p\lambda\) read there
forces a zero ordinary weight. If rough zero has intervened,
use \(C^{p+1}\lambda=\mathrm{const}\,C\Delta\) on the history
instead. Both are genuine paid reads at the sensor. Thus the
pure propagation law survives all such rows. Multiply by one
extra \(T\) if a rough origin must be included; the resulting
group identity is
\[
  \lambda_i^{\rm pool} K_4(1-u_i) u_i^{p+e}
          =\mathrm{const}\,\frac{u_i^e q_2(u_i)}{N'(u_i)}
                 \qquad(e=0\text{ or }1).
\]
After multiplying by \(K_4(1-u_i)\) the numerator has
degree at most 6. Summing makes the scalar rule for
\(K_4(1-T)^2T^{p+e}\) zero. Its degree is at most 11
and its continuous integral is strictly positive.
This proves the nonzero pooled grade-two case.

## 4. Grade two confined to the lost line

If \(U\Delta=0\), then \(\Delta\) spans \(L\); the first live
zero is a noncontact singleton. All pooled defects have a
factor \(T\). They cannot span four dimensions: that would
give \(T\mathcal P_3\) and, because \(\eta_h\) kills \(L\),
the same rank-two contradiction with a single zero atom
as in Section 3. At least one pooled grade-three read is
nonzero: otherwise \(M\Delta\) and \(C\Delta\) lie in \(L\),
and the strict quotient argument would pay both primitives.
Thus the exact through-five pooled space is \(q_3\mathcal
P_2\), with \(q_3\) nonzero, \(T\mid q_3\), \(\deg q_3\le2\).
The grade-four ratios against any live primary \(q_3\) are
affine by marking to five; this does not require a maximal
degree for \(q_3\).

Normalize the first nonzero weighted raw clock to 1.
It lies on the lost line because \(MC\lambda\) sees only
zeros before then. Denote that first rough donor by \(A\).
Set \(g=MC^2\lambda-C^3\lambda/3\) and \(h=M\Delta\).
These generate all pooled grade-three deviations, since
the remaining possible direction is \(C\Delta\).
If \(Ug\ne0\), choose \(P=g\) and the literal relation is
\(h=k(g-\tfrac23\Delta)\) for a real \(k\), as is seen by
evaluating the difference at \(A\). Otherwise take \(P=h\)
and \(g=\tfrac23\Delta\). At \(A\) the actual reads are
\(\Delta_A=-\lambda_A/2,\ g_A=-\lambda_A/3,\ h_A=0\).
The two tested fourth covectors in the old one-anti table
are \(MC^3\lambda-C^4\lambda/4\) and \(MP\).

There is at most one additional \(q_3\) root besides zero.
If it is a noncontact singleton, that sensor has no original
defect through five, including \(M\Delta,MP,MCP\); the last
two have grades four and five. Before a paired mate, or for a
retained-contact rough donor with no mate, \(M\Delta=0\)
kills the tap on \(A\); the next two equations then kill
all earlier primary taps when there are at most two genuine
singletons. Exact \(MC\lambda\) gives zero mass there. After
a mate with nonzero pooled primary, these same three tests
kill all earlier input when there is at most one genuine
singleton: on the pair the first equation leaves equal
physical tap coefficients, and \(MP,MCP\) then eliminate
the pair and the singleton by their two distinct clock
values and nonzero primary coefficients. These are precisely
the earliest intervals in which the earlier one-anti table
has not already forced a contradiction. In particular such a
sensor is genuinely silent for the original reads, not a
retained virtual degree of freedom.

If the repeated clock has \(q_3(1)\ne0\) (or there is no
mate), the old one-anti table now applies verbatim:
contiguous mate, mate after one singleton, or first next
receiver after two singletons. The last receiver can be the
pooled mate at clock 1 or another singleton. It tests the
homogeneous originals against nonzero primary, and includes
the \(s=3/2\) branch with \(P=h\). This invocation uses only
the true relations displayed here, the affine fourth ratios,
and the indicated chronological feature lists. The pinned
exact replay reconstructs the determinants from those
original receipts without dividing by candidate ordinary mass.

It remains possible that the repeated clock itself is the
second root, \(q_3(1)=0\). There is then no extra singleton
sensor. At its mate \(B\) the pair has
\(h_B=0\) and \(g_B=-g_A\); since \(\Delta_A\ne0\),
\(M\Delta_B=0\) gives \(M_{BA}=0\). The pooled \(MP\) and
\(MCP\) values also vanish at 1, and their first-copy values
are zero, so both reads are zero at \(B\). With zero to two
earlier genuine singletons this annihilates every tap on
them (two marked primary equations, distinct labels).
If three have already occurred, the no-mate table excluded
the third before reaching \(B\). The true \(MC\lambda\)
equation at \(B\) now gives \(\lambda_B=-\lambda_A\).
The feature columns \(C^j\lambda\) for \(j\ge1\),
\(\Delta,g,h\) restrict to opposite values on the pair.
Their later reads therefore use just one summed effective
weighted tap at 1. Consequently the exact no-mate table
still excludes the third actual singleton. This argument
does not identify the literal full rows of \(A,B\).

There are enough nonzero participating groups for every
indicated next read. None of the chronology arguments
requires an interior or positive mesh.

## 5. Hidden grade one with an off-group affine root

This is the remaining \(D\ne0\) branch of Section 2. Every
noncontact group has nonzero pooled primary grade-two read,
and the exact through-five cofactor space is \(q_2\mathcal
P_3\). For each grade-three defect its ratio against that
primary is affine, since marking it twice must stay in
\(q_2\mathcal P_3\).

The first live raw coordinate cannot be a singleton origin:
all defects would vanish there, giving the forbidden group
root. Nor can it lie at a supported origin of \(D\), because
\(M\lambda=0\) at the first live coordinate. Hence the first
live coordinate is \(A\) on the lost line, at a nonzero
clock. Any preceding raw coordinate would be silent, with
an impossible vanishing primary on its group. Normalize
\(A\)'s clock to 1. Put
\[
 g=MC\lambda-C^2\lambda/2,\qquad h=MD,\qquad
 f=MC^2\lambda-C^3\lambda/3 .
\]
The pooled grade-two space is spanned by \(Ug,Uh\), since
\(C D\) still lies in \(L\). At \(A\),
\(D_A=-\lambda_A\), \(g_A=-\lambda_A/2\), \(h_A=0\).
Consequently \(P=g,\ h=k(g-D/2)\) if \(Ug\ne0\), or
\(P=h,\ g=D/2\) otherwise. Both \(f\) and \(MP\)
are actual grade-three tests, so their pooled ratios against
\(P\) are affine. No new actual-stage coincidence is assumed.

In the following table \(s,t\) are successive genuine
singletons and \(Z\) is the tested next receipt. A variable
such as \(a\) denotes a physical tap times the sending
ordinary weight. Each receiving determinant is in the
receiver's ordinary mass and its nonzero primary, with
neither divided out when testing the new row.

| Preceding chronology | Receiver | Exact determinant on the two affine receipts |
|---|---|---|
| Mate contiguous with \(A\); then \(s\) | \(t\) | \(-t(s-t)^2(t-1)/(3(s-2))\) |
| \(s\) before mate, regular | \(t\) | \(-s t(s-t)(t-1)^2/(3(2s-1))\) |
| \(s=2\) before mate | \(t\) | \(2t(t-2)(t-1)^2/9\) |
| Two singletons \(s,t\) before mate, or no mate, regular | \(Z\) | \(-sZ(s-Z)(t-Z)^2/(3(2s-t))\) |
| Same, \(s=2\) | \(Z\) | \(-2Z(t-Z)^2(Z-2)/(3(t-4))\) |

The guards are earned from the original taps as follows.
If the mate is contiguous, its tap paid by \(\lambda_A\)
is the net mass \(L_*\) at 1, by the actual pooled first
primitive. There \(Ug=L_*/2,\ Uh=-L_*\), so \(L_*\ne0\),
\(k=-2\), and on the literal pair \(g=\lambda/2+D\).
On its next singleton \(s\), \(Ug=s(2-s)\lambda_s/2\)
is live, guarding \(s\ne0,2\). Both actual ratios at 1
are \(4/3,-1\) for \(f,MP\), respectively.

If \(s\) sees \(A\) directly before any mate, its actual
total is \(s\lambda_s\), so \(g_s=s(2-s)\lambda_s/2\)
and \(h_s=-s\lambda_s\), forcing \(s\ne0,\lambda_s\ne0\).
For \(s\ne2\), \(k=2/(s-2)\); for \(s=2\) use \(P=h\).
If the mate follows this \(s\), its two weighted taps at
\(A,s\) are \(L_*(2s-1)/s,-L_*(s-1)/s\) in the
regular case, by the actual first primitive and \(h\)
relation. Its pooled \(g\) per net mass is
\(-(s-2)(2s-1)/(2s)\), guarding \(2s-1\ne0\) and
\(L_*\ne0\). In the exceptional case the actual first
two primitive totals give \(3L_*/2,-L_*/2\) and its
primary is \(-3L_*/2\), again guarding \(L_*\ne0\).
Use the affine ratios at \(1,s\) in those next receipts.

If there are instead two genuine singletons before a
mate (or the sole lost row is a contact), the second
singleton \(t\) has actual \(g_t/\lambda_t
=-t(s-2)(2s-t)/(2s)\) in the regular case.
In the exceptional case its actual \(h_t/\lambda_t
=t(t-4)/2\). These are identities after multiplying by
\(\lambda_t\), derived without dividing by \(\lambda_t\)
from the original first and second primitive equations
on \(A,s\) and the relation on \(h\). Thus they earn the
guard against \(t=0\), a dead mass, and the indicated
factor \(2s-t\) or \(t-4\). For the next receipt \(Z\)
use the affine form from \(s,t\) (not a presumed pure
value at clock 1). If this receipt is the mate after
exactly two singletons, use \(Z=1\) and its actual
**pooled** mass and primary. The first copy contributes
no incoming nonconstant history, so the same totals on
\(A,s,t\) are its true original group equations. All
other tested nonzero clocks are genuinely fresh. Strict
chronology of those taps is unchanged by the grouping.

A zero reflected clock at the tested last receipt does
not pass the zero factor in the table. Substitute the
clock 0 in the second original remainder (the \(MP\)
receipt). Its primary coefficient in the five rows is,
respectively,
\[
 -\frac{s(s-1)}{2(s-2)},\quad
 -\frac{s-1}{2(2s-1)},\quad
 -\frac16,\quad
 -\frac{t(s-t)}{2(2s-t)},\quad
 -\frac{t(t-2)}{2(t-4)}.
\]
Its mass coefficient is zero. Every listed coefficient
is nonzero by the previously earned guards. Thus neither
a zero-clock new donor nor the next nonzero fresh clock
can occur on the strictly affine hidden-first branch.
There are eight live primary groups, more than enough
for the corresponding test in each chronology. This
closes the remaining case without using a polynomial
rather than pole representation of its high covectors.

## Replay

Run from this directory with Python 3 and SymPy:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Set RK_RESEARCH_DIR to the canonical research directory
when replaying from scratch. The checker pins and cold
replays the exact original early determinants it invokes,
and independently checks the new grade identities,
degree-safe cardinal annihilators, duplicate and sensor
rank conditions, and opposite-pair coefficient reductions.
This is a mathematical proof with exact arithmetic checks,
not a native Lean proof or a computational fit.
