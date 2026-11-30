# The larger noninvariant pure room cannot occur with two ERK12 zero weights

**Result.** No strict real ordinary order-twelve tableau at width
eighteen has exactly two zero output weights, \(f_6=7\),
noninvariant \(W=\operatorname{Ann}(E_6)\), and
\(\dim(F_5\cap\ker B)=2\). The proof retains unequal and equal
actual clock peers and does not assert ordinary rooted order
for a living reverse tableau. With the previously proved
\(f_6=6\) closures, the [one-axis exit](../erk12-eighteen-two-internal-regular-complete/README.md),
the [origin exit](../erk12-eighteen-origin-two-ghost-exit/README.md),
and the [invariant-backward exclusion](../erk12-eighteen-invariant-backward-lagged-exit/README.md),
this exhausts exactly two zero weights. Three or more zero
weights remain separate.

Use grade = rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\) and \(G=\ker B\).
The [placement theorem](../erk12-eighteen-two-ghost-placement/README.md)
and [small-spread theorem](../erk12-eighteen-two-internal-regular-complete/README.md#4-the-larger-grade-five-ghost-room-has-only-the-small-clock-spread)
give both ghost axes internal and genuine in \(F_5\), and
\[
 \begin{gathered}
 bA=bY,\quad c_{18}=1,\quad
 h=2bYA-bY^2,\quad L_j=hP_{j-2}(c)\ (2\le j\le5),\\
 W=L_5=hP_3(c),\quad \dim W=4,\quad f_5=5,\quad f_6=7.
 \end{gathered}
\]
Both \(b,h\) vanish at each physical ghost and \(h_{18}=0\).
Here \(P_j\) is the scalar polynomial room through degree \(j\).
On living rows put \(w_i=h_i/b_i\). The actual pure grade-five
and grade-six banks have the form
\[
 U=F_5+CF_5=G+uP_3(c),\quad F_5=G+uP_2(c),\quad
 u=wp(c),\quad 0\ne p\in P_1,\quad
 F_6=U+\mathbb R\eta .
\]
In \(u\) the actual ghost reads can and will be zero. This is a
genuine grade-five gauge using \(G\subset F_5\). The living
quartic rank is two but is not needed below. All these rooms
are true numerical spaces and \(E_6=P_6(c)\oplus F_6\) by the
anchored separation. Put \(E_6^0=P_6(c)\oplus U\), of rank 13.
If \(N\) is the number of distinct living active \(h\)-labels,
noninvariance forces \(N\ge5\). Thus no nonzero element of
\(W=hP_3\) can be supported at just one numerical clock.

## 1. The small clock spread would contain an invariant forward intermediate

Suppose \(N\le10\). The true \(hC^j1=0\) for \(j\le9\)
kill the first pools at every label by Vandermonde.
Therefore every label needs at least two nonzero physical
\(h\)-reads, and, since the actual terminal is a living
\(h\)-silent row, \(2N\le15\). Hence \(N\le7\).
The genuine \(h C^i\) through \(i=3\) pair against the
genuine grade-six \(uC^j\) through \(j=3\).
These give moments through degree six of \(h_i u_i\);
Vandermonde now kills those pools separately as well.
In particular each localized \(h\) row annihilates
\(P_6(c)\), \(G\), and \(uP_3(c)\), hence \(E_6^0\).
Their span has rank \(N\) but \(\operatorname{Ann}(E_6^0)\)
has rank five. Thus \(N=5\), these rows span that whole
annihilator, and \(E_6^0\) is clock invariant.

Localize the actual \(u\) at each numerical clock within
\(E_6^0\). Its physical-origin read is zero, and its ordinary
moments through degree five are all zero, using the just
proved first \(h\) pools and \(u_i=p(c_i)h_i/b_i\).
Thus its actual grade-six scalar model is zero by anchored
separation. These disjoint nonzero living localizations belong
to \(U=E_6^0\cap F_6\); at most four can be independent modulo
\(G\). Since \(p\) can vanish at at most one of the five
\(h\)-labels, there are exactly four effective \(u\)-labels:
\(p\) has a genuine affine root on the head. Now \(uP_3(c)\)
is precisely the sum of these four localized lines, and
\(U\) is \(C\)-invariant.

This is impossible by a small-target version of the forward
outgoing Hermite argument:

**Invariant intermediate lemma.** If a genuine strict tableau
has scalar/rooted payment through \(n+1\), and the genuine
pure bank has an invariant intermediate
\[
                      F_{n-1}\subset V\subset F_n ,
\]
then \(f_n-f_{n-1}\ge\lfloor n/2\rfloor\).
In fact take \(Z=F_n+AV\). It contains \(V\), \(AV\), and
the ordinary scalar primitive defects for every input degree
through \(2\lfloor n/2\rfloor-1\), since their actual output
grade is at most \(n\). The usual \(\lfloor n/2\rfloor\)
weighted/ordinary physical detectors apply with base
\(\mathbf1\): every nonzero scalar label of nonzero ordinary
pool fails to match this base from \(V\), since true
fiber projections of \(V\) are still pure and are killed by
the ordinary output. There are at least that many such labels
from the fixed \(X\,dX\) Gram. Apply the
[general outgoing nodal gain](../../lean/RKCert/NodalHermiteRank.lean)
with this particular target \(Z\), or the strict prefix-lift
proof in the [lagged backward packet](../erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality)
with base \(\mathbf1\). It gives
\(\dim Z-\dim V\ge\lfloor n/2\rfloor\).
But the map \(V\to Z/F_n,\ v\mapsto Av+F_n\) kills \(F_{n-1}\);
so \(\dim Z-\dim V\le f_n-f_{n-1}\).
This proves the lemma without invariance of \(F_n\) itself.

In this chart \(F_5\subset U\subset F_6\), and the increase
\(f_6-f_5=2\) cannot pay the required three dimensions.
Thus the only remaining case has \(N\ge11\).

## 2. The true extra pure can be taken zero at all physical rows through 12

There are at least ten distinct effective \(u\)-labels. First,
if the last physical ghost \(g\) is at least 13, then the
genuine \(Ae_g\in F_6\) is outside \(U\). Otherwise its
\(uP_3\) coefficient would have to vanish at at least five
distinct \(u\)-labels preceding this ghost, by strictness
and the count of only \(18-g\) slots after it. Its entire
living read would vanish; its raw read would also vanish
since there are no later ghosts. The whole zero-weight
column could then be removed, contrary to the width floor.
Thus we can choose \(\eta=Ae_g\) with support strictly after
\(g\).

In the other case, all physical 13–18 are living. We establish
a true extra pure localized at a single clock and supported
in those late rows. The actual \(E_6\) is exactly
\(\operatorname{Ann}(hP_3)\) where, for this expression, the
annihilator denotes columns killed by the four rows.
If an exterior row \(i\) in physical 13–17 is \(h\)-silent,
its literal axis lies in \(E_6\). If two exterior rows \(i,j\)
share one clock and are \(h\)-active, the column
\(e_i/h_i-e_j/h_j\) lies in \(E_6\). For actual inputs at grade
six, the ordinary marked and tall moments give the genuine
identity
\[
                   bA^k v=bY^k v/k! \qquad (0\le k\le5).
\]
In the \(h\)-silent case at a nonendpoint clock, the two
top reads for \(k=4,5\) are nonzero. At a repeated
nonendpoint clock with different \(w_i,w_j\), they are both
nonzero as well, since \(b_i/h_i-b_j/h_j\ne0\).
Both possibilities contradict the
[physical budget-five penultimate gate](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
on a true grade-six vector supported from physical 13.

The last five exterior rows also cannot all be \(h\)-active
at distinct clocks. Apply the [Newton-tail test](../erk12-eighteen-two-ghost-f6six-aligned-r3-minimum-complete/README.md#3-a-late-clock-one-marker-is-forced),
in its all-active distinct subcase, here with numerical
\(W=hP_3\) and no \(\rho\)-compensation. For precision,
the connected parts of that test are as follows.

* The first four actual normalized reverse rows after the
  literal terminal are distinct and active, so its three
  pivot nonvanishing proofs apply. Only the positive
  scalar powers \(y^j,\ 1\le j\le4\), and \(y^j(h/b)\),
  \(0\le j\le2\), are used in the principal normalized
  reverse, \(y=1-c\). The raw ghost input rows carry
  \(b=h=0\), and the omitted terminal has \(y=h=0\).
  Thus no omitted input changes the paid reverse
  identities of the placement theorem.
* The leading exterior Newton row on physical 13–17 is
  a true \(E_6\) vector without any extra terminal lift:
  the actual \(hP_3\) moments are zero.
  The succeeding Newton exterior transitions use only
  the genuine \(hP_{3-j}\) tests on \(E_{6+j}\) and actual
  strict support. These are paid here by \(L_{5-j}\).
  Its first shift may leave a terminal component if the
  exterior part vanishes. The four marked \(\beta=bY\)
  moments explicitly handle that case in the cited test;
  no accidental absence of the terminal component is
  required. The nonzero trailing pivots then give a
  genuine top-five path.
* The actual penultimate and geometric tests kill the
  four- and three-fold taps on that Newton vector. The
  remaining reverse identity is
  \(M[y(h/b+t y)]=y^2(h/b+t y)/3\) with \(t=Y_{17}\ne0\),
  because the first three actual reverse rows calibrate
  \(h/b=-t y\). Strictness propagates this equality on
  all nonzero \(y\), even at any later \(h\)-silent rows.
  This contradicts \(hY=0\) and \(bY^2=1/3\).

Consequently either some exterior \(h\)-silent row has
clock one, two active exterior rows repeat clock one,
or two active exterior peers have equal \(w\) at a
nonendpoint clock. In the first case take the ordinary
\(b\)-balanced contrast of its literal axis with \(e_{18}\).
In the second use the \(h\)-balanced pair column above
and subtract its \(b\)-read times \(e_{18}/b_{18}\).
In the third that pair column is already \(b\)-balanced.
All these are nonzero true grade-six columns supported
at a single numerical clock, with origin read zero and
all ordinary scalar moments zero. They are genuinely
pure by separation. None lies in \(U\), as localizing a
nonzero living \(uP_3\) to one clock would leave at least
nine other active labels forcing its polynomial zero.
We may therefore take this actual late vector as \(\eta\).

## 3. The fixed degree-six forward comparison, with no early extra read

The literal terminal \(e_{18}\) belongs to \(E_6\) by
\(W=hP_3\), and is living. Its grade-six scalar model is
\(\beta XD\), where
\[
   \beta=42 b_{18}\ne0,\qquad
   D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
This follows from the literal origin anchor and the five
tests \(Y P_4\) on its actual moments, giving the fixed
\(X(1-X)\) orthogonal line; the ordinary mass normalizes
\(\int XD=1/42\). No vanishing of \(\eta\) at terminal
has been inferred. The genuine relation is
\[
         XD(c)=T+g_0+uQ(c),\quad
         T=(e_{18}+\alpha\eta)/\beta,\quad
         g_0\in G,\quad \deg Q\le3 .
\]
In either construction of \(\eta\), \(T\) has no physical
read through 12. If \(Q=0\) in the late-ghost case, all
living clocks through \(g\) are in the six roots
\(0,Z(D)\), and at most \(17-g\le4\) additional
\(h\)-labels can occur before the silent terminal.
This gives \(N\le10\). If \(\eta\) was the single-clock
pure, the equation confines all living clocks to the
same six roots, the clock of \(\eta\), and clock one.
This gives \(N\le8\). Both contradict \(N\ge11\).

Suppose \(Q\ne0\). Through physical 12 there are at
least ten living rows including the actual origin.
The raw predecessors are independently clearable
by \(G\subset F_5\) and \(XD(c_i)=u_i Q(c_i)\)
at every early living row. At each early clock
the actual \(E_6\) reads only \(1,u\): the extra
coordinate \(\eta\) is zero. Thus three early living
rows at a common clock, or a pair with the same
\(u\), would give a localized row in \(W\), impossible.
The first 12 seats consequently give at least nine
effective nonorigin reveals in the actual numerical
per-clock coefficient detector of the
[rank-three fixed cuts](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#1-actual-prefix-detectors-and-the-grade-shift).
At zero there is at most one numerical head condition
after the anchored origin. At a foreign noncommon
label there is just the ordinary numerator condition.
No physical row used in those cuts is moved or merged.

Use genuine grade-five input \(f(c)+u v(c)+g\),
where \(f(0)=0,\deg f\le5,\ v\in P_2,\ g\in G\).
The true advance in grade six has model \(Jf\),
head coefficient in \(P_3\), and no \(\eta\) read
at any row being tested. The two numerator formulas
of the rank-three fixed comparison are unchanged.
Write \(t\le3\) for the number of common nonzero
model roots of \(D,Q\). At every early shared model
root \(\gamma\), test the genuine input
\[
            \frac{XD}{X-\gamma}(c)
               -u\,\frac{Q}{X-\gamma}(c)
\]
with both raw ghost coordinates removed. Its numerical
reads away from \(\gamma\) in the early cut are zero.
The first effective \(u\) at \(\gamma\) cannot be zero,
as otherwise the strict numerical advance at the first
peer would force the known nonzero diagonal primitive
\(J[XD/(X-\gamma)](\gamma)\) to vanish. If the first peer
kills the displayed localized input and there is a
second peer within physical 12, the actual numerical
advance is zero at both. The two distinct \(u\) values
then force the same primitive to vanish at \(\gamma\).

The remaining possibility is a single early peer
that kills the localized input, with no second peer
before 13. Then the **entire actual early input** is
zero, hence so is its strict advance at every early
row. Let \(\Pi_+\) be the genuine output numerator
of the fixed comparison, of degree at most \(8-t\).
Each early noncommon effective reveal forces one
distinct zero of \(\Pi_+\); two peers at a common root
also force its numerator zero there, and one peer
can lose at most that one zero. Thus \(\Pi_+\) has
at least \(9-t\) distinct zeros, so is identically zero.
This forces its model \(J[XD/(X-\gamma)]\) to vanish
at all noncommon roots of \(D\), by either numerator
formula and coprimeness of the reduced numerator pair.
There are at least two such roots, and **every**
fixed integral column entry there is nonzero, by the
replay in the preceding rank-three packet. Contradiction.

This pays all first common-root ties, including a
possible peer delayed beyond the raw physical cut.
The measured cuts 5 and 6 of the
[fixed central rank-three proof](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#2-the-fixed-central-proof-also-works-for-three-common-roots)
now apply without change. Only their actual output
conditions through reveal 7 are used, all before
physical 13; the extra pure and the terminal marker
are therefore never silently removed from a later
true primitive. This gives the final contradiction.

The portable module LateSpill.lean checks the protected
rank and support arithmetic and the numerator root
count. The fixed integral replay is in the reused
rank-three packet; the full rooted argument here is
written, not a new native tableau theorem.
