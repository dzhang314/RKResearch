# Three internal zeros at \(f_6=6\): minimum backward rank and a raw plane

**Result.** A strict real eighteen-stage ordinary order-twelve
tableau with exactly three **internal** zero weights,
\(f_5=5,\ f_6=6,\ k=\dim(F_5\cap\ker B)=2\),
one-escape length \(r=3\), and minimum backward rank four
does not exist. Together with the
[raw-origin minimum](../erk12-eighteen-three-zero-f6six-origin-minimum/README.md)
and the [literal/full-backward theorem](../erk12-eighteen-three-zero-f6six-pure-core/README.md),
this closes aligned \(r=3,k=2\) at exactly three zeros.
The \(r=2\) and \(k=1\) cases are distinct.

Use grade equal to rooted size minus one, \(Y=I-C\),
\(G=\ker\operatorname{diag}(b)\), and the true numerical banks.
The [three-zero pure-core theorem](../erk12-eighteen-three-zero-f6six-pure-core/README.md)
gives the invariant actual plane \(K=F_5\cap G=F_6\cap G\)
and
\[
         F_5=K+wP_2,\qquad F_6=K+wP_3,\qquad
         E_6=P_6(c)\oplus F_6 .
\]
The extension from \(F_5\) to \(F_6\) is noninvariant.
The maximum forward core is \(K\) in this head rank.
Choose a \(C\)-invariant complement to \(K\) within
the three actual raw coordinates. It is one eigenline
at a single raw clock, say \(\theta\).
Gauge the actual raw part of \(w\) to lie in that complement.
There are at least five effective head labels in all:
with at most four, \(K+wP_3\) would be invariant.
In particular no true grade-six pure with a nonzero
living read can be supported numerically on just one
clock, since its head coefficient through degree three
would vanish at at least four other effective labels
after taking the local quotients by \(K\).
The living head still uses at least four labels because
its true living grade-six rank is four.

## 1. The actual backward room and late local constraints

The true minimum backward rank gives \(bA=bY\),
\(c_{18}=1,\ b_{18}\ne0,\ (bA)_{17}\ne0\), and
\(L_j=hP_{j-2}\) through grade five, \(h=2bYA-bY^2\).
Put \(H=hP_3\) and \(W=\operatorname{Ann}(E_6)\)
of rank five. If literal \(e_{18}\in E_6\), the
rank-three pure-core literal-terminal proof already
applies, independent of whether backward rank is full.
Thus \(W=H+\mathbb R\rho\) with \(\rho_{18}\ne0\).
By the lagged backward theorem \(H\) is noninvariant,
so \(h\) has at least five distinct effective labels.
No nonzero row of \(H\) is supported at one clock.
The raw restrictions of all \(W\) rows kill \(K\)
and are thus supported only at \(\theta\), in its
one-dimensional raw annihilator.

The first three true \(C\)-marks of \(d=Ac-c^2/2\)
belong to \(F_5\). Successive polynomial comparison
on at least five overall effective head labels gives
\(d\in K\). Thus physical 2 is necessarily a ghost,
since \(d_2=-c_2^2/2\ne0\) by origin nonduplication.
The genuine \(h\odot d\) row annihilates \(E_6\)
by its grade \(2+2+6\). It has terminal read zero,
so lies in \(H\). Its coefficient in \(hP_3\)
vanishes at the at least four living active \(h\)-labels
(all but at most one raw label), since \(d\) is raw.
Hence \(h\odot d=0\), and physical 2 is \(h\)-silent.

Put \(\lambda=Bw\). The true \(\lambda P_2\subset W\).
If it is entirely in \(H\), two successive comparisons
give \(\lambda=hR_1,\deg R_1\le1\).
Otherwise \(\lambda_{18}\ne0\), and \(H\) is exactly
the terminal-zero part of \(W\). It follows that
\(\lambda(C-I)=hR_2,\deg R_2\le2\),
using its next true shift and comparing degree at most
four on at least five \(h\)-labels. Thus at any common
nonendpoint clock the living \(w\) is proportional to
\(h/b\) on active peers with a common scalar factor.
No local dependence among nonterminal physical living
\((1,w)\)-features is possible: it would lie in \(W\)
with terminal zero, hence be a localized row in \(H\).
In particular at most two such living rows share a
clock and their \(w\)-amplitudes are distinct.

In the physical exterior 13–17, any \(h\)-silent living
row at a nonendpoint gives a genuine grade-six column
by compensating its axis at terminal using \(\rho\).
Its ordinary fourth and fifth taps are both nonzero
by \(bA^j=bY^j/j!\) on true \(E_6\), contrary to
the budget-five penultimate test. Likewise for two
\(h\)-active peers at a repeated nonendpoint: the
\(h\)-balanced pair compensated by \(\rho\) gives both
nonzero taps whenever their ratios \(b_i/h_i\)
are different. They are different if both rows
are living (by the just proved \(w\)-comparison),
or if exactly one of the two rows is raw.
The terminal compensation does not change these
positive taps. Thus all late nonendpoint **living**
clocks are distinct, and an active raw/living
repeat is also impossible away from 1.

## 2. An actual late scalar marker, with one possible same-clock quotient

If there is an \(h\)-silent raw at physical 13 or
later, take the latest such \(g\). If \(\rho_g\ne0\),
the true compensated axis
\(e_g-(\rho_g/\rho_{18})e_{18}\in E_6\)
has nonzero \(b\)-read and has all its scalar
moments supported at clock one (the raw weight
is zero even if its clock is not one).
It is thus a genuine late marker for a nonzero
multiple of the fixed grade-six scalar model \(XD\).
If \(\rho_g=0\), its axis is in \(E_6\), and
is pure by the ordinary moments and original
anchor. Thus it is in \(K\subset F_5\).
The actual \(Ae_g\in F_6\) has at most five
later physical reads. Its genuine ordinary
moments through degree five kill all separate
nonzero-weight pools. Late living clocks other
than one are distinct by section 1; hence
only living clock-one reads can survive.
There is at most one later raw, if any,
and it is \(h\)-active, since physical 2
was already a different silent raw. If
that raw is not at clock one the paid \(hY\)
read kills its coordinate. Otherwise the
whole remaining column is already localized
at clock one. In either case a nonzero
living read would be a localized pure,
which was excluded above. Any remaining
pure supported at the sole later active
raw axis is killed by \(h\).
Consequently \(Ae_g=0\), giving an
order-preserving deletion contrary to the
width floor. Thus the silent-late-raw
case gives the desired marker or is
impossible.

In the other case every late exterior
is either \(h\)-active or living and
\(h\)-silent. A silent living axis at
clock one, or a repeated active endpoint
with at least one living peer, gives
a true compensated scalar marker
by the same terminal \(\rho\)-read.
Indeed the supported vector is
localized at clock one and has a
nonzero living read, so it is not
pure. The all-active distinct
possibility is impossible by the
[compensated Newton test](../erk12-eighteen-two-ghost-f6six-aligned-r3-minimum-complete/README.md#3-a-late-clock-one-marker-is-forced).
Use its actual initial terminal
\(\rho\)-compensation and leak handling;
for global pivots use the
[unnormalized proof](../erk12-eighteen-paid-h-tail/README.md#1-unnormalized-physical-reverse-pivots),
which permits an active raw exterior.
The first reverse exterior is live
with nonzero \((bA)_{17}\), so the
same nonzero initial \(h\) calibration
is valid. All later projected \(hP\)
reads and ordinary \(bY\)-taps are
the actual paid ones. Thus this
test uses no inverse on a raw weight.

The only possible remaining repetition
is two active raw peers at their
single raw clock \(\theta\) at
physical \(g_1<g_2\), \(g_1\ge13\).
The third raw is physical 2.
Their true \(s=e_{g_1}/h_{g_1}
-e_{g_2}/h_{g_2}\) belongs to
\(K\) by the raw kernel condition.
As the actual \(As\in F_6\)
is supported after \(g_1\), the same
ordinary pooled moments as above
leave only endpoint living reads
and possibly the one raw \(g_2\).
The true \(hY\) read kills this
raw if its clock is not one.
Thus, as before, \(As=0\) by
absence of any localized pure
living read and the one active
raw-coordinate test.

Apply the strict
[paid-word quotient by this actual pure](../erk12-eighteen-paid-h-tail/README.md#3-what-exactly-passes-to-a-late-same-clock-quotient)
to the two raw peers. The exact
annihilator is still a rank-five
\(H+\mathbb R\rho\) with the same
terminal read guard on \(\rho\):
the original annihilator kills
\(s\), the quotient drops one
pure direction in \(E_6\), and
all original paid rows descend.
Use the transported constant
column in the reverse pivot
moments; the merged raw coordinate
of that column need not equal one.
The strict six-row suffix in the
quotient begins at **old physical 12**.
It contains only one raw, which
is active at the old raw clock.
Apply the same late penultimate
and compensated Newton tests
there. No raw pair remains,
so one obtains a genuine
clock-one marker with nonzero
living read. Lift it through the
merged coordinates retaining the
true support in the original
physical suffix. The scalar
moments and origin anchor are
unchanged and the raw lifts, if
present, have zero weight.
This gives a true original
late marker \(T\); the original
tableau is used for every
subsequent forward test.

Normalize every obtained marker
to scalar model \(XD\) by the
ordinary grade-six \(Y P_4\)
tests and origin anchor,
where \(D\) is the fixed
Lobatto factor. The relation is
\[
                        XD(c)=T+g+wQ(c),\quad g\in K,\quad\deg Q\le3.
\]
In every case its living support
is only at clock one; in all
cases it is genuinely zero on
the early prefix used below.
No assumption on \(AT\) is needed.

## 3. The original early rank and both numerator cases

If \(Q=0\), all living clocks belong
to \(0,Z(D),1\).
All seven labels score: the clock-one
ordinary pool equals \(bT=\int XD=1/42\),
and at most six scored labels including
one would fail the positive \(1-X\)
times squared-hull test.
If the living head uses all seven
labels, its first moments through
degree eight make each first pool
zero. In particular two nonzero
head peers must occur at zero,
in addition to actual living origin
with \(w_1=0\). This is an impossible
three-row dependence in the
terminal-zero \(H\).
If the living head uses at most six
labels, the actual \(bwP_8,bw^2P_5\)
give zero first and square pools
separately. Every active head clock
then needs at least three living
peers to score: with just two,
the two nonzero amplitudes would be
equal and their pooled weight zero.
There are at most two nonterminal
living peers at any clock, so no
head could be active away from 1.
This contradicts at least four
living head labels. Thus \(Q\ne0\).

If the late marker begins at
physical 13 or later, use the
original prefix through 12.
If any raw is later, the prefix
has at least ten living rows
including origin, hence at least
nine effective reveals: no local
condition on living \((1,w)\)
is linearly dependent (or it
would give a localized row in
the terminal-zero \(H\)).
The original origin constant
accounts for one anchor at zero.

If all three raws are early,
there are nine living rows with
one origin anchor. The raw
quotient by \(K\) adds one
effective condition at \(\theta\).
Indeed the nonzero actual raw
functional whose kernel is \(K\)
is supported at \(\theta\).
If it were zero on \((1,w)\)
or a linear consequence of the
living reads at that clock,
subtract those living reads
to form a nonzero localized
row killing the actual \(P_6\),
head and \(K\), hence all
\(E_6\). It is terminal-zero,
so belongs to \(H\), impossible.
At numerical zero include the
actual constant origin read
in this same span test. Thus
the raw condition really is
an additional reveal after
anchoring, yielding nine.
This uses \(K\) as an invariant
mask, not the unavailable
third literal raw axis.

If \(T\) came from the same-clock
quotient, use the **original**
prefix through physical 11 before
the old-12 support. Only raw
stage 2 is there; the ten
living rows similarly give nine
effective reveals after the
origin anchor.

Now the
[delayed true local-core forward comparison](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks)
at \(r=3\) applies to this genuine
marker relation and the full
measured prefix. In that proof
only the actual early zero of
the marker is used; the extra
pure direction there is absent
here. Its exact common-root
early-peer treatment and fixed
model cuts contradict nonzero
\(Q\). This closes the chart.

InternalMinimumBudget.lean checks
the protected rank/count arithmetic.
The proof retains the true
ordinary grade-six and grade-five
spaces throughout.
