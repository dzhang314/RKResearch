# The aligned raw-core minimum-adjoint case at real ERK12 width nineteen

**Result.** An ordinary rooted order-twelve strict real nineteen-stage
ERK cannot have \(f_5=6,f_6=7,\ bA=b(I-C)\), and a wholly raw
invariant core \(U\) of \(F_5\) (i.e. \(BU=0\)).
Here the nonliteral terminal and either actual penultimate status
are allowed. In the remaining aligned case with \(BU\ne0\), the
living image of \(U\) must be one line supported at clock one,
with a nonzero literal terminal read. If its original
\((bA)_{18}=0\), the last two weights are opposite and
\(e_{18}+e_{19}\) actually belongs to \(U\).
The latter is a necessary restriction, not an exclusion
of the mixed-core case. The real interval remains **19–21**.

Use true grades (rooted size minus one), actual pure/numerical
flags \(F_j,E_j\), \(Y=I-C\), \(B=\operatorname{diag}(b)\),
and \(G=\ker B\). By the
[unit-marker ingress](../erk12-nineteen-six-pure-unit-marker/README.md)
the actual one-escape form is
\[
       F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad
                 \dim U=6-r,\quad 2\le r\le6.
\]
There is no assumption on the locations of raw coordinates.
In addition \(F_6\) itself cannot be invariant, by the
[invariant-intermediate proof](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate)
with \(V=F_6\): the small target \(F_6+AV\) has rank at most
\(f_6+1\) since \(AF_5\subset F_6\), and outgoing invariant
Hermite would require rank at least \(f_6+3\).
Thus the effective clock count of \(w\) modulo \(U\) is
at least \(r+2\), since \(r+1\) head powers would otherwise
separate all its fibres. Every genuine single-clock vector
of \(F_6\) lies in \(U\), by vanishing of its head polynomial
through degree \(r\) on the other effective labels.

Write \(\beta=bA=bY,\ h=2bYA-bY^2\).
The actual terminal is living and \(c_{19}=1\).
If \(e_{19}\in E_6\), the literal-unit proof closes the chart.
Otherwise the genuine \(L_5\) is terminal-zero, so
\(\dim L_5=4\) and the actual minimum orbit gives
\(L_j=hP_{j-2}\) for \(2\le j\le5\).
As in the [known minimum orbit](../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps),
the lagged and rank-one tests force \(h\) active at at least
five distinct clocks. Put
\[
    H=hP_3,\qquad W=\operatorname{Ann}(E_6)=H+\mathbb R\rho,
                               \qquad \rho_{19}\ne0 .
\]
No nonzero row of \(H\) is localized at one clock, so
a localized row of \(W\) must have nonzero terminal
coordinate and be supported at unit. Since \(BU\) is
invariant and in \(W\) by the genuine product \(5+6\),
its nonzero component, if any, is exactly one such unit
line (two localized independent rows would cancel the
terminal read). In particular if all \(F_5\) vanish at
terminal the present \(BU=0\) hypothesis holds automatically.

## 1. The unprotected penultimate branch

Suppose \(\beta_{18}=0\). Then the **whole** original
column 18 of \(A\) is zero, by strictness and
\(0=(bA)_{18}=b_{19}A_{19,18}\). Thus \(b_{18}\ne0\):
otherwise deletion would give ordinary rooted order twelve
at width eighteen. It follows \(c_{18}=1\), and
\(h_{18}=h_{19}=0\). The genuine grade-six column
\[
                  T_0=e_{18}-(\rho_{18}/\rho_{19})e_{19}
\]
is localized at unit. Restriction of the anchored
\(E_6\) to original 1–17 loses exactly this one line,
since its kernel lies in the last-two plane and only
the nonzero \(\rho\) row acts there. Modulo the restricted
\(U\) there are at least \(13-1-(6-r)=6+r\) effective
reveals. If \(bT_0\ne0\), the delayed unit marker
already excludes it, without a raw-core assumption.
Otherwise all ordinary moments of \(T_0\) vanish
and its origin read is zero, so \(T_0\in F_6\).
By localization \(T_0\in U\); its nonzero original
living read at 18 contradicts \(BU=0\).

For the necessary mixed-core restriction, when \(bT_0=0\)
the actual product \(b(T_0\cdot v)=0\) with \(v\in F_5\)
forces \(v_{18}=v_{19}\), since \(b_{18}\ne0\) and
\(\rho_{18}/\rho_{19}=b_{18}/b_{19}\).
All genuine \(E_5\) profiles therefore agree there.
If \(b_{18}+b_{19}\ne0\), use the lower triangular last-row
affine shear with coefficients \(1-a,a\),
\(a=b_{19}/(b_{18}+b_{19})\), on original rows 18,19.
Conjugate \(A\) and transport \(b\). This preserves all
actual rooted profiles through grade eleven by induction:
at every two-factor product at least one factor has
grade at most five and agrees on these two rows.
Constants and extensions also transport. Both last
columns were zero and remain zero at both slots,
while the new weight 18 is zero. Again deletion is
impossible by the original real bound. Thus the remaining
mixed-core branch has \(b_{18}=-b_{19}\), with
\(T_0=e_{18}+e_{19}\in U\).

## 2. Protected final two positions, and a strict raw-only quotient

Now assume \(\beta_{18}\ne0\) and \(U\subset G\).
Both original 18,19 are living, with \(Y_{18}\ne0\)
and \(h_{18}=-b_{18}Y_{18}^2\ne0\). They remain the
last two positions in every raw-only quotient below.
The original scalar \((1-X)\) times squared-hull test
forces six distinct scored nonunit labels, and the
literal unit terminal is living. Thus there are at least
seven living rows; the last six never include the actual
origin, even if that weight is zero.

Write \(\lambda=Bw\). The true \(Yw\) is through grade
five since \(r\ge2\), so \(\lambda Y\in H\) (it is in
\(W\) and terminal-zero). On any offunit clock, two
living peers must have distinct \(w\)-values: otherwise
their contrast annihilates \(E_6\), lies in \(H\) and is
localized, since \(U\) vanishes on both living sites.
The relation \(\lambda Y\in hP_3\) therefore makes
their \(b/h\) ratios different if active. At an active
living/raw pair the ratios likewise differ.

At current width \(s\) use the five exterior positions
\(s-5,\ldots,s-1\) and terminal \(s\). Any exterior
\(h\)-silent living axis or two-coordinate active
same-clock exterior column with differing \(b/h\)
is in \(\operatorname{Ann}(H)\) and has nonzero ordinary
read. Compensate its \(\rho\) read by \(e_s\) to make it
actual projected \(E_6\). At an offunit clock the genuine
fourth and fifth \(bA\)-taps are nonzero by
\(bA^j=bY^j/j!\) on \(E_6\) and \(Y_s=0\).
This violates the
[paid five-budget gate](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five).
At unit, any such compensated column that has a
nonzero exterior living read gives a marker: if its
\(b\)-read were zero, its genuine stationary lift would
be an anchored single-clock \(F_6\) vector, thus in raw
\(U\), contradicted by the retained living read.
This remains true for a unit active living/raw pair:
even without having shown unequal ratios among two
unit live peers, their balanced pair has a nonzero
living coordinate, so compensating by terminal either
gives the marker or the same impossible pure. In the
absence of a marker, all exterior living rows are
\(h\)-active, all offunit exterior living clocks are
distinct, and at most one exterior living row is at
unit. If this last one exists there is no exterior
\(h\)-active raw peer at its unit clock.

Let \(J_0\) be the raw subspace of the current exterior
positions whose separate \(h\)-pools vanish. If \(\rho\)
does not kill it, select \(v\in J_0\) with \(\rho v\ne0\)
supported at a single clock, possible by its literal
decomposition. The compensated \(v-(\rho v/\rho_s)e_s\)
gives a late actual \(E_6\) marker with nonzero \(b\)-read,
whose entire living projection is at unit. Its raw
portion may be at a different clock; §3 handles it.

Otherwise each single-clock part of \(J_0\) lifts by the
latest representatives to genuine original \(E_6\) by
the exact \(W\). It is raw and anchored, so its six
ordinary moments make its scalar model zero. It is
localized \(F_6\), hence belongs to grade-five \(U\).
Its actual advance is therefore genuinely through
grade six and pure. In the current suffix it has at
most five possible successor positions. The genuine
\(bP_5\) tests clear all separate living pools. Every
nonunit living position is then zero. If a unit exterior
living position remains, only it and the terminal can
have living reads. The terminal has \(h_s=0\), and
there can then be at most three raw reads and this
single extra \(h\)-active living read. If only terminal
can have living reads, it has zero ordinary pooled
read and there are at most four raw positions because
the literal terminal is living. Thus at most four
separate \(h\)-pools remain in either case. The
genuine \(hP_3\) moments clear them individually.
The sole exterior living unit read cannot be
compensated by an active raw peer at unit, as above;
it is zero by its nonzero \(h\). Then the terminal
is zero by the separate \(b\) pool. The advance is in
\(J_0\); thus \(J_0\) is \(A,C\)-invariant.

If nonzero, quotient by \(J_0\) using the
[latest raw representatives](../erk12-nineteen-six-pure-cyclic-tail/README.md#3-a-strict-raw-only-quotient-and-the-genuinely-delayed-marker).
Every lift uses just a representative at the same numerical
clock, never earlier than an eliminated original contributor.
Every removed direction lies in original \(U\), so both the
width and rank \(E_6\) decrease together, and the exact
descended annihilator is \(H+\mathbb R\rho\).
Both protected living positions and the transported
constant, actual words, and commutator persist. This is a
strict paid quotient, not ordinary order of a shorter tableau.

Repeat until a marker appears, or \(J_0=0\). In the
latter case with no marker every exterior position is
\(h\)-active and all five exterior clocks are distinct.
The
[compensated Newton proof](../erk12-eighteen-two-ghost-f6six-aligned-r3-minimum-complete/README.md#3-a-late-clock-one-marker-is-forced)
then applies with the starting actual \(E_6\) Newton
column compensated by \(\rho_s^{-1}e_s\).
For its reverse pivot hypotheses use the
[unnormalized raw-safe pivots](../erk12-eighteen-paid-h-tail/README.md#1-unnormalized-physical-reverse-pivots),
with protected first exterior \(t=Y_{s-1}\ne0\).
They use \(hP_{j-2}\) and the original transported
ordinary constant, permit a raw exterior target or
donor and a zero-valued reflected exterior clock.
The compensating terminal is killed by \(A\) and
\(\beta\), so does not alter any exterior transition,
nor the top and intermediate tap readout by
\(\beta=bA\). The paid budget-five falsification is on
the *current* final six, exactly as in that proof.
It forbids this distinct case. Thus a genuine marker
must have appeared.

## 3. The original forward cut, including a raw compensation clock

Lift the resulting marker \(T\) to original coordinates.
It is in original \(E_6\) with nonzero \(b\)-read, all
its living support is at clock one, and it is zero
strictly before the original representative of the first
of the current last six. Its anchor and \(Y P_4\)
moments still give scalar model proportional to \(XD\);
raw locations do not enter those moment rows.
Normalize this model and use
\[
                          XD(c)=T+u_0+wQ(c).
\]
Let \(d\) be the number of eliminated original
coordinates at or after the cut. There are \(13-d\)
earlier original rows. Each such elimination gives
an independent original pure \(e_i-S\pi e_i\in U\)
zero before the cut, so the early restricted rank of
\(U\) is at most \(6-r-d\).
Any failed surjectivity of the local earlier \(E_6\)
reads on one clock would give a localized element of
\(W\) with zero physical terminal read, hence in \(H\);
there is none. Thus the true local read count after
quotient and anchor is at least
\((13-d)-(6-r-d)-1=6+r\).
All the old original rows before the cut, including
discarded raw representatives and actual zero peers,
are in this reveal computation.

If \(Q\ne0\), the
[delayed numerator proof](../erk12-nineteen-six-pure-unit-marker/README.md#2-nonzero-numerator-and-the-all-common-partial-clearance)
uses only the prefix vanishing of \(T\), the global
grade-five separation, and these true reveals. In its
all-common argument \(D(c)(c-wR)=T+u_0\) is used only
on that measured prefix; its first later \(Cg\) failure
does not need \(T\) supported at one clock globally.
Hence this case is excluded even for a compensated
raw clock.

For \(Q=0\), the original living clocks lie in the fixed
set \(0,1,Z(D)\), since \(U\) is raw and \(T\)'s entire
living support is at unit. Their ordinary moments force
all seven scored labels by the fixed positive squared-hull
argument. For a wholly unit marker use the published
unit proof. Otherwise \(T\) came from a nonzero raw
compensation: the current suffix contains at least one
raw exterior position and terminal. At most four of the
five distinct living interior scores can then first occur
in that suffix. All living rows were retained, so at
least one actual model constant is detected inside the
measured original prefix, at a real living interior row.

If some other model constant were missing in that prefix,
its scalar cardinal clears the entire prefix as in the
[zero-numerator proof](../erk12-nineteen-six-pure-unit-marker/README.md#3-zero-numerator-with-no-budget-on-foreign-marks).
No two independent reads can occur at a model clock, by
the fixed nonzero off-diagonal integral of that missing
cardinal. Thus at least \(r+2\) of the true reveals are
head-only. Advance after clearing this entire prefix by
one actual \(U\) vector. These marks kill its whole
degree-\(r\) output head, and the already observed living
interior detector makes the fixed off-diagonal scalar
primitive zero there. This is impossible. Consequently
all five model constants are observed inside the prefix.
The five openings and the exact early-mark chronology
from that same proof now apply unchanged, using only the
measured original prefix. This finishes the aligned
raw-core case without assuming \(AT=0\) or a raw
compensation at unit.

The companion stock module checks the successor,
Hermite, and interior-score count budgets. The compensated
pivots and fixed integral arithmetic reuse the cited exact
checks. The full argument is a written tableau proof.
