# The remaining nonaligned growing-rank five-zero ERK12 case

**Result.** At real strict width eighteen and ordinary order twelve,
exactly five zero weights and \(f_5=5,f_6=6\), the true ghost
kernel cannot grow from grade five to six. The new case is
nonalignment with \(BF_5=L_2\) invariant of rank two, reduced to
an actual delayed clock-one marker without a weighted reverse
tableau. It uses linear compression of a measured flag even when
the relevant same-clock amplitudes are unequal. This proves
stability, not nonexistence, at the stated ranks.

Grades are rooted sizes minus one. Put \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\),
\(W=\operatorname{Ann}(E_6)\). The
[literal growth reduction](../erk12-eighteen-five-zero-literal-growth/README.md)
leaves just \(k=\dim(F_5\cap G)=3\), \(\ell=bA-bY\ne0\),
\(BF_5=L_2\) clock invariant, and \(c_{18}\ne1\).
The actual \(F_5=U+wP_{r-1}\), \(F_6=U+wP_r\) have
invariant \(U\) of rank \(5-r\), and exactly \(N=r+2\)
effective full head labels modulo \(U\). Consequently
**every clock-localized genuine \(F_6\) pure belongs to \(U\)**:
a nonzero head polynomial of degree at most \(r\) cannot
vanish at all the other at least \(r+1\) effective labels.
This statement holds on actual full fibres, including raw
rows and possible invariant living modes.

## 1. Earliest local compression of the actual grade-nine bank

Nonalignment gives \(\dim L_j=j\) through five, and the
full band
\[
 E_j=E_6+CE_6+\cdots+C^{j-6}E_6
       =P_j(c)+U+wP_{j+r-6}(c),\quad
 \operatorname{Ann}(E_j)=L_{11-j}\quad (6\le j\le9).
\]
Here as usual strict growth and noninvariance of \(W,L_4,L_3\)
give the clock spread at each step: the genuine backward
caps are exactly its new rank. In particular \(E_9\) is
the invariant annihilator of \(L_2\), of rank sixteen.
Since \(L_2\) is invariant but \(L_3,L_4\) are not,
for \(\rho\in L_3\setminus L_2\) the actual orbits are
\[
        L_3=L_2+\mathbb R\rho,\quad
        L_4=L_2+\rho P_1,\quad W=L_2+\rho P_2 .
\]
These are the same measured bands as in the
[invariant-two-room reverse proof](../erk12-eighteen-three-zero-f6six-nonaligned-invariant/README.md).

On each numerical clock fibre choose the earliest
successive independent coordinate reads of \(E_9\).
Let \(\Pi_0\) retain exactly these sixteen coordinates.
An omitted physical stage's read on \(E_9\) is a
linear combination of its earlier retained coordinates
on the **same** clock. Let \(S_0\) fill in those reads.
Thus \(\Pi_0 S_0=I,\ S_0\Pi_0=I\) on \(E_9\),
and \(S_0,\Pi_0\) commute with the two clock diagonals.
The retained original row 1 is present: its constant
read on \(E_9\) is nonzero, and it comes first.
The induced \(A_*=\Pi_0 A S_0\) is strict: it reads
an original retained target, and each new position
used to reinsert a donor is no later than that donor.
No equality of different-amplitude physical rows is
assumed.

Put \(v=bS_0,\ d=\rho S_0\), and let \(y=1-c\) in the
projected coordinates. The exact annihilator of
\(\Pi_0 E_6\) is \(dP_2\), since \(L_2\) is the
entire original row kernel and the projected rank
difference is three. The actual word rows needed
on this compressed (linear) bank are only
\[
        v y^j A_* = v y^{j+1}/(j+1)+a_j d,\qquad 0\le j\le2
                                                        \tag{1}
\]
for some scalars \(a_j\). Indeed \(v y^j \Pi_0\) differs
from original \(bY^j\) by a row of \(L_2\), since their
reads agree on \(E_9\). The advance of that difference
belongs to \(L_3=L_2+\mathbb R\rho\). The original
\(bY^j A-bY^{j+1}/(j+1)\) lies in \(L_{j+1}\subseteq L_3\);
after \(S_0\) insertion all \(L_2\)-terms vanish.
All scalar moments are on the original transported
constant \(\Pi_0\mathbf1\), not a new constant after
any further projection. This derivation uses no
ordinary reverse order.

## 2. Repeat until a true clock-one feature is found

Reverse the physical order of the retained coordinates.
The transpose of (1) is strictly triangular there.
For its normalized calculation consider only coordinates
with nonzero coefficient of \(v\). Rows discarded from
this calculation have exactly zero scalar donor input.
There are at least six distinct ordinary nonzero scored
clocks (ordinary degree-eleven moment Gram), and at
least two have nonzero \(y\). In particular many
nonzero \(v\) coordinates remain throughout, since
the actual transported clock moments remain exact.

If the first reverse nonzero-\(v\) clock is \(y=0\),
its \(d\)-read is zero: otherwise strictness in the
three rows of (1) forces all \(a_j=0\); at the first
nonzero \(y\) the marked input \(vy\) was still zero
on all predecessors, contradicting the \(j=1\) row.
Thus this coordinate is a genuine \(d\)-silent
clock-one marker.

If this first clock is \(t\ne0\), the first row of
(1) forces \(a_0\ne0\) and \(d/v\ne0\) there.
Normalize \(z=-a_0d/v\), so \(z=t\) at the first row.
Calibration gives \(a_1=t a_0/2,\ a_2=t^2a_0/3\).
At the second retained nonzero-\(v\) row, with clock
\(s\) and sole normalized scalar donor tap \(m\), the
three paid reads are
\[
         m=s-z,\qquad 2tm=s^2-tz,\qquad 3t^2m=s^3-t^2z .
\]
Elimination gives \(s(s-t)^2=0\) as in the
[cleared two-row test](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#1-exact-reverse-primitive-ingress-without-reverse-order).
At \(s=0\) it gives \(z=0\), the desired marker.
At \(s=t\) it gives \(m=0,z=t\). Thus these two
nonzero weights have the same clock and equal
\(d_i/v_i\). They need **not** have identical
physical amplitudes or numerical rows.

For that last case take their genuine
\(v\)-balanced contrast \(e_i/v_i-e_j/v_j\) at that
clock. It kills \(dP_2\) and has all ordinary
moments zero. Its lift back to the original
\(E_6\) is origin-zero: the two first reverse
nonzero-\(v\) coordinates cannot use the original
first physical row, because many nonzero ordinary
scores are retained. All earlier sections insert
no original row before the original index of a
nonzero representative in such a lift. Hence the
lift is actual grade-six pure, and belongs to \(U\)
by the one-clock property above.

Quotient this column direction, replacing the
two reads by one \(v_i x_i+v_j x_j\) at their
**latest** current physical representative.
The coordinate section inserts this single
read only at that representative, scaled by its
nonzero \(v\)-coefficient; it does not divide by
\(v_i+v_j\). Since both \(v\) and \(d\) factor and
the two clocks agree, their marked rows factor
as well. The new numerical \(A'\) is the
projection of \(A_*\) followed on the input
side by this section. It is strict since each
old target contributor is at or before its
latest representative and each section input
is inserted only at its own representative.
**No invariance of the pure contrast under \(A_*\)
is required**: the three exact scalar advance
rows factor by (1). Explicitly, for projection
\(\pi\) and section \(S\),
\[
 v' (y')^j A'=v y^j A_* S
     =v' (y')^{j+1}/(j+1)+a_j d' .
\]
The new grade-six room is only the projection of
the genuine old one and its annihilator is still
\(d'P_2\), by rank, since the removed column is
in true \(U\subset E_6\). All its lifts to the
original grades remain valid as numerical
columns; the new operator itself is not claimed
to carry any rooted order. The transported
constant keeps the original ordinary moments.
Original row 1 is never removed by this step.

Repeat if it again produces equal-clock first
two nonzero scalar coordinates. Each repetition
removes one true \(U\) dimension, so it terminates
at the marker alternative. The actual original
lift \(T\) of its axis lies in \(E_6\), has
nonzero ordinary read, and is supported entirely
at \(c=1\). It has no read on the original
prefix before its final representative: the
first section inserts only contributions from
earlier to later, and subsequent sections
insert only at the latest representative.
Its origin read and \(Y P_4\) ordinary moments
normalize its scalar model to \(XD\). Thus
\[
                  XD(c)=T+u_0+wQ(c),\qquad
                  u_0\in U,\quad \deg Q\le r .
\]
It need not have zero advance, or be original
physical terminal.

## 3. The original prefix retains at least \(8+r\) local reveals

Consider now each zero-\(v\) coordinate in the final
compressed bank. If its \(d\)-read is nonzero it must
be **after** the first two nonzero scalar \(y\)-donors
in reverse. Indeed the first such nonzero clock \(t\)
calibrates \(a_1\ne0,\ a_2/a_1=2t/3\) since preceding
marked inputs are zero. A zero-\(v\), active-\(d\)
receiver before that would contradict the \(j=1\)
identity. Between the first and second, its strict
donors satisfy \(v y^2=t\,v y\), forcing
\(a_2/a_1=t\), also impossible. The two nonzero
clocks needed here exist by the true moment Gram.
The marker is one of the first two nonzero \(v\)
positions and hence all active-\(d\) zeros are
before it in primal chronology.

A silent zero-\(v\) coordinate lifts to original
\(E_6\) since it kills \(dP_2\). Except at the
original origin it is origin-zero, with all its
ordinary moments zero, so it is localized genuine
\(F_6\), hence \(U\). A silent zero-\(v\) at original
origin is also impossible: its lift would have
normalized model shifted Legendre \(L_6\), since
its origin read is one and its six scalar moments
zero. The actual \(T\) is supported at clock one
and has nonzero \(bT\). The true grade-five tests
give \(b(T F_5)=0\); clock localization and
\(F_6=F_5+CF_5\) then give \(b(T F_6)=0\).
Thus testing the hypothetical origin vector with
\(bT\) gives \(0=L_6(1)bT=bT\), impossible, since
the true origin vector is supported at zero. This
argument does not require a literal grade-six
coordinate marker on all original peers.

Cut immediately before the original representative
of \(T\). Among final retained coordinates at
or after this cut, at most two have \(v\ne0\),
since the marker is one of the last two scalar
ones. All the others are \(d\)-silent and each
has an independent \(U\) lift supported at or
after this cut. Let their count be \(l\).
Among the initial sixteen retained coordinates,
let \(m\) be the number removed by the later
pure quotients at or after the cut. Each supplies
another independent actual \(U\) vector supported
at or after the cut, using \(e_i-S\pi e_i\)
on the initial sixteen coordinates with the
composed section of the pure quotients. Its
remaining representative lies no earlier than
\(i\); its lift by \(S_0\) has the same lower
support bound. These vectors are independent
at the removed coordinates and independent of
the \(l\) surviving lifts after projection.
Thus the original restriction of \(U\) to this
prefix loses at least \(l+m\) dimensions.

The initial sixteen chosen coordinate reads were
independent **locally in \(E_6\)** at each clock,
not merely in \(E_9\): the latter is its clock
spread and restricting to one clock makes every
mark just a scalar. At least \(16-2-l-m\) of
these physical reads are earlier than the cut.
On that subset, and therefore also on the full
measured original prefix, subtract the rank of
the actual invariant core restriction, then
one for the literal origin anchor. The number
of local effective nonorigin reveals is at least
\[
             (16-2-l-m)-(5-r-l-m)-1=8+r .
\]
This uses original chronology, pays the actual
local masks (including living ones), and makes
no assumptions on numerical clock order or on
\(\pi\mathbf1\) after a pure compression.

## 4. The fixed delayed comparison finishes growing rank

If \(Q\ne0\), use the
[head-length two-through-five central comparison](../erk12-eighteen-three-zero-growth-complete/README.md#2-nonzero-numerator-the-same-central-cuts-at-larger-length)
with the
[delayed common-root transversality](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks).
For clarity the latter uses the same true grade-five
localized cardinal input and the fact \(T=0\) on the
whole measured prefix. For a sole possible degenerate
common detector, its output numerator would have
at least \(6+r-t\) distinct prefix zeros, above its
degree \(5+r-t\), where \(t\) is the number of common
interior roots. This works for \(r\le5\) exactly as
for the stated smaller lengths. The remaining fixed
central \(P_2,P_1\) and common-axis cases use only
the earlier cuts \(r+2,r+3\) and the next reveal,
all inside this prefix. In the exceptional all-five
unbegun case, \(r=5,U=0,Q\propto D\); here
eight earlier normal labels are impossible since
\(N=r+2=7\), and there is no head mark at numerical
zero by the early relation. No use of \(AT=0\)
is needed.

If \(Q=0\), the measured early nonmodel constant
fibres are clearable by \(U\), by the numerical
relation, while at zero the scalar is anchored.
Any new nonmodel condition is a head-only mark,
at an actual effective head label. If a model
node lacked a constant detector inside the measured
prefix, its free anchored cardinal would prohibit
all completions there by the nonzero off-diagonal
integral at any other model node. This would leave
at most five model reads plus at most \(N=r+2\)
nonmodel head-only marks, fewer than \(8+r\).
Hence all five model constants are seen inside
the prefix, and the same diagonal/second detector
test makes each first read a genuine mixed opening.
Any completion precedes no opening, by the
free-axis off-diagonal test. The five model
openings spend five of the \(r+2\) head labels
(already a contradiction if \(r=2\)).
Thus at most \(r-3\) head-only marks remain.
There are enough actual later events inside the
measured prefix to apply the
[literal-growth fixed completion proof](../erk12-eighteen-five-zero-literal-growth/README.md#3-zero-numerator-and-a-missing-node-degree-two-rigidity):
at the first completion, full-support \(P_1,P_2\)
or \(P_4\) fail directly, and a \(P_3\) input
produces a missing-node \(P_2\) room, whose next
event fails the exact commutator-rigidity test.
This comparison is wholly in true grades five
and six and needs only the early zero of \(T\).
It excludes \(Q=0\) and completes the growing
rank proof.

The portable companion checks the safeguarded
linear factoring and the protected reveal counts.
The strict tableau and functional issues above
are written proofs, not an order claim for a
linear quotient or a native whole-tableau theorem.
