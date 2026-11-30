# A stationary compressed reverse prefix: minimal-sixth ERK12 width nineteen

**Result.** In a strict real width-nineteen ordinary order-twelve
ERK tableau with \(f_5=5,f_6=6\), assume nonalignment,
clock-invariant \(L_2\), and \(\dim(L_3/L_2)=1\).
If the full true \(L_5\) has rank six, the tableau is impossible.
If instead \(L_5\) has rank five, the isolated nonreplaceable
accessory-row branch of the
[previous marker theorem](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md)
must have \(\dim L_6\le7\), **no** late neutral directions,
and its unit candidate must have zero actual \(A\)-advance.
The only two physical possibilities for this candidate are the
last retained representative, or the penultimate retained
representative with one actual nonunit scored representative
later. This second result narrows the obstruction, not a
claim it is impossible. Raw physical stages are retained and
no saturation of the true \(E_9\) is required. The real stage
interval remains **19–21**.

Use actual rooted grades \(F_j,E_j,L_j\), \(Y=I-C\), the
original row \(b\), and \(W=\operatorname{Ann}(E_6)\).
The previous theorem gives noninvariant \(W\) of rank six,
and the real grade-five core
\[
 F_5=U+wP_{r-1},\qquad F_6=U+wP_r,\qquad
    CU\subset U,\quad \dim U=5-r,\quad 2\le r\le5.
\]
Every localized actual grade-six pure is already in \(U\).
It also gives the exact forbidden forward condition from
an actual \(XD\)-model unit marker and at least \(6+r\)
effective earlier original reveals. We use those results
without changing any of the graded tests.

## 1. Degree-independent restriction of the genuine backward rows

Put \(K=L_2\), \(k=\dim K\) and choose
\(\rho\in L_3\setminus K\), so \(L_3=K+\mathbb R\rho\).
Use the diagonal-invariant comparison room \(K^\perp\)
of rank \(19-k\), not an assumed actual \(E_9\) of that
rank. In each actual clock fibre choose the earliest
independent physical representatives, with coordinate
restriction \(\pi\) and exact reconstruction \(S\)
as in the previous marker theorem. Thus \(S\pi=I\)
on this whole comparison room, including original
\(E_9\), and \(\pi S=I\). Reconstruction places a
representative's basis read only at that coordinate
or at later original coordinates of the same clock.
The operator \(A_*=\pi A S\) is strict. Write
\(N_*\) for its transpose in reversed order, and
\(v=bS,\ z=\rho S\) as coefficient columns there.
For \(j=0,1,2\) the exact primitive formulas on **all**
these coordinates are
\[
          N_*(v y^j)=v\,y^{j+1}/(j+1)+a_j z .
\]
Indeed insertion of \((bY^j)S\pi\) instead of \(bY^j\)
changes it by \(K\), its true \(A\)-advance changes
by \(L_3\), and the original primitive defect is in
\(L_{j+1}\subset L_3\). Reduction kills \(K\).
The reduced scalar moments are the original true
moments, since the constant is copied.

The actual three-scalar analysis of the
[earliest-unit proof](../erk12-nineteen-six-pure-invariant-adjoint/README.md#2-a-unit-marker-with-a-paid-late-pure-rank-reimbursement)
gives a first distinguished unit representative \(i\)
with \(v_i\ne0,z_i=0\). If the first reverse scored
clock is unit, this is that first scored row and all
its predecessors are \(v,z\)-silent. Otherwise the first
reverse score is at reflected \(t\ne0\), and the first
different scored clock satisfies \(x(x-t)^2=0\); it
is the unit candidate. On **all** earlier reverse
positions every scored row is at \(t\) with
\(z_i/v_i\) one fixed nonzero \(D_*\); the other rows
have \(v=z=0\). Thus on the reverse prefix through the
candidate,
\[
                            N_*v=0 .
\]
For the earlier scored rows this follows from the
\(j=0\) identity and the common \(z/v=D_*\), since
\(a_0D_*=-t\). At the raw rows and marker it follows
from the same \(j=0\) identity with \(z=0\) and
\(v y=0\). In the first-score-unit branch it follows
by strictness even without a calibrated \(t\).

Let \(v_t\) be the prefix vector equal to \(v\) on
the earlier scored nonunit block and zero elsewhere
(in particular at the unit candidate); if there is
no such block, \(v_t=0\). Then \(z\) restricted to
this prefix is a multiple of \(v_t\), and any reduced
row with prefix proportional to \(v_t\) has
zero \(N_*\)-advance through that prefix. This uses
strictness: the sole discrepancy of \(v_t\) from
\(v\) inside the prefix is at its last row, the
candidate, which is not a donor there.

Now every genuine backward \(L_j\) row, restricted
by \(S\) to this entire reverse prefix, is a multiple
of \(v_t\), including every \(j\) used below.
The exact original generators are
\(\ell_q=bY^{q-1}A-bY^q/q\), followed by right \(A,Y\)
at one grade per application
([definition](../../lower-bounds/proof-dependencies/pass2245_finite_analytic.md)).
To check this induction:
* For the primitive generator, the reduced term
  \(N_*(v y^{q-1})\) is zero through the prefix:
  all strict donor reads are \(t^{q-1}v\) (or all
  zero without a scored block). The scalar term
  \(v y^q/q\) is a multiple of \(v_t\) since the
  marker has \(y=0\) and \(q\ge1\).
* Inserting an arbitrary aggregated row \(RS\)
  into the original retained positions changes
  \(R\) by \(R S\pi-R\in K\). Its actual
  \(A\)-advance lies in \(L_3=K+\mathbb R\rho\),
  and the reduced change reads a multiple of
  \(v_t\). This also handles the weighted-input
  insertion in the previous item.
* Right \(Y\) commutes with reconstruction, and
  its prefix action on \(v_t\) is multiplication
  by \(t\). Right \(A\) kills the reduced prefix
  proportional to \(v_t\) except for the same
  insertion change, again of that shape.

This is a literal algebraic restriction on actual
backward generators. It neither assumes a reverse
order nor promotes the comparison candidates to
genuine rooted grade. We only use the ordinary
degree cap when pairing a row with a graded input.

Put \(T_*=S e_i\) in original primal coordinates.
It is single-clock at unit and has nonzero ordinary
read. Let \(m\) count representatives strictly later
in primal than its own representative, and
\(\epsilon=1\) if the earlier reverse scored block
at \(t\ne0\) exists, zero otherwise. Define \(L_0\)
to be the original lift of the silent late axes
together with the separate \(v\)-balanced columns on
that sole scored late clock. Then \(\dim L_0=m-\epsilon\);
it is clock-localizable by construction, is anchored
and has zero separate ordinary pools. The restriction
proved above gives
\[
                     L_j T_*=0,\qquad L_j L_0=0
\]
for the actual backward rows at every used grade.
Here \(L_j L_0=0\) denotes pairwise annihilation,
not matrix products of spaces.

In addition the **actual original** \(AT_*\) belongs
to \(L_0\). Indeed \(KAT_*=0\) by \(KA\subset L_3\),
so \(AT_*\) lies in the comparison room and can be
exactly reconstructed by \(S\pi\). Its actual support
is strictly later than the marker's earliest original
representative. Its b-read is zero by
\(bAT_*=bY T_*+\ell_1 T_*=0\). On those late reps
there is only one possible nonzero ordinary pool, at
the scored \(t\)-block, so this suffices to put its
reduced column in the definition of \(L_0\).
The same argument also gives \(A L_0\subset L_0\):
now \(bY L_0=0\) by its separate ordinary pools.
This advance claim is about the literal original
\(A\), not only its reduced matrix.

## 2. Full surplus \(L_5=6\): all marker support is paid

When \(\dim L_5=6\) we have \(W=L_5\), so \(T_*\)
itself is actually in \(E_6\). Its anchor and five
unit \(YP_4\) ordinary moments give nonzero scalar
model proportional to \(XD\). Each single-clock
component of \(L_0\) also lies in true \(E_6\),
with zero ordinary moments and true origin read,
so is \(F_6\) and hence in the grade-five \(U\).
Consequently the early restriction of \(U\) loses
the whole \(m-\epsilon\) dimension.

There are \(18-k-m\) retained independent reads
strictly before the marker. The reduced \(W/K\)
is noninvariant, since otherwise its clock-equivariant
full preimage \(W\) would be invariant (the universal
rank-six obstruction). It has rank \(6-k\).
The span of all its localized rows is invariant and
hence has dimension at most \(5-k\). Thus at most
\(5-k\) local ranks are lost in the actual \(E_6\)
on the selected early representatives, without
assuming their local \(E_6\) image is all of the
comparison image. The effective reveal count,
subtracting the early restricted \(U\) and the
literal origin anchor, is at least
\[
 (18-k-m)-(5-k)-\bigl(5-r-(m-\epsilon)\bigr)-1=7+r-\epsilon .
\]
This is at least \(6+r\). Each of these constraints
comes from actual original physical rows; no raw
row was replaced by assuming an actual reduced
ordinary order. The known original delayed
unit-marker comparison excludes this chart.

In particular when \(L_2\) already has rank
three, genuine strict backward growth into
\(L_5\) of rank six forces \(L_3\) of rank four,
hence the required one-row increase. The proof also
applies when \(L_2\) is invariant of rank two and
\(L_3\) has rank three, even if the extra direction
first appears in \(L_4\) or \(L_5\). It does **not**
treat rank-two invariant \(L_2\) followed by a
two-dimensional jump into \(L_3\).

## 3. Blocked rank-five accessory: a true early dense decoder

If \(\dim L_5=5\), genuine rank growth gives
\(K\) rank two and the exact reduced \(L_5/K=zP_2\)
from the previous theorem. Its only surviving
accessory case has
\(\sigma|_{L_0}=0,\ \sigma(T_*)\ne0\)
for \(W=L_5+\mathbb R\sigma\).
In particular \(L_0\) now consists of original
single-clock F6 pures and their sums, so \(L_0\subset U\).
The accessory does not belong to \(L_6\):
all true \(L_6\) kill \(T_*\), whereas the genuine
\(\sigma\) does not. Since \(\sigma\) and \(L_6\)
are in the rank-eight \(\operatorname{Ann}(E_5)\),
this forces \(\dim L_6\le7\).

Measure the original prefix strictly before the
unit candidate's physical representative.
The full kernel of restriction of \(E_6\) to that
prefix is **exactly \(L_0\)**. In fact every original
\(E_6\) vector reconstructs from the retained reads.
If it vanishes on the earlier original prefix,
only the candidate coordinate and the \(m\) later
primal reps can be nonzero in its representation.
On these, \(zP_2\) vanishing means exactly a zero
total of the scored \(t\)-block, if it exists:
all its \(z/v\) ratios agree and \(z\) is zero on
the marker and the silent raw axes. This leaves
\(\mathbb R T_*+L_0\). The extra \(\sigma\)-test
kills exactly the candidate coefficient, since
\(\sigma\) is zero on \(L_0\) but not on \(T_*\).
Conversely each \(L_0\) direction is genuine \(E_6\)
and wholly late.

Truncation to that **literal original prefix** is
a strict tableau whose rooted reads are the original
restrictions (discard no earlier raw row). It admits
an actual linear dense decoder through grade six:
if two genuine pairs have the same numerical prefix
read, their difference is in \(L_0\subset U\),
hence has zero scalar model by original separation.
Thus the scalar model assignment is well-defined
on the numerical prefix span and extends linearly
to the prefix coordinates. The
[dense size-six pure floor](../erk-dense-width/README.md)
applied to this actual prefix forces at least five
independent pure defects through size six, i.e.
grade five. But its actual \(F_5\) restriction has
rank \(5-\dim L_0\), because \(L_0\subset U\subset F_5\)
and its kernel in \(E_6\) was just found exactly.
Thus \(L_0=0\), so \(m=\epsilon\) and \(AT_*=0\).
When \(\epsilon=0\), the candidate is the last
retained representative, with original physical
index at least 17. When \(\epsilon=1\), it is the
penultimate representative, with physical index
at least 16, and the sole later representative is
nonunit and scored. The possible dependent original
rows at or after that physical index are not
removed by this argument.

No contradiction for an inert but grade-six-blocked
unit candidate is asserted. Nor is an original
representative identified with an entire output
column without its actual reconstruction.

[StationaryPrefixBudget.lean](StationaryPrefixBudget.lean)
checks the original reveal and physical index
arithmetic on stock Lean. The true tableau and
rooted proof is written.
