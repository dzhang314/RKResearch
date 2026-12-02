# No further exact fixed-row fold in the real 20-stage ERK12 witness

This concerns the **fixed** [real 20-stage order-12 tableau](../erk12-f9-offmesh-interleaved-repeat-twelve).
It is not a stage-count obstruction for other methods, or for
deformations that change the actual stage responses. It isolates
why another literal row fusion, a grade-preserving rooted
aggregate, or a dead-column deletion does not save a stage in
this specific tableau.

Use physical stages numbered 1 through 20. All raw output,
stage and clock remaps are those of the original exact
24-to-20 certificate. The symbol \(\Phi_\theta(A)_i\) denotes
the actual stage \(i\) Butcher weight of the genuine rooted tree
\(\theta\), independent of its output weight.

## Actual nonduplicate profiles, including all repeated clocks

The five nonsingleton groups of **exact equal clocks** are
\[
             \{2,4\},\quad \{5,7,8\},\quad \{6,9\},
                         \quad \{13,20\},\quad \{16,17\}.
\]
The first three groups are exact rational forward clocks;
the last two are the old and real reflected reverse origin
and the old and real reflected nonzero \(t\). The underlying
equalities follow exactly from the original row sum identities
and the explicit scalar chronology; they are not inferred
from overlapping intervals. The replay distinguishes all
remaining group clocks by a uniform separation greater than
.0069. At unequal clocks, the size-two chain already
distinguishes the physical rows.

For each repeated-clock pair the replay evaluates the actual
chaining tree stated below. The signs are for the later
stage minus the earlier stage.

| Physical pair | First distinguishing grade | Sign |
| --- | ---: | ---: |
| 2, 4 | 3 | + |
| 5, 7 | 4 | − |
| 5, 8 | 4 | − |
| 7, 8 | 4 | + |
| 6, 9 | 4 | + |
| 13, 20 | 7 | + |
| 16, 17 | 7 | − |

For the first five pairs, the grades below the displayed
one and the distinguishing rational forward value also
replay exactly on the unscaled nine-row forward bank;
uniform scaling preserves both. For the two reverse pairs,
the original forward decoder is exact through size five.
Their true suffix stage derivatives are therefore nominal
through size six: every child has size at most five, so its
incoming defect already vanishes. Equal clock implies equality
at all these earlier grades. Their size-seven differences are
actual primal elementary weights, not the separate reverse
quadratic word. Each nonzero right-hand sign is rigorously
separated in the certified real box with magnitude above
\(10^{-14}\).

A literal same-row fold requires equality of all incoming
rows and in particular all these profiles. Replacing a stage
by a stage with the same original rooted profile through
order eleven (to preserve all its original reads by later
stages through order twelve) also cannot use any of these
pairs. This does not rule out compensating a genuine
change of these profiles elsewhere in a different tableau.

## No output-silent unused forward column; two separate rank flags

The only zero physical output weights are stages 2 to 8.
Each has a strict nonzero chronological tap path along
adjacent nodes ending at the live stage 9. The replay
checks each actual path factor and its final mass; this is
a literal no-unused-column test, not an assertion that all
paths necessarily sum with the same sign.

As a stronger coordinate test, the true stage vectors of
trees through size 11 span **all 20 columns**. Independently,
with \(C=\operatorname{diag}(A\mathbf1)\), the true rooted
context covectors \(b^\mathsf T W(A,C)\) for words \(W\) of
length at most 10 span all 20 row coordinates. Both are
computed via actual causal operations, using nonzero pivots
bounded away from zero in the interval containing the
proven exact witness. This is **not** a joint rooted
Hankel rank through order twelve: the two maximal grades
are separate, and their sum is too large.

One precise consequence is that a singular-similarity
limit cannot reduce this fixed tableau in a profile-preserving
conjugacy orbit. Suppose \(S_j\) are invertible coordinate
changes, \(A_j=S_j A S_j^{-1}\), \(b_j^\mathsf T=b^\mathsf T
S_j^{-1}\), \(C_j=S_j C S_j^{-1}\) are the actual clock
diagonals, and the selected true tree vectors of \(A_j\)
are \(S_j\) times the original ones. If \(A_j,b_j\)
have a finite coefficientwise limit, the true tree frame
bounds \(S_j\) by \(\Phi_j=S_j\Phi\); the true context
frame bounds \(S_j^{-1}\) by \(O_j=O S_j^{-1}\).
A subsequence therefore has an invertible limiting
coordinate change. This uses both independently verified
rank flags. The profile-intertwining premise is explicit;
we do not assert that general coefficient changes commute
with componentwise tree products.

## Replay

Python 3 and python-flint. The exact recovered/published
20-stage certificate and all its sources are SHA-256
checked before reconstruction. Run in the repository
or set RK_RESEARCH_DIR to the canonical research directory.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
