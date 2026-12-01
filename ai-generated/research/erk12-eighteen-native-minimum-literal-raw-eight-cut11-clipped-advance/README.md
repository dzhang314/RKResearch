# Actual clipped forward primitive payment

The original clipped profile is advanced by the same original A,
and compared with the polynomial integral evaluated at the true
clock. At degree at most five, three zero ray moments make the
actual defect a grade-six pure. Two make it a grade-seven pure.

The three-moment comparison recovers the exact scalar quintic
from its six distinct allowed off-unit values. The two-moment
comparison puts back just the actual unit-axis coordinate;
its A column is identically zero by original strict causality
and the independently paid genuine last-active index. The
actual raw-origin-free identity then pays a true grade-six
input pure, not a compressed ordinary tableau.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Use the exact frozen ClippedMoments object with the RayBand
DAG. CHAIN.tsv records the direct cold sequence.

    set -e
    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    f=ERK12WidthEighteenMinimumLiteralRawEightCut11ClippedAdvance
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$f.olean" "$f.lean"

Worker receipt: 2.200s; both exact forward endpoint axioms
[propext, Classical.choice, Quot.sound]. Only linter warnings.
