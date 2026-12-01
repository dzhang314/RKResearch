# Literal third-old pool support and actual quiet-five payment

Three distinct scopes are independently checked.

Cut12ThirdOldPool: at actual original third nonzero living event
index 12, assume a literal q/p reuse of that exact clock, with s
and r different and distinct q,p clocks. The entire allowed old
pool is {12,l}, where l is that q/p coordinate. No earlier allowed
peer is possible by the actual paidPrefix record; physical origin
is included in allowed and excluded by its zero clock. Exact
eight internal raw slots forces every original row at/after 12
living. The pool's actual signed weight is nonzero. No third-old
contradiction is yet claimed, and reuse of zero or either of the
first two measured clocks is not within this clean support chart.

NormalizedTailRows: exact actual h, G and cubic seed inputs at
r,q,p, divided only by their literal b_i*y_i. The terminal clock
zero kills the weighted terminal seed contribution, and terminal
h zero separately kills the terminal G contribution. The original
normalized donor taps retain their pointwise weight ratios.

QuietFivePool: for a whole off-unit original allowed pool inside
13–16 with nonzero signed weight and all primitive step-three
masses quiet, the actual seven exact normalized equations pay
the checked scalar necessity. In particular r has the pool's
clock and the literal original block-indicator forward tap at r
is nonzero. The exact scale-two alternatives are retained. Only
step-three row outputs are read. The file does not assert the
chronological selection or eliminate the older-class compensation.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv records the exact already published inputs. With
their objects and pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt

All printed checkpoints use [propext, Classical.choice, Quot.sound].
Worker elapsed time by source: 1.810, 1.687, 2.510 seconds.
Only redundant sequencing/tactic lint warnings were observed.
