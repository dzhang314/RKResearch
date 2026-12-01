# Exact earlier-compensation residual, raw support, and cut-12 inventory

These three checked sources isolate the necessary earlier
compensation without claiming an earlier-label contradiction.

EarlierCompensatorScalar is a field calculation with five explicit
early inputs: D0,D1,D2 weighted tap moments and E0,E1 unweighted
h/Yh row reads. It derives an exact residual and imposes no
vanishing, sign condition, or normalized individual earlier b.
The original coordinate binding is separate.

MarkedRawSupport is an actual original HasOrder theorem. A
genuine nonzero allowed block mass read from primitive step two
makes every primitive step-three row vanish on all internal raw
coordinates at other clocks. Physical origin is allowed even if
its weight is zero, and is explicitly excluded from this
internal-raw vanishing. The proof does not assume invariance of
the unmarked relative rank-four sum: the chosen paid marking row
and its actual clock advance supply that property.

Cut12EarlyInventory pays the exact original allowed prefix up to
and including the third measured nonzero living clock at index
12. Along with physical origin and the three observed living
rows, there is exactly one extra original living row, before the
third. Its clock is zero or one of the first two measured labels.
This is true even when origin is raw. It does not assert that an
observed row is necessarily the earliest member of its label if
the extra row repeats it.

The three checked statements do not close the earlier zero or
first-two reuse, or cut11. DERIVATION.md records the exact
original-coordinate identity being bound later. Its independently
replayed symbolic checker is optional and does not affect trust.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
PUBLIC_DEPS.tsv pins exact public sources. With those checked
objects and pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    python3 check-earlier-compensator.py
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while IFS= read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt

All three printed endpoints use [propext, Classical.choice, Quot.sound].
Worker elapsed 3.732, 3.307, 1.432 seconds, respectively.
