# Excluding the literal entirely-raw exact-eight maximal cut

For an original strict Fin18 HasOrder 12 tableau over a
characteristic-zero field, assume pure sextic rank six, a genuine
last-active E6 coordinate axis, all pure sextic vectors supported on
original raw coordinates, and exactly eight raw coordinates other
than physical origin. Then the third distinct nonzero living
original clock cannot be at Fin index 14 (zero-based). The previously
proved band 11 through 14 narrows to 11 through 13, with the last
four original output weights still nonzero.

Seven actually witnessed clock labels leave at least three outside
the at-most-four early allowed clocks at index 14. Three physical
slots remain, so each is new and no two share a clock. In particular
p=16 and q=15 are singleton on the allowed support: all nonzero
original weights plus physical origin even if its weight is zero.
Internal raw peers are permitted. The predecessor proves that the
nonzero penultimate original quadratic seed h_p forces a nonzero
internal raw h mark at the same clock; the resulting invariant
dual subspace makes h_q and (A-transpose h)_q zero.

Strictness gives exactly two later donors at q. The terminal
row at t=17 has reflected clock y_t=0, so its weighted tap is
absent in h_q. Hence h_q=0 and the nonzero original b_q,y_q
force A_(p,q) nonzero. In A-transpose h the terminal is absent
for the separate reason h_t=0, paid by actual alignment.
Thus (A-transpose h)_q=A_(p,q) h_p is nonzero, a contradiction.

The theorem on two allowed singletons is separate from the Fin14
count. Lower cuts 11, 12 and 13, other exact-eight chronological
cases, and full native width-eighteen exclusion are not claimed.

## Replay

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
CHAIN.tsv gives exact ordered source paths and hashes for the three
new modules. The first two packet manifests give their direct
published boundaries. Set LEAN to the pinned executable and
LEAN_PATH to the relevant published cached objects and Mathlib.

From this packet directory:

    sha256sum -c SHA256SUMS
    while IFS="$(printf '\t')" read -r file digest; do
      printf '%s  %s\n' "$digest" "$file"
    done < CHAIN.tsv | sha256sum -c -
    build=$(mktemp -d)
    mkdir "$build/src" "$build/out"
    while IFS="$(printf '\t')" read -r file digest; do
      cp "$file" "$build/src/"
    done < CHAIN.tsv
    export LEAN_PATH="$build/out:$LEAN_PATH"
    (
      cd "$build/src"
      set -e
      for part in InternalDual PenultimateMark MaximalCut; do
        m=ERK12WidthEighteenMinimumLiteralRawEight$part
        timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$build/out/$m.olean" "$m.lean"
      done
    )

All five printed endpoints in this final module use only
[propext, Classical.choice, Quot.sound]. Worker wall time 2.389 s.
