# Recovering the clipped advance from the three moment coordinates

For any degree-five input polynomial and any allowed actual stage, the clipped advance is its three original moments paired with the clipped advances of any three dual polynomials. Subtracting the projected polynomial kills all three moments, hence yields a grade-six pure. Such a pure vanishes at every allowed coordinate, including the possible raw origin. No order on the scalar field is needed; no physical chart is excluded. The exported theorem uses only propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
