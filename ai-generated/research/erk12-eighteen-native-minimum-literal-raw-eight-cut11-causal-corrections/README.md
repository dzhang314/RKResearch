# Actual cardinal integration and three moment coordinates at cut 11

The real straight-line cardinal primitive exactly equals 420 times the ordinary polynomial integral of the original anchored cardinal input. At each allowed actual stage the clipped forward defect factors through the three original degree-five moments. The quadratic coefficient across all these stages is one common scalar times the grade-seven primitive profile. Before a particular allowed clock has opened, strict lower triangularity gives the exact negative cardinal-read equation at the true output coordinate. The abstract single-column identity and the scalar factorization are proved before the physical specialization. This packet by itself gives no stage count or complete exclusion.

All three exported checking targets use only propext, Classical.choice and Quot.sound. Use PUBLIC_DEPS.tsv in addition to CHAIN.tsv for the public primitive facts.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
