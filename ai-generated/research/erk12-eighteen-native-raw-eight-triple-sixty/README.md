# Kernel-certified separation of all sixty ordered forward determinants

For every ordered triple of distinct labels in Fin 5 the fixed rational interval determinant is separated from zero. No sign is assumed. Four disjoint twelve-case cohorts finish the previously accepted first-label-zero cohort, and the finite dispatcher proves the uniform statement. The omission maps choose legitimate labels, proved separately. The dispatcher and selector theorems print exactly propext and Quot.sound. A separate real-interval interpretation and its binding to the original RK rows are still required; this finite table alone gives no stage bound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
