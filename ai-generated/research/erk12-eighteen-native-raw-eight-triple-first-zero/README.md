# Twelve certified forward determinants with first label zero

The three symbolic congruence lemmas separate term, row and determinant computations. Each exact proof term supplies previously certified subexpressions, then uses a closed kernel reduction on literal interval endpoints. No external evaluator is trusted. This proves all twelve distinct ordered triples whose first clock label is zero. It does not establish real soundness or any RK chart exclusion. The twelve-case dispatcher prints only propext and Quot.sound. The two log segments reproduce only successful modules.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
