# Real interpretation of the sixty ordered determinants

Given five real numbers in their certified fine root boxes, every ordered triple of distinct labels has a nonzero real determinant for the exact forward cardinal/alias matrix. Every straight-line operation is transferred from fixed interval arithmetic to the real operations using the published OpsAgreement theorem. The proof uses no floating-point calculation and assumes no order on the three labels. The separate original-tableau missing-score equations remain necessary to exclude a physical case.

Use the pinned public FineRealBoxes module in PUBLIC_DEPS.tsv as well as CHAIN.tsv. Axioms: propext, Classical.choice, Quot.sound.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
