# Three independent moments for the actual cut-11 quotient

On the exact-eight minimum-axis entirely-raw case, every nonzero interior score has nonzero original block mass on a step-three direction outside the allowed dual. With three distinct such scores the degree-five anchored cardinal inputs, rescaled by their own mass and nonzero diagonal cardinal value, give the ordinary three-point Vandermonde matrix evaluated at the reflected clocks. Its inverse supplies three polynomials of degree at most five dual to the three original block moments. These are polynomial inputs, not stage coordinates; no branch or stage count has been excluded.

The two exported endpoint proofs print only propext, Classical.choice and Quot.sound. Mathlib is pinned to fc4f59e577feb1a4956671bc04ac18aaaf8cd842; the only diagnostic from this file is one unused-section-variable linter warning.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
