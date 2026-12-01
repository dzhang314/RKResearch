# The first raw-prefix marker's two later primitives

All scalar identities are over a characteristic-zero field. A no-constant grade-three model has three coefficients. If its three actual integral moments to x are proportional to 1,x,x², with nonzero common first moment and x≠0, then the cubic is a nonzero multiple of X(X²−xX+x²/5). This follows directly from two elimination identities and does not divide by a numerical score gap.

For this fixed shape, the two scalar integrals of (X−x) times it and X(X−x) times it, evaluated at y, are respectively the same nonzero multiplier times y²(y−x)²(2y−x)/10 and y³(y−x)²(5y−2x)/30. If y≠0,x the factors cannot both vanish. The conditional link to the second distinct living original abscissa is a separate theorem.

The two audited endpoints use only propext, Classical.choice, Quot.sound. The messages during the successful compile are lint/suggestion output only; no computation uses an unsafe or executable-evaluation axiom.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
