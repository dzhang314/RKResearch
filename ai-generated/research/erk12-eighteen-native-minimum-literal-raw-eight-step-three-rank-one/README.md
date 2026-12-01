# Actual relative step-three budget and rank-one allowed block reads

Over a characteristic-zero field in the original strict Fin18
HasOrder 12 literal-axis entirely raw minimum F6 chart, put
L equal to the allowed dual (physical origin included even if raw),
and W equal to the true numerical grade-six annihilator.
The space L+primitiveBack3 maps under the reflected clock into W:
L is stable, and the step-three clock advance is paid in step four.
Equality with W would make all of W invariant, contradicting
the original reverse gain. Thus its dimension is at most four.
This does NOT prove clock stability of the proper four-dimensional
sum, and no step-four mass output or additional action is used.

When exactly eight original internal raw weights vanish, L has
rank three. Any nonzero allowed block mass of an actual step-three
row then pivots all step-three allowed mass pairs via an exact
rank-one cross product. This is reusable whether or not a step-two
row earned any mark. It is not a cut-12 contradiction by itself.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Exact direct project dependency is listed in PUBLIC_DEPS.tsv.
Put that checked object and pinned Mathlib on LEAN_PATH:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
      -o "$out/ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne.olean" \
      ERK12WidthEighteenMinimumLiteralRawEightStepThreeRankOne.lean

Both theorem endpoints print [propext, Classical.choice, Quot.sound].
Worker wall 7.147 s.
