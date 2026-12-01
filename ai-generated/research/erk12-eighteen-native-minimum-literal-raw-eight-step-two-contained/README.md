# Unconditional primitive-step-two containment for the original literal raw eight

In the original strict characteristic-zero Fin18 HasOrder12,
width-pure rank-six case with literal last-active E6 coordinate
axis, entirely raw F6, and exactly eight internal zero weights,
primitive step two is contained in the original allowed dual L
and has exact rank two. The result does not assume any actual
third-living cutoff or nonzero visible allowed mass.

Write W=Ann(E6) and Y for the original reflected diagonal clock.
The genuine overlap D=W intersect Y^{-1}W has rank at most four
since W is not invariant. The already checked L is invariant of
rank three and lies in D. Any step-two row v and its first two
clock advances are paid in W. If v were outside L, L+K v would
equal D by rank and would itself be invariant. This is impossible
by the independent arbitrary-invariant-plane/terminal rank cap.
If primitive step two filled L, its native outgoing Hermite gain
would then make primitive step three rank at least five,
contrary to the independently checked relative bound four.
Original strict growth gives the lower rank two.

This rules out the step-two-outside branch of the original
literal exact-eight cut11 chart; it does not exclude cut11,
the surviving step-two-contained stratum, other internal-raw
counts, or the general width-eighteen case.

## Replay

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
With the exact public boundary and pinned Mathlib objects on
LEAN_PATH, from this packet alongside the terminal-rank sibling:

    set -e
    CHAIN="$PWD/CHAIN.tsv"
    sha256sum -c SHA256SUMS
    while IFS="$(printf '\t')" read -r file digest; do
      printf '%s  %s\n' "$digest" "$file"
    done < "$CHAIN" | sha256sum -c -
    build=$(mktemp -d)
    mkdir "$build/src" "$build/out"
    while IFS="$(printf '\t')" read -r file digest; do
      cp "$file" "$build/src/"
    done < "$CHAIN"
    export LEAN_PATH="$build/out:$LEAN_PATH"
    (
      cd "$build/src"
      while IFS="$(printf '\t')" read -r file digest; do
        f=${file##*/}
        m=${f%.lean}
        timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$build/out/$m.olean" "$f"
      done < "$CHAIN"
    )

With the preceding two exact objects already present, compile
only StepTwoContained. Its worker elapsed time was 3.327s
with no lints. Both printed endpoints (and all preceding four)
use only [propext, Classical.choice, Quot.sound].
