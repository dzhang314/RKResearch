# Fin13 exclusion for the original literal entirely-raw exact-eight chart

For strict original Fin18 HasOrder 12 over a characteristic-zero
field, assume minimum pure F6 rank six, a genuine last-active E6
coordinate axis, entirely raw F6, and exactly eight original
internal raw coordinates. The third distinct nonzero living clock
cannot be at zero-based Fin index 13. Together with the separately
verified Fin14 exit this restricts the original third event to
indices 11–12. The last four original output weights remain live.

The census pays exactly two new nonunit scores after cut 13, beside
the unique unit at physical terminal, because the early allowed
score set is precisely zero and the three observed distinct
nonzero clock labels. Physical origin is allowed even when raw.
The two new nonunit scores have nonzero total signed original
weight on their complete allowed blocks. Their full original
allowed blocks lie in the three later nonunit rows r,q,p. This
is stronger than separately nonzero weights and allows repeated
physical rows at the same numeric clock.

If r uses an older label (including numeric zero), the remaining
q,p rows are distinct fresh allowed singletons, and the checked
two-singleton exit applies. No block mass from the older r clock is
inserted into a last-four formula. Otherwise the full block of r
is one of the two fresh blocks and the other lies in q,p. A
nonzero h or G=A-transpose h mass on the latter earns the actual
invariant hyperplane of paid step-three rows. The full fresh r
block then has zero G, J (cubic seed), and K=A-transpose G masses.
The exact K mass is the surviving f*e*h_p tap, independently of
the two distinct terminal cancellations for h and G. Its
vanishing cancels the four-row compensated donor term, and J
forces the cube of the nonzero reflected clock times its nonzero
signed block weight to vanish.

This exact branch proof does not assert that indices 11 or 12,
other minimum charts, or unrestricted width 18 are impossible.

## Replay

Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
CHAIN.tsv lists the five exact source paths in cold order and
their source hashes. The first three sibling manifests separately
pin the canonical prerequisites; no new public objects beyond the
already checked PenultimateMark and MaximalCut closure are needed.
With the exact public prerequisites and Mathlib on LEAN_PATH:

    set -e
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
      for part in PaidClockBlock FourTail FourTailMass Cut13Census Cut13; do
        m=ERK12WidthEighteenMinimumLiteralRawEight$part
        timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$build/out/$m.olean" "$m.lean"
      done
    )

When starting from already independently checked sibling objects,
compile just Cut13Census and Cut13 in that order. Both exact modules
print only [propext, Classical.choice, Quot.sound] for all five
exported checkpoints. Worker elapsed 1.954 s and 1.142 s; one
nonlogical sequence-focus census lint.
