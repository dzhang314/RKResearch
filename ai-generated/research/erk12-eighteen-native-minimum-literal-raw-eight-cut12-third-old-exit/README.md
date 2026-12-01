# Excluding the actual cut-12 reuse of the third measured clock

For strict original characteristic-zero Fin18 HasOrder 12 in the
literal last-active axis, pure F6 rank six, entirely-raw F6 chart
with exactly eight internal raw rows, suppose the original third
distinct nonzero living clock occurs at physical index 12, in
zero-based Fin indexing. Neither q=15 nor p=16 can reuse that exact
third measured clock. This does not exclude cut 12 itself, the first
two measured clock reuses, numeric-zero reuse, or cut 11.

If primitive step two is supported inside L, use the already checked
complete no-step-two exit. Otherwise choose one truly quiet fresh
pool. It is precisely the original pair s=13,r=14, and q,p have
different clocks. The second new nonunit whole pool lies in q,p
and earns an actual h or G mark. This makes the distinct older
reuse block quiet at primitive step three. The independent exact
chronology identifies that entire old block as {12,l}; no earlier
allowed peer exists, including physical origin. All actual raw
weights precede that cut. Actual signed block weights and each
individual nonzero normalizer are paid before division.

The exact older block has FOUR original nonunit donor terms
s,r,q,p, not just the three from a fresh block. The two same-clock
s/r reads of h are opposite in their true allowed block. The
four-term old tap is adjusted using that ratio while retaining
s's moment contribution. A nonzero original r/h read, penultimate
h, and distinct r/p clocks give the paid two-row determinant.
The three resulting adjusted moments force the two distinct
block clocks to coincide. There is no step-four output, no
asserted invariant older quotient, and no compensation premise
about an earlier old block.

## Replay

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
CHAIN.tsv lists the five exact cold sources, with the three preceding
sources in their independent packet. PUBLIC_DEPS.tsv lists the exact
earlier published project inputs needed by the final endpoints.
With those and the pinned Mathlib on LEAN_PATH:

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

With the preceding three exact objects already built, compile only
ThirdOldQuietExit then Cut12ThirdOldExit. The final two worker runs
were 2.043 and 1.210 seconds. All three printed endpoints use only
[propext, Classical.choice, Quot.sound], with redundant sequencing
lints only.
