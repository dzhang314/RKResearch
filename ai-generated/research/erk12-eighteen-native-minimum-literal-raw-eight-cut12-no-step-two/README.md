# Actual cut-12 exit when primitive step two lies in the allowed dual

For strict original Fin18 HasOrder 12 over a characteristic-zero
field, assume pure F6 rank six, a true last-active E6 coordinate axis,
entirely raw F6, and exactly eight original internal raw coordinates.
At actual third distinct nonzero living clock index 12, this theorem
excludes the branch where primitiveBack2 is contained in the allowed
dual L. Physical origin is allowed even if its original weight is
zero. The branch with a genuine primitive step-two row outside L,
and all of cut 11, are not excluded by this packet.

The exact original grid and chronology leave two new nonunit scores
after the cut, together with the unique unit at physical terminal.
Each whole original allowed pool for these scores lies in 13–16
and has nonzero actual signed weight. Since step two lies in L,
every h and G=A-transpose h allowed block mass is zero. Neither
fresh block can fit in q,p by the paid late-pair mark test, so the
two different complete blocks must use s=13 and r=14 separately.
Thus one whole block includes s and the other starts at r, with
possible q,p peers retained. A reused earlier class is never
substituted for a fresh block.

The independently proved actual normalized no-step-two result
applies. It uses a nonzero step-three K mass from literal
four-tail compensation; the K/quartic seed block masses have an
exact rank-one minor modulo L. No invariance of the proper
rank-four sum is asserted. The three adjusted moment identities
force a^2*(a-z)^2=0 on the distinct nonunit reflected clocks,
with all factors and denominators accounted for in the original
tableau. No step-four output or action beyond the relative-rank
upper bound is used.

## Replay

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
CHAIN.tsv specifies eight exact sources in cold dependency order.
The published boundary includes the earlier Cut13 census, paid
clock-block proof, and four-tail mass module; direct canonical
hashes are recorded in the earlier per-source packets. With
those public objects and exact Mathlib on LEAN_PATH:

    set -e
    CHAIN="$PWD/CHAIN.tsv"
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
      while IFS="$(printf '\t')" read -r file digest; do
        f=${file##*/}
        m=${f%.lean}
        timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$build/out/$m.olean" "$f"
      done < "$CHAIN"
    )

Set CHAIN to the absolute path of this packet's CHAIN.tsv before
entering the replay subshell, or compile just Cut12Fresh and
Cut12NoStepTwo if the six earlier exact objects are already built.

All three printed endpoints in the two final sources print
[propext, Classical.choice, Quot.sound]. Worker elapsed
1.958 and 1.051 seconds; only harmless Fresh sequencing lints.
