# Exact original raw-predecessor stage floor at an honest first receiver

In an original strict explicit field tableau, suppose all true homogeneous pure defects through grade q vanish at the stages with nonzero original output weight. Let i be the first such stage with nonzero actual abscissa. Then the number of original nonorigin zero-weight predecessors of i, plus one, is at least the published uniform ERK stage floor for order q. The tracked finset counts exactly {j : j≠0, j<i, b j=0}. This is a physical predecessor bound, not a claim about numerical abscissae being distinct.

The normalized strict predecessor matrix has ordinary order q at its actual receiver weights by the reviewed graded receiver theorem. At every earlier living zero-clock stage, every original rooted weight through order q equals its value at literal origin: the leaf is constant, and a nonleaf has normalized weight equal to the appropriate positive power of the zero clock. The forest factorial is invertible in characteristic zero. Strictness makes the original origin the earliest representative of this entire class. The compression theorem preserves each rooted weight before taking its exact output; it makes no merges between distinct internal raw indices. Origin is retained even if its original output weight is zero.

The exact surviving label set is origin plus the internal raw predecessors; the candidate accordingly earns the original stage count bound. No tableau order beyond the normalized receiver is assumed. Both checking targets print only propext, Classical.choice, Quot.sound. The public reviewed dependencies are in PUBLIC_DEPS.tsv.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
