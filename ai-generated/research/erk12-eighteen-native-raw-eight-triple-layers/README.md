# Kernel-checked components of the width-18 cut-11 interval calculation

Under `BASELINE.txt`, the only external module is the public exact source pinned in `PUBLIC_DEPS.tsv`. Compile these module-style Lean files in `ORDER.txt` order with the pinned module on LEAN_PATH. All four sources were accepted by standalone Lean 4.36.0 using -j1 -M2200 and the default recursion and heartbeat limits. The first log is the complete successful Arithmetic segment of its original multi-file attempt; that attempt then failed on an obsolete, unsegmented determinant proof, which this packet does not contain. The second log records the three accepted receipt layers. There is no executable-evaluation axiom, plugin, or external oracle: the literal interval equalities use kernel-reduced `decide`.

The fixed layer computes clock powers and integer polynomial coefficients. Cardinal receipts identify the interval primitives at pairs of fixed boxes. Cross receipts give the possible leading cross terms for two scores. They do not by themselves certify any of the sixty forward determinants, exclude a cut, or improve a stage bound.

Replay with `LEAN` set to the distribution's Lean executable, and `LEAN_PATH` already containing the pinned public module:

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt
