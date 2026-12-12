# Unit test for the separate center-one candidate scale

Use the verified output directory from the [parent replay](../README.md) as `witness`.
Run from the repository root:

~~~sh
p=ai-generated/research/sdirk8-center-one-i38-exact-witness/scale
(cd "$p" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s \
  python3 -I -B "$p/scale-d-residue.py" "$PWD" "$witness/receipt.json" \
    "$witness/SDIRK8CleanOpeningArchiveVerticalCenter1I38CandidateData.lean" "$tmp/out")
diff -u "$p/receipt.json" "$tmp/out/receipt.json"
sha256sum "$tmp/out/"*.lean
~~~

The expected candidate data hash is recorded in the receipt. This is a
three-division calculation in the oriented residue field, not a native Lean
unit proof or an identification of the candidate scale with the actual
diagonal derivative.
