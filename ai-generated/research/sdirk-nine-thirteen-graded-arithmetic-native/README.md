# All 553 graded scalar identities in the trusted kernel

Fix a characteristic-zero field and any **simultaneous** roots $q,z$ of the archived degree-eight polynomial and $z^3-6z^2+3z+4$. The [native collector](../../lean/RKCert/ReviewedNative/SDIRK9GradedAllArithmetic.lean) proves that every one of the 553 primitive sums of products in the [graded coefficient reduction](../sdirk-nine-thirteen-graded-compression-recovery/README.md) vanishes at this same pair of roots. It neither chooses embeddings separately nor assumes that the two polynomials are irreducible over the coefficient field. It does not, on its own, prove the original stage equations or the order of the whole tableau.

There are three steps. First reconstruct the 384 shared polynomial representatives from the 641 original scalar labels, and preserve both indices and the integer multiplier of every surviving product. Then pay the 553 literal integer-polynomial windows in 103 separate Lean modules, using the [degree-eight / monic cubic arithmetic proof](../sdirk-nine-thirteen-dual-axis-native/README.md). Finally concatenate the checked windows and prove that their **actual monomial lists**, not only their count or hashes, match the indexed dictionary at every index in `Fin 553`. The collector also handles out-of-range natural indices explicitly: their dictionary entry is the zero sum. Only integer-polynomial identities and the two root equations are used. No native evaluator, external computation or recorded hash is used as a proof axiom.

The [fresh consumer](Consumer.lean) independently imports the collector by its public module name. Lean 4.36.0 reports just `propext` for the two finite Boolean theorems; the resulting field identity uses `propext`, `Classical.choice` and `Quot.sound`. The entire upper-bound proof is a separate task: the dense original stage, boundary and transpose identities must still be connected to the paid dictionary and the rooted-tree semantics.

## Cold replay

Apply the sibling [compression packet](../sdirk-nine-thirteen-graded-compression-recovery/README.md) first. From this directory, using Python 3.11+ and python-flint 0.9.0 for the first two commands:

```sh
d=$(mktemp -d)
python3 -Bu ../sdirk-nine-thirteen-graded-ledger/export.py --emit "$d/full.json.gz" > "$d/full.txt"
python3 -Bu ../sdirk-nine-thirteen-graded-compression-recovery/compress.py "$d/full.json.gz" "$d/primitive.json.gz" > "$d/compress.txt"
python3 -Bu regenerate.py --check "$d/full.json.gz" "$d/primitive.json.gz" > "$d/generated.txt"
cmp "$d/generated.txt" generation-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
```

`regenerate.py` uses only the standard library. For a complete independent kernel replay use the pinned project Lean 4.36.0 executable and a colon-separated path of pinned Mathlib/package object directories only:

```sh
bash native.sh "$FULL_LEAN_4_36" "$MATHLIB_PATH" "$d/clean" > "$d/native.txt"
cmp "$d/native.txt" native-exact.txt
```

The build directory must be absent or empty. The script compiles all 12 public arithmetic dependencies as well as the new modules, always with one compiler thread and a hard 30-second timeout per file. It does not restore or build Mathlib. Each clean pass writes a separate replay log in the build directory; source errors, warnings or `sorryAx` stop immediately. Allow roughly six minutes for the complete serial kernel replay with the package cache present. Source generation and the full native replay are independent: Lean consumes the explicit published declarations.
