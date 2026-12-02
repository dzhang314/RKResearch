# The 2,399 original graded equations for the thirteen-stage tableau

**Goal.** Fix one pair of roots of the archived degree-eight polynomial and the monic cubic in a characteristic-zero field. Prove that every scalar equation used by the graded construction holds at that *same* pair. The earlier [553-equation theorem](../sdirk-nine-thirteen-graded-arithmetic-native/README.md) proves only that the primitive arithmetic dictionary vanishes there; the forward stage equations, the terminal equations, and the two distinct transpose equations must still be identified with that dictionary. The public Lean endpoint for this step is `RKResearch.Certified.SDIRK9Graded.all_original_zero`. This endpoint does not by itself produce physical real stage coordinates or assert the rooted-tree order of the tableau.

1. **Keep the genuine equations.** A query is indexed by its mathematical role and a finite coordinate: 238 forward/paired multiplication and small-output equations, 902 small-tree products and boundary equations, 70 terminal equations, and 1,189 pulled-back row equations. In the last class the direction matters: on one side the actual stage matrix intervenes, so recording only the multiplication matrix or its transpose would give an incomplete test. The terminal affine coordinate is also retained. See [the role definitions](../../lean/RKCert/ReviewedNative/SDIRK9GradedRoleProgram.lean) and [their dependent finite domains](../../lean/RKCert/ReviewedNative/SDIRK9GradedRoleCoverage.lean).
2. **Prove the dictionary comparison for each role.** The original 641 labels have specified signed rational multiples of 384 shared representatives. Both denominator factors in every degree-two term divide 40,320. With their product cleared, the *actual normalized monomial list* must be a prescribed integer multiple of its primitive identity; some are identically zero. [IndexedRationalReceipt](../../lean/RKCert/ReviewedNative/IndexedRationalReceipt.lean) proves that this comparison implies the original field equation. The only scalar canceled to obtain zero is a power of 40,320 in a characteristic-zero field. The test includes the actual zero representative and handles an out-of-range primitive index by its empty sum. It does not divide by a clock, stage weight, or difference of stage values.
3. **Prove that no query was omitted.** All finite types in the original role signatures are quantified in Lean, including empty types outside the occupied grades. For larger families the source separates two checks: every member of each literal list passes the polynomial comparison, and every admissible semantic query belongs to the combined list. The two 41-query late families also use this split so no invocation needs an extended time budget. Thus neither the table of 2,399 generated names nor a source hash stands in for a completeness proof. [The dispatcher](../../lean/RKCert/ReviewedNative/SDIRK9GradedAllStructure.lean) supplies every field of `CoveredRoles`, and [the final transfer](../../lean/RKCert/ReviewedNative/SDIRK9GradedRoleDischarge.lean) applies the prior native primitive theorem at the same roots. The [fresh consumer](Consumer.lean) imports only the public endpoint. Lean 4.36.0 reports only the standard axioms `propext`, `Classical.choice` and `Quot.sound` for the full field theorem.

## Source and kernel replay

Start with the sibling ledger and compression packets. From this directory (Python 3.11+, python-flint 0.9.0 for the first two scripts):

```sh
d=$(mktemp -d)
python3 -Bu ../sdirk-nine-thirteen-graded-ledger/export.py --emit "$d/full.json.gz" > "$d/ledger.txt"
python3 -Bu ../sdirk-nine-thirteen-graded-compression-recovery/compress.py "$d/full.json.gz" "$d/primitive.json.gz" > "$d/compression.txt"
python3 -Bu regenerate.py "$d/full.json.gz" "$d/primitive.json.gz" > "$d/generated.txt"
cmp "$d/generated.txt" generation-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
```

The final generator is standard-library-only. It reconstructs the dense operand addresses independently of their names, compares the actual normalized monomials, recreates the published source bytes for all three input tables, all 177 literal check pages, all small direct checks and all family collectors. `structure-exact.txt` lists the 224 structural modules in dependency order.

For a cold Lean 4.36.0 check, first rebuild the prior arithmetic object DAG if not already available. `MATHLIB_PATH` contains only the pinned Mathlib and package object roots. Then run the structural proof over those freshly built, separately verified public ancestors:

```sh
bash ../sdirk-nine-thirteen-graded-arithmetic-native/native.sh "$FULL_LEAN_4_36" "$MATHLIB_PATH" "$d/arithmetic" > "$d/arithmetic.txt"
cmp "$d/arithmetic.txt" ../sdirk-nine-thirteen-graded-arithmetic-native/native-exact.txt
bash native.sh "$FULL_LEAN_4_36" "$d/arithmetic" "$MATHLIB_PATH" "$d/roles" > "$d/native.txt"
cmp "$d/native.txt" native-exact.txt
```

A replay directory must start empty. The second script mirrors only the explicitly named primitive ancestor objects into that namespace; it cannot reuse a structural role module or consumer. Both scripts compile serially with one compiler thread and a 30-second limit per source. Warnings, errors and `sorryAx` stop the run. The source generator does not invoke the compiler; the compiler consumes the explicit published declarations, not Python output as a proof axiom.

The final structural modules used 1,546 seconds of serial kernel time in the original run; the largest single check took 24.44 seconds. Budget about 27 minutes for the role phase with the primitive objects present, plus the earlier arithmetic phase if rebuilding from scratch.
