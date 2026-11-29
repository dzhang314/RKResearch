# All ninety causal normalized reverse reads of the real DIRK13 tableau

`RKResearch.Certified.Graded.DIRK13Tail.actual_reverse_reads` constructs
the actual ten physical reverse rows over the reals, before the signed
weighted transpose and restoration. They are lower triangular **in
reverse chronology**. The theorem checks all nine literal features
`1,Y,…,Y⁵,g,h,Yh` on every one of the ten rows. The same selected real
common root and actual four density-root geometry are used throughout.

The [first six physical rows](../../lean/RKCert/ReviewedNative/DIRK13HermiteReversePrefix.lean)
are used literally. The next two rows come from the
[guarded real tap solves](../dirk13-eighteen-native-physical-guards/README.md);
the [exact exterior identities](../dirk13-eighteen-native-tail-reads/README.md)
pay the two remaining reads for row seven and the one remaining
read for row eight. Rows nine and ten use all nine real targets on
the first nine columns, and all unused physical taps are zero.
The repeated clock occurs twice in physical order, not as two
distinct abscissae.

This theorem still precedes weighted transposition, restoration,
the actual old bank, and the final eighteen-stage rooted-order proof.
It does not assume a target equality from any unchecked root.

## Replay

With pinned Lean 4.36.0 / Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, put checked
`D13TailReads` and its dependencies, plus repo
`RKCert.ReviewedNative.DIRK13HermiteReversePrefix`, on `LEAN_PATH`.
Then run:

```sh
lean -j1 -M4400 -o /tmp/D13ReverseLiteral.olean D13ReverseLiteral.lean
```

The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`
for `actual_reverse_reads`.
