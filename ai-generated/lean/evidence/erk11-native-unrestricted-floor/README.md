# Unrestricted native 17-stage floor at explicit order eleven

The end-to-end declaration is `RKResearch.Certified.Graded.ERK11BudgetFive.order_eleven_at_least_seventeen`. It takes only a strictly lower triangular tableau and the repository's reviewed `RKResearch.HasOrder 11`; it returns `17 ≤ s`. It holds over any characteristic-zero field and has an explicit real specialization. No sign, clock-visibility, reduced-stage, or simplifying condition is an input. This is the lower half of the exact real minimum; the separate 17-stage construction is not certified by this packet.

The earlier `erk11-native-floor-bridges`, `erk11-native-penultimate`, and `erk11-native-clock-delay` packets supply the genuine starting rank, early ten-row decoder, full budget-five penultimate vanishing, and exhaustive three-way actual clock chart. This final packet closes all branches:

1. Exact grouped detector responses include the endpoint clock, unlike the positive-tap visibility test. Placing the original positively visible late column in a clock-invariant component would kill it. Vandermonde then forces one distinct measured clock and a nonzero detector coefficient in *every* available physical tail slot. In a five-slot chart the sixth slot is explicitly excluded from the detector, not dropped from the tableau.
2. Multiplying the original native vector successively by literal `(Y-yⱼ)` yields Newton columns without choosing extra interpolation coefficients. An actual late column with its first available slot removed is detected by the smaller Vandermonde system. This proves that each actual stage-matrix action is a scalar shift, with an auxiliary final coordinate only when the endpoint marking permits it. The unmarked invariant hyperplane has the real final coordinate as its only possible terminal advance, and that coefficient is not treated as virtual.
3. Each one-clock word is paid in exact rooted grade `5+j`, with cost `m+k+1`. The recursive chain retains all zero shifts. A stopped single-detector chain has its actual next weight on a prefix of eleven rows. A full chain has its shifts forced by penultimate vanishing; the true commutator then kills all interior Newton reads. A literal row update cancels the last detector slot and every later-than-first Newton column, leaving another exact output on the first eleven physical rows.
4. Both short rows retain weighted exactness through rooted size nine; Lean independently proves they require at least twelve rows for shifts 0, 1, and 2. Its degree-four Beta moment inverse, weighted reverse rank, and last-active endpoint refund are all on actual order data, not assumed as external theorems.
5. In the invariant hyperplane, a nonzero true final advance forces a nonzero penultimate read. A zero final advance instead forces two different chronological detector sites to be endpoint clocks. Both are contradictions. The floor follows by excluding all three literal sixteen-stage alternatives in the preceding packet.

## Reproduce

After placing all four packet components under `ai-generated/lean`, from that directory:

```sh
lake build RKCert.ReviewedNative.ERK11RealStageFloor
lake env lean evidence/erk11-native-unrestricted-floor/Audit.lean
sha256sum -c evidence/erk11-native-unrestricted-floor/SHA256SUMS
```

The repository's reviewed target uses Lean 4.36.0 with pinned Mathlib. The stored `verified.txt` independently records the kernel axiom audit for the symbolic rooted tree and real statements, as well as the intermediate case verdicts.
