# Exact sum of local noncore ranks on the original prefix

For actual strict Fin18 with original HasOrder 12 and f6=7, zero-extend the measured physical prefix to the original row type. Its numerical E6 fills the original prefix coordinate room **separately on each fixed original clock**. The actual invariant core restricted to the prefix is still clock-stable and has additive fibre ranks. Consequently the sum of individual local numerical ranks modulo restricted core equals the literal prefix length minus the literal restricted core rank. This does not imply that the whole numerical E6 has independent simultaneous reads on the original prefix.

Direct public imports: ERKNativePrefixZeroExtension, ERK12WidthEighteenActualFibreReads, ERK12WidthEighteenOriginalPrefixBudget, RKCert.ReviewedNative.ClockStableFiberSupport (through published ClockLocalFiberRank and ClockLocalAnnihilator). These public helpers were sourced independently into a private overlay. Direct pinned replay 1.990 s, Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenPrefixFibreRanks.olean" ERK12WidthEighteenPrefixFibreRanks.lean

Both endpoints report only propext, Classical.choice, Quot.sound. No standalone Init proof, global prefix rank claim, or entire width exclusion.
