# Lean certificate for the one-gap ERK stage bound

Let \(p\ge14\). Every strictly explicit order-\(p\) Runge–Kutta tableau over a nonzero commutative ring with identity has at least
\[
  2p-5+\sum_{\substack{k\ge3\\8k^2-4k\le p}} \bigl(p+2-(8k^2-4k)\bigr)
\]
stages. This is ordinary denominator-cleared rooted order. The previous linear and large-window statements are unchanged; the latter now follows by weakening this bound. The audited stage floors at orders 60, 70, and 256 are **117, 147, and 929**, respectively, over both fields and the stated rings.

[The endpoint](RKPaidLayerStageBound.lean) is **RKResearch.Certified.Graded.ForwardPaid.order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring**. The [audit](AuditPaidLayerStageBound.lean) checks the old and new bounds in both coefficient domains. The separate weighted extension remains written, not Lean-verified.

The [mathematical argument](../../rk-erk-one-gap-window.md) saves one rank at each cut by leaving one unused coordinate. The ungapped and gapped matrix statements reuse one block construction, one kernel argument, and one polynomial pairing. The two stage bounds use one reverse count and one ring-to-field transfer. The prefix-order lemma now lives with the other prefix identities, while its former theorem name remains available; the active build consequently no longer imports the specialized terminal-capacity module.

## Replay

[The ledger](RING-BUILD.tsv) lists the 72 exact first-party sources, including the typed audit, in dependency order. Use pinned Lean **4.36.0** (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and the [archived package lock](../../../../release-compatibility-b083e10/locks/v4.36.0). Copy each source to its module path, verify its SHA-256, and compile in order with a fresh first-party output directory first on LEAN_PATH. Run the five targets in [kernel-replay.txt](kernel-replay.txt) in separate leanchecker --verbose invocations. The [axiom audit](axioms.txt) reports only propext, Classical.choice, and Quot.sound. This replay does not establish compatibility of the strengthened proof on other Lean versions.

Do not mix earlier and current versions of the same module in one output directory. The original [large-window certificate](https://github.com/dzhang314/RKResearch/tree/19dfa3f24623ad1cf3a3c5204c157f29810745fc/ai-generated/research/erk-shared-residual-stage-lower/native/layers) and its [two-version portability check](https://github.com/dzhang314/RKResearch/tree/2d9f48c6084521357c9e6c876f9747eeac21c665/ai-generated/research/erk-shared-residual-stage-lower/native/layers/compat) remain reproducible at their pinned commits.
