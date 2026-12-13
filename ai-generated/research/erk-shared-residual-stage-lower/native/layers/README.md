# Lean proof of the ordinary explicit stage bound with large-order terms

Let \(p\ge14\). An explicit Runge–Kutta tableau of ordinary rooted order \(p\) over any nonzero commutative ring with identity has at least
\[
  2p-5+\sum_{\substack{k\ge3\\8k^2\le p+2}}(p+4-8k^2)
\]
stages. The hypotheses are strict lower triangularity and the denominator-cleared rooted-tree order conditions. No characteristic-zero or integral-domain assumption is made on the coefficient ring. The earlier \(2p-6\) endpoint for \(p\ge12\) is unchanged. The enhanced theorem is for ordinary order; it does not certify the separate weighted-order theorem or the optimized uniform coefficient of the written proof.

The endpoint is **RKResearch.Certified.Graded.ForwardPaid.order_two_mul_sub_five_add_layer_extra_le_stages_ring** in [RKPaidLayerStageBound.lean](RKPaidLayerStageBound.lean). The same file states the field version. The [typed audit](AuditPaidLayerStageBound.lean) checks the stage floors \(23,137,887\) at orders \(14,70,256\), respectively, over both fields and nonzero commutative unital rings.

The generic matrix step uses the derivative and clock shifts on a finite band. Bounds on two displacement ranks force at least \(k\) new dimensions when a band of degree \(4k^2-1\) is available. The lower-rank argument chooses paired kernel vectors on consecutive blocks; multiplying by complementary clock polynomials makes their matrix triangular with nonzero diagonal. This uses no rational functions and allows repeated clocks. The ordinary order conditions supply the band, and a single finite-sum count charges every usable grade at both forward cuts. The old bounds use the same reverse count and the same maximal-ideal transfer.

## Reproduction

[The source ledger](RING-BUILD.tsv) records each exact first-party source once in topological build order, including the enhanced audit. With Lean **4.36.0** (compiler commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, copy sources to their module paths in an isolated directory, check each SHA-256, and compile in ledger order with its output directory first on LEAN_PATH. The archived [4.36.0 dependency lock](../../../../release-compatibility-b083e10/locks/v4.36.0) records the full package revisions. Replay **RKCert.ReviewedNative.Chronological.LargeBandRank**, **RKPaidLayerStageBound**, and **AuditPaidLayerStageBound** in separate leanchecker --verbose invocations. The axiom audit reports only propext, Classical.choice, and Quot.sound. This packet does not claim a build on any other Lean version.

Historical reproducibility is independent of the current sources: see the original [\(2p-6\) proof at affb3db](https://github.com/dzhang314/RKResearch/tree/affb3db6951abb4e34123ce178ecbd3a13614dc0/ai-generated/research/erk-shared-residual-stage-lower/native) and the [ordinary linear \(2p-5\) proof at 6d4a33a](https://github.com/dzhang314/RKResearch/tree/6d4a33a77f5fbc66eeafffc42f9cfc27873de486/ai-generated/research/erk-shared-residual-stage-lower/native/plus-one). Their source ledgers and receipts are retained unchanged. [Written proof and further scope](../../README.md).
