# Lean-native sparse top-spine p+1 stage obstruction

**Verified on Lean 4.36.0.** For every integer \(p\ge5\), an ordinary explicit RK tableau over a nonzero commutative unital ring cannot satisfy an order-\(p\) condition set of only linear size with at most \(p\) stages.

The sufficient set consists of the trees whose Butcher weight vectors are
\[
            A^r C^j A^k\mathbf1,\qquad
            0\le j\le3,\quad p-3\le r+j+k+1\le p.
\]
Here \(C=\operatorname{diag}(A\mathbf1)\); the three integers \(r,j,k\) are nonnegative. There are at most \(16p\) triples before removing repeated trees. Neither division in the ring, characteristic-zero hypotheses, residue-field reduction, nor ordering is used.

The exact ordinary \(p+1\) floor itself was already known. This proof sharply reduces the order-condition set and supplies a reusable unconditional rank-one identity for localized input/output stage supports. The written proof appears in [the short ring corollary](../erk-near-order-absolute-output-path/exact-ring-corollary-short.md).

## Public theorem interfaces

The reviewed rooted-tree API in RKResearch has the following declarations, defined in the AI-generated module RKCert.NearOrder.ExactSpineReviewed:

- RKResearch.FiniteRootedTree.spineTree: the reviewed tree constructor corresponding to the three powers above.
- RKResearch.HasTopSpineOrder: the indicated sparse denominator-cleared conditions.
- RKResearch.ERK.topSpine_stage_bound: \(p+1\le s\) under those sparse conditions, strict lower triangularity, and \(p\ge5\).
- RKResearch.ERK.order_stage_bound_via_spines: full order as an immediate corollary.

The internal counterparts RKCert.NearOrder.explicit_topSpine_stage_bound and explicit_order_spine_bound are likewise checked. The bridge is an equivalence of the two formal rooted-tree representations, not a stronger scalar hypothesis.

## Proof architecture

1. Strict lower triangularity forces the first \(n\) entries of \(A^n\mathbf1\) to vanish. At \(p\) stages, the complete chain order condition forces \(p!\) and \(c_2=a_{21}\) to be units.
2. For a localized window of length two or three, input support beginning at stage \(i\), output support ending at \(m\), and polynomial masks give a rank-one adjacent-path identity \(PQ=JL\). It is valid for every commutative ring, even if a path factor vanishes.
3. The exact spine moments evaluate the four terms. The degree-two defect is \(p\,c_i(c_{i+2}-1)\). The degree-three defect simplifies to \(pi\,c_i(c_{i+3}-1)\) after the intermediate degree-two identity. Cancelling the established units gives \(c_4=c_5=1\), and induction gives \(c_j=1\) for all \(j\ge4\).
4. The vector \(A^{p-2}\mathbf1\) sees only the final two stages, so \(p!\mathbf b^T(C-I)A^{p-2}\mathbf1=0\). Its two exact moments instead differ by \(-1\), a contradiction in a nonzero ring.

## Modules and verification

The six proof modules are ExactSpineScalar (raw scalar identities and ring-unit chronology), ExactSpineTree (tree factorial/weight bridge, rising integer products), Support (arbitrary semiring path support and minors), ExactSpineWindow (effective row and masks), ExactSpineObstruction (exact window evaluations and stage bound), and ExactSpineReviewed (public reviewed interface). They are module-style sources under ai-generated/lean/RKCert/NearOrder/. The separate ExactSpineAxiomCheck imports and checks the endpoints.

All seven new sources compiled under the pinned Lean 4.36.0 binary, in an isolated output directory, with explicit serial dependencies. The largest successful final new module required 3.171 seconds and about 1.32 GB peak RSS. Every invocation was capped at 30 seconds and 3 GiB RSS, and there were no concurrent compiler processes. Intermediate tactic errors were corrected before sealing. The complete compilation receipts include the unsuccessful preliminary invocations, while axioms.txt records the final successful audit.

All six checked endpoint declarations depend only on propext, Classical.choice, and Quot.sound. There are no sorry, admit, or new axioms in the proof sources. The mathematical argument was independently audited before compilation. Lean 4.34.1/4.37 RC were not installed or tested in this run; compatibility with them is not claimed as verified. Some old theorem names retained for earlier-version compatibility produce deprecation warnings under 4.36.

The source/dependency hashes are separate from the evidence manifest so that each source remains published in exactly one place. To replay from the canonical repository directory, with the pinned Lean and Mathlib artifacts available:

```sh
sha256sum -c SOURCES.sha256
sha256sum -c INPUTS.sha256
python3 replay.py
```

Set `LEAN=/path/to/lean` if the pinned binary is not on PATH. The replay builds only the listed modules in a temporary overlay and emits the axiom audit.
