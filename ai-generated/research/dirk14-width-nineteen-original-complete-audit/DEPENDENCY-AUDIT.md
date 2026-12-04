# Dependency audit

The width-nineteen dispatcher starts with the original tableau, uses the paid stage-order and rank splits, and exhausts all four possible positions for the double rank gain. Padding handles smaller widths separately. The dispatcher is a written proof using exact arithmetic at its leaves, not a single Lean theorem.

The two dispatcher replays check its direct inputs and case ledger. A separate transitive audit checked 634 manifests (3,874 entries). It found 18 historical references whose target manifests had changed. Nine were references in §3 of the old full-eleven dispatcher, which is no longer invoked: its §§1–2 supply the rank and shared-space ingress, and the current complete M4/M5 endpoints independently supply the exits. Three active edges were checked against recovered historical manifests: one to the rank-three fifth ingress and two to the invariant fourth/five-head result. Their current mathematical write-ups and arithmetic replays are byte-identical to the historical versions; only Lean module headers changed.

Six active historical manifest hashes could not be recovered. The current mathematical inputs were checked against the actual hypotheses and formulas used in the transfers, as follows. This is revalidation, not recovery of six byte-identical historical manifests.

| Current input (directory suffix) | What is used in the transfer |
| :-- | :-- |
| `m5-two-two-zero-pool-unsaturated-exclusion` | Only the §2 unsaturated fourth geometry: the noninvariant two-stage first appearance, the sum of the fourth space with its image under the abscissa matrix, and the genuine fourth vector. The required independence is established with the actual sixth space; the old zero-pool census is not invoked. |
| `m4-rank-three-two-core-high-head-exclusion` | The quartic identity and the five root contacts, both rederived on the missing clean sites. |
| `m4-rank-three-corefree-minimal-prefix` | Actual grade-five annihilation and the two prefix integral constraints. |
| `m4-rank-three-corefree-four-head-pencil-exclusion` | First-three cubic and common exterior ratios; no ratio at the shared clock is used. |
| `m4-rank-three-corefree-exactly-five-heads` | For a first appearance at stage six or later, caps (1,2) and the same five-column determinant. |
| `m4-rank-three-corefree-two-core-exclusion` | For a first appearance at stage five, caps (2,2,3), the same quartic factor and the same quadratic constraint. |

The current parents' exact arithmetic was replayed against their published receipts. Separately, both modes of each of the two unsaturated transfers were replayed with only the changed dependency hashes updated in a temporary copy; their mathematical outputs match the archived verification and arithmetic transcripts. Both invariant transfers were also replayed against their recovered historical inputs. No historical packet was modified.
