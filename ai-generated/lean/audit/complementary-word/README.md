# Paired forward and backward rank bounds for DIRK

The same missing diagonal entries can limit rank growth in both
directions. The [common support cut](../../RKCert/ReviewedNative/ComplementaryCut.lean)
bounds the sum of the two nullities by the number of zero diagonal
entries, instead of charging that number to each direction separately.
The [rank step](../../RKCert/ReviewedNative/ACWordComplementaryStep.lean)
uses the existing reflected moments and forward word-image theorem.

The [finite sum](../../RKCert/ReviewedNative/ACWordComplementarySum.lean)
adds rank gains over disjoint grade intervals and does not require a
grid search. The [mixed schedule](../../RKCert/ReviewedNative/Chronological/ComplementaryPath.lean)
checks 96 specified moves: 52 paired increments contribute 3,561
dimensions, and 22 individual steps in each direction contribute 59
each. Adding 129 from the middle gives **3,808 stages** for a lower
triangular tableau of linear word order 256 with at most 78 zero
diagonal entries over a field. The simpler closed-form paired schedule
gives 3,342. The previous formal bound under the same cap was 1,353.

Both bounds extend to nonzero commutative rings if all but at most 78
diagonal entries are units. The former parity bound and the new
bounds use the same reduction to a residue field. These are
conditional results; the unconditional order-256 bound is unchanged.

At ordinary order 12 with a last active stage at clock one and
zero diagonal, the [terminal rank theorem](../../RKCert/ReviewedNative/DIRKOrderTwelveTerminalRank.lean)
gives \(s+Z\ge19+f_2^++f_2^-\), where \(f_2^\pm\) are the
forward and reverse word defect dimensions. The terminal condition
is a hypothesis here, not a consequence of the width. The separate
[width-15 certificate](../../RKCert/ReviewedNative/DIRKOrderTwelveTerminalCutCharZero.lean)
supplies that anchor via the equality frame and grade-six surplus.
It certifies four zero diagonals, or five when C(2) fails, over
characteristic-zero fields; the generic wrapper takes the grade-six
surplus as a hypothesis.

The [written analysis](../../../research/DIRK-COMPLEMENTARY-ZERO-COUNT.md)
explains how to discover good schedules. Lean checks the specified
moves, not that the schedule is optimal.

The [orthogonal crossing tests](../../RKCert/ReviewedNative/ACWordComplementaryCut.lean)
also admit a one-grade extension in either direction: a literal
zero first row or an initial block containing every explicit
clock-zero stage supplies the corresponding rank increment.
Under both endpoint hypotheses the same path checker now certifies
**3,828 stages** at word order 256 with at most 78 zero diagonal
entries over a field. The fixed path earns 3,699 plus the same
129 from the middle; its last rear move earns zero by monotonicity.
This certificate does not add an unrestricted or general-ring claim.

Using the corresponding pinned Lean and Mathlib from `ai-generated/lean`:

```sh
lake build RKCert.ReviewedNative.Chronological.ComplementaryPath \
  RKCert.ReviewedNative.DIRKOrderTwelveTerminalCutCharZero
for f in audit/complementary-word/Audit*.lean; do
  lake env lean -DwarningAsError=true "$f"
done
```

Lean 4.34.1 and 4.36.0 checked all four audits with warnings treated as
errors. Their output agrees byte for byte. The [receipt](REPLAY.json)
pins the checked sources and audit logs. The mixed schedule's arithmetic
receipt uses no axioms; the geometric theorems use only standard axioms.
