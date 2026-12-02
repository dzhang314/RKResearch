# Exact original dead columns and the two-unused-column paid crop

Over any field, a retained coordinate outside both affine anchors whose readback advance is exact, and whose retained column is zero, has a genuinely zero entire original column. The literal terminal may contain an extra copy of the retained position, but its physical column is zero and contributes no matrix term.

Separately, two original zero columns whose ordinary weights are opposite can be cropped directly at any paid rooted order through which the two original Butcher weight vectors agree. The proof first zeroes the cancelling weights on original coordinates, preserving each paid elementary weight, and then crops the two dead columns. It neither upgrades a folded tableau's order nor assumes equality of incoming rows. Both bounded Lean 4.36.0 checks passed, standard axioms only.
