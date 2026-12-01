# Degree-seven zero-anchor five-moment kernel

The two exact fixed-Lobatto rows from ERK12QZeroGradeSevenAliasData
span the five-moment degree-seven kernel after the origin anchor.
The two highest coefficients are removed with determinant 1452;
the residual is X times a degree-at-most-four polynomial and is
detected by the exact native Cauchy moment lemma. At two genuine
fixed roots the first alias dies and the remaining coefficient
cancels by a division-free cross product.

Check ERK12QZeroGradeSevenAliasBasis after the frozen exact Data,
using a single pinned Lean 4.36.0 / Mathlib fc4f59e direct invocation.
Both exported theorem axiom reports are standard-only. The scope
is scalar characteristic zero; the literal order-12 ingress is separate.
