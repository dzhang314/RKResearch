# No three-row ordinary completion of one fixed width-sixteen inlet

Fix the rank-two-defect width-sixteen tableau constructed in the
[preceding packet](../erk12-child4-saved-width16-beta2/README.md), at its certified real root. It carries a beta-2
row \(q_2\) through order ten, with nonzero masses at both
unit stages (physical 11 and 16). Its beta-3 row \(q_3\) through
order nine is zero at both those stages, exactly: stage 11 is
cleared by the product gate, and stage 16 is outside this row.
Only this fixed prefix is being excluded, not other 19-stage
tableaux.

## Two actual profile ranks

Write \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\).
The grade-eight rooted-vector equations have coefficient
rank at most 15: the width-eleven beta-3 row and the distinct
width-fifteen beta-3 row both satisfy the same grade-eight
equations (pad both with zeros to width 16). Their difference
is nonzero at physical stage 15.
On augmenting the coefficient matrix by the beta-1 target,
the verifier finds a \(16\times16\) minor excluding zero
in the full certified interval box:
\[
  -9.1705069951968\cdot10^{-18}\ \pm 7.19\cdot10^{-33}.
\]
The sorted order-eight-or-smaller tree indices are, zero-based,
\(0,1,3,7,16,36,2,84,199,132,37,4,104,169,188,73\);
the selected columns are \(0,\ldots,13,15,16\), where 16 is
the beta-1 target. Thus no beta-1 row through order eight
exists on the fixed prefix.

The grade-nine ordinary coefficient matrix has rank 16.
Its minor uses all columns and zero-based tree indices
\(0,1,3,7,16,36,2,84,199,485,4,314,132,410,247,104\).
The determinant certificate is
\(1.6172935220478\cdot10^{-10}\pm1.62\cdot10^{-25}\).
As a result, the beta-2 and beta-3 rows through order nine
on the fixed sixteen stages are unique.

## Projection past arbitrary stages

For a beta-\(m\) row \(v\) through order \(d\) on a prefix
with one appended stage at clock \(x\), the adjoint \(vA\)
is beta-\((m+1)\) through \(d-1\) and has last coordinate zero.
The leaf identity implies the same order-\((d-1)\) statement
for \(v(I-C)/(m+1)\); the latter has last coordinate zero
if \(x=1\). If \(x\ne1\), the row
\[
  \frac{v(C-xI)+(m+1)vA}{1-x}
\]
has last coordinate zero and is beta-\(m\) through \(d-1\).
These formulas follow by applying the corresponding elementary
weight evaluation to each tree, using
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\).

No beta-1 through order ten is possible on an arbitrary
one-row extension of this fixed prefix: at a nonunit
appended clock the projection gives beta-1 through order
nine on the fixed prefix, which is impossible; at a unit
appended clock the leaf transform gives beta-2 through
order nine on the fixed prefix with zero at each old unit,
contradicting uniqueness of \(q_2\).

Nor can an arbitrary one-row extension have a beta-2 row
through order ten which is zero at every unit stage.
If the appended stage is a unit, its weight is zero so
restriction contradicts uniqueness of \(q_2\).
If that stage is nonunit, apply the nonunit projection.
The adjoint in the numerator is beta-3 through order
nine on the fixed prefix and hence equals \(q_3\). Its
old unit coordinates vanish, as do those of the assumed
beta-2 row, so the projected beta-2 row through order
nine again contradicts uniqueness of \(q_2\).

Now a beta-1 row through order eleven on an arbitrary
two-row extension cannot have a nonunit final clock,
because projection would give beta-1 through order ten
on the one-row extension. It also cannot have unit final
clock, because its leaf transform would give a unit-free
beta-2 through order ten on that one-row extension.
An ordinary 19-stage order-12 extension would give just
such a beta-1 row by taking the adjoint of the output
weights and removing the last coordinate. Therefore no
arbitrary final three rows accomplish that endpoint
while retaining this fixed width-sixteen prefix.

Replay with `python -B verify.py | cmp - replay.txt` with python-flint available.
