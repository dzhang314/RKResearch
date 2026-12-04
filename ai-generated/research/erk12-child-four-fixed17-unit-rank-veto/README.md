# No unrestricted two-row continuation of one fixed inlet

Fix the real 17-stage tableau constructed in the adjacent
child-four-unit-width17-beta2 packet. The supporting rank certificate
uses only that tableau, and this result does not exclude other
19-stage explicit Runge–Kutta methods.

Let \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\) and
\(\ell_m(X^k)=k!/(k+m+1)!\). A beta-\(m\) row through order \(d\)
means a row \(q\) satisfying \(qF_t=\ell_m(X^{|t|-1})\)
for every \(|t|\le d\). As usual \(C\) is the diagonal matrix of
the stage abscissae. Multiplication of \(F_t\) by \(C\) attaches
a leaf at its root, and \(F_{[t]}=|t|AF_t\). Also
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\).

## Uniqueness on the 17 fixed rows

The original grade-nine weight vectors span the 17-dimensional
stage space. The verifier uses all 486 rooted trees through
order nine, sorted within each order, and checks the determinant
on the following zero-based indices:
\[
0,1,3,7,16,36,84,2,199,17,485,314,457,247,410,73,188.
\]
The determinant of the normalized weight vectors is enclosed by
\(1.29951129900\cdot10^{-31}\) with radius at most \(1.24\cdot10^{-43}\),
so is nonzero. The corresponding unscaled weight vectors are also
linearly independent because the normalization factors are nonzero.

Consequently the beta-2 row through order nine is unique,
and from the construction it has nonzero masses at both unit abscissae
(physical stages 12 and 17). In particular a beta-1 row \(r\) through
order ten cannot exist on these 17 rows: \(r(I-C)/2\) would be the beta-2
row through order nine, but is zero at each unit coordinate.

## An arbitrary eighteenth row

Suppose an arbitrary explicit stage at clock \(x\) is appended, with
a beta-1 row \(\widetilde r\) through order eleven. Its adjoint row
\(\widetilde r\widetilde A\) vanishes at the last coordinate and is
beta-2 through order ten by the unary-root conditions. By uniqueness
its restriction to the first seventeen stages is exactly the prior
beta-2 row \(q_2\). Write the same \(q_2\) with zero appended coordinate.

If \(x=1\), then \(\widetilde r(I-\widetilde C)/2\) is beta-2 through
order ten and also has zero terminal coordinate, so equals \(q_2\)
by uniqueness. Its zero old unit coordinates contradict the nonzero
ones of \(q_2\).

If \(x\ne1\), the row
\[
\frac{\widetilde r(\widetilde C-xI)+2q_2}{1-x}
\]
has zero terminal coordinate, and is beta-1 through order ten: apply
the leaf extension and the identity
\(\ell_1((X-x)f)+2\ell_2(f)=(1-x)\ell_1(f)\).
This contradicts the just-proved impossibility on the fixed prefix.
No restrictions on the eighteenth row, its weight, or its abscissa
are assumed.

An ordinary order-twelve 19-stage tableau extending the fixed prefix
would give precisely such a beta-1 row through order eleven on its
first eighteen stages by taking the adjoint of its output weights.
Therefore it does not exist on this fixed prefix, even with both
final stage rows and all output weights arbitrary.
