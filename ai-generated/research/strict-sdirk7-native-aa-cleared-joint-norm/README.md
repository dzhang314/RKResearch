# Strict SDIRK7 A/A: cleared physical pencil and a two-generator joint ideal

This packet is the native structural transfer from the guarded original
`HasOrder 7` tableau to the finite geometric obstruction. It also gives
an independent exact arithmetic replay on the complete mod-101 residue
projection, with a smaller target than a simultaneous pencil-rank search.
There is no reverse-order assumption, positivity premise, integral-real
point premise, or compiler receipt in these new structural lemmas.

## Literal clearing and an orientation-free scalar

For one bank let \(x_i\) be its three literal physical clocks,
\(h_i=2H_s(1+i s)\) its unnormalized seed reads, and \(h_*=2H_s(1)\).
Let \(d_i=(x_i-x_j)(x_i-x_k)\) be the cardinal denominators.
A common denominator is \(\Delta=(\prod_i d_i)h_*\prod_i h_i\).
The actual guarded A/A tableau supplies the individual nonzero
denominators used to derive this identity; there is no step that also
divides an unknown tableau or residue minor by \(\Delta\).

For index \(i\), the cleared coefficient contribution consists of
\(\prod_{j\ne i}d_j\,\prod_{j\ne i}h_j\), the unnormalized cardinal
coefficient, and \(h_i^2\) for the seed column or \(L_j(x_i)h_*^2\)
for a Legendre column. This formula is over any commutative ring.
`aaPolyMinorCoeffs_eq` proves that all nine coefficient rows of the
literal affine pencil have just been multiplied by the **square** of
the product of the two bank denominators. It does not recover an
approximate interpolant. `aaPolyRows_vanish` therefore keeps the
actual common coefficient vector \((1,\sigma,\sigma^2)\).

Choose the three rows with column pair \((0,1)\) and coefficient
pairs \((0,1),(0,2),(1,2)\). Let their determinant be \(m\), evaluated
in the whole quadratic algebra with \(U^2=SU-W\) and \(V=S-U\).
If \(m=a+bU\), put \(N=a^2+Sab+Wb^2\).
An actual zero orientation kills \(N\) without extracting a square
root, dividing by a discriminant, or losing a repeated spacing.
`aaChosenPencilNorm_of_rows` proves this with just standard axioms,
and `aaChosenPencilNorm_map` proves functoriality for the integral
coefficient expression.

The smaller joint residue test uses
\[
   K_{\text{joint}}=4P_{\text{bare}}+N.
\]
Both summands are zero at the actual physical point. The exact
reconstructed \(F,H,Q\) integers are compared to the literal Lean
tables in the replay. It uses the **actual** fourfold bare table
(54 nonzero coefficients), not the old deflation polynomial of higher
degree in \(Z\). The replay checks the native Legendre coefficient table
against the independently derived contact up to a scalar unit mod 101
and uses the actual native table for optional three-way checks.

## Exact finite target

Let the degree-1757 monic residue projection be the polynomial in
the [separate normalization packet](../strict-sdirk7-native-aa-mod101-normalization/README.md).
The script `check-joint-geometry.py` recomputes that projection, confirms
the complete squarefree factor product, and checks **all** 17 components.
On each base residue field \(E\):

1. The exact Euclidean identity \(A F+B H=Z-Z_*\)
   is checked, with literal degrees 30 and 92. Thus in
   \(E[Z]/F\), quotienting by \(H\) is exactly specialization at the
   single \(Z_*\). This is not an overlap of projected roots.
2. The leading-in-\(W\) coefficient of \(Q\) is already a unit in the
   **larger** \(E[Z]/F\), since its exact gcd with \(F\) is one. In
   particular, substituting \(Z_*\) yields a genuine width-three
   quotient, with no vanished leading coefficients.
3. Evaluate the same cleared determinant in the formal quadratic
   algebra over \(E[W]\), take the norm, and check an exact inverse of
   \(K_{\text{joint}}\) in the **whole cubic** \(E[W]/Q(Z_*,S,W)\).
   All 17 inverses pass. This smaller test does not split the clock
   quadratic, enumerate surviving \(W\) fibers, or require an
   irreducible \(W\) cubic.
4. As a separate cross-check the three-way exact Bézout identity for
   \(Q,4P_{\text{bare}},D\) kills nine fibers outright, with precisely
   one retained \(W\) on each of the other eight. The same first three
   physical rows have unit determinant in the **whole** \(U/V\)
   quadratic algebra, including the three split cases. This extra
   census is not used in the simpler cubic-unit proof.

`aaTwoGenerator_span_top_of_quotient_unit` proves the abstract assembly
from the finite side: if quotienting by \(H\) yields a unit
\(K_{\text{joint}}\), the ideal \((H,K_{\text{joint}})\) is the unit
ideal. It only requires surjectivity and that the kernel is contained in
the singleton ideal \((H)\). The inverse relation is lifted and its
error lies in \((H)\). The extra coordinate \(U\) is consequently
unnecessary in an exact integral finite-free model.

## Original order and compiler boundary

The original-order theorem
`actual_guarded_AA_no_order_of_fractional_cubic_unit` derives exact
zeros of \(H,K_{\text{joint}}\) from `HasOrder 7` and the actual
visible, all-eight-live A/A guards, using the previously checked
primary, secondary and leader Booleans as explicit premises. No
extra inverse of a physical row is assumed. It requires a compatible
finite-free exact/residue pair with **fractional** reads of \(Z,S,W\)
and the final two-generator residue unit ideal. Via
`jointFraction_natural₃`, a ring-natural formula preserves the linked
reads by evaluating in the subring of linked ordered pairs. If both
exact reads vanish, their integral numerators vanish; their residual
denominators are units, so the numerators still generate the unit
ideal. The earlier finite-free lifting theorem gives the contradiction
in characteristic zero without reducing the unknown tableau.

For auditing, `actual_guarded_AA_no_order_of_joint_unit_ideal` also
retains the more general nine-row, full \(U,V\) variant, and
`actual_guarded_AA_no_order_of_cubic_norm_unit` is the simpler
integral-read variant. Prefer the fractional version for an actual
scaled monic tower.

These native statements and the generic quotient/linked-fraction
bridges have only `propext`, `Classical.choice`, and `Quot.sound`
(or a subset). The independent Python run establishes the **concrete
finite arithmetic**; this packet does not turn it into Lean axioms,
native compiler receipts, or an unconditional native stage bound.
The remaining native bridge builds compatible scaled \(Z,W\) stages
after the existing \(S\) stage and verifies the literal whole-fiber
Bézout and inverse identities. Zero visibility and other physical
phases are not addressed here.

## Replay

From this packet, with Python 3, SymPy and python-flint 0.9:

```sh
sha256sum -c manifest.sha256
python3 -B check-joint-geometry.py ..
```

With the earlier native `aa-ingress`, `aa-secondary-h`,
`aa-q-leader`, finite-free lift, and mixed fraction bridge on
`LEAN_PATH`, compile in this order with one direct Lean thread:

1. `SDIRKSevenAAClearedPencil`
2. `SDIRKSevenAAChosenPencilNorm`
3. `SDIRKSevenAAJointIdealIngress`
4. `SDIRKSevenAACubicNormIngress`
5. `SDIRKSevenAAFractionalNormIngress`

These are all Mathlib modules, checked on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This packet adds
no new Init-only modules; the separate modular normalization packet
checked its thirteen stock modules on all four releases.
