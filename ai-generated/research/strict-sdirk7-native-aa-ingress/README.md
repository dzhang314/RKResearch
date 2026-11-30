# Native strict SDIRK7 A/A pencil ingress and four exact sums

This packet relates the original width-eight \(\operatorname{HasOrder} 7\)
tableau to the exact arithmetic A/A pencil in
[the complete written lower proof](../strict-sdirk7-eight-complete/README.md).
The native ingress assumes lower triangularity, a shared nonzero
diagonal, visible weighted seed, all eight weights nonzero, both
literal near taps nonzero, and the four interior border seed reads
nonzero. For the Hermite reduction it also assumes both arithmetic
spacings are different from \(1,2\); their nonzero values and ordinary
normalizers are derived in Lean. We do not assume any cross-bank clock
distinctness, a nonzero middle pivot, or ordinary order of a reversed
tableau. Zero visibility and the omitted guards require separate proofs.

## The actual nine-row arithmetic interface

In each three-stage physical bank, use the two other indices \(j,k\)
for the cardinal coefficients on row \(i\):
\[
 \frac{(x_jx_k,-(x_j+x_k),1)}
      {(x_i-x_j)(x_i-x_k)} .
\]
The normalized samples use \(H_u(\ell_i)/H_u(1)\) at the front and
\(H_v(\ell_i)/H_v(1)\) at the rear, where \(\ell_i=1+i\,u\) or
\(1+i\,v\); the rear's physical clock is \(z-\ell_i\). The
three input columns on each bank are the two physical Legendre
evaluations divided by the normalized sample, and the sample itself.
Both resulting blocks are expressed in the same physical polynomial
variable. Every step is the arithmetic in `eight-complete/geometry.py`.

`actual_aa_profiles` matches all six coefficient interpolants.
`actual_aa_pencil` identifies the exact affine matrix, with the
*actual* terminal seed \(\sigma\). The nine signed minors have
coefficient rows obtained by the two-term product convolution.
`actual_AA_coefficient_rows` proves each row annihilates
\((1,\sigma,\sigma^2)\) and records the native normalized contacts
\(Q=P_*=D=0\), including the bare Hermite cubic. A constant, linear,
or identically zero individual minor is retained.
`no_actual_guarded_AA_of_finite_pencil` takes one exact scalar
certificate: at every exact contact, some three of the nine
coefficient rows have nonzero determinant. This is a standard-only
structural theorem, *not* a new complete native proof of that input.

## Small symmetric projection and exact four-sum alternative

Write \(S=u+v,\ W=uv\). The two exact symmetric coefficient tables
represent \(Q_{\rm old}=5040Q\) and \(B=4P_{\rm bare}\). The named
Lean equalities `aa_symQ_exact` and `aa_symBare_exact` prove
those descriptions as field identities. Actual \(W\) is a common
root of those two coefficient-list cubics, so the small \(3\times3\)
Bézout determinant vanishes even at a leading-degree drop. The
pivot-free product read is \(m W=N\), with \(m,N\) the literal
cofactors in `cubicFiberMinor`, `cubicFiberNumerator`. It does
not assert \(m\ne0\).

Independently, the integer replay checks the *whole* identity
\[
 \det B_{\rm ez}=48 z^4 F(S,z),
\]
where \(F\) is the **same** primitive bidegree-\((9,30)\) factor
with 300 terms used by the full written argument. In the old
integer normalization \(P_*=Q_{\rm old}\,\mathrm{Tail}-28z^4 B\);
the scripts check both normalizations over the integers, not only
at finite samples. The new table stores \(F\) in shallow integer
Horner form. Lean's `aa_w_projection_zero_of_identity` takes the
displayed determinant identity as an explicit premise and removes
only \(48z^4\).

For \(S=0,1,3,4\) there is a much smaller exact alternative to
the high-degree \(H\) projection. At each fixed \(S=s\), remove
the actual \(z\)-power \(k=4,2,0,0\) from \(F(s,z)\). The retained
degrees are \(26,28,29,28\). If \(L\) is the retained leading
coefficient, form the monic
\(\widehat F(Y)=L^{n-1}(F(s,Y/L)/(Y/L)^k)\).
Its leading scale \(L\) is a unit at 13 in all four cases
(residues \(6,3,5,7\)). Start in
\[
 \mathcal A=\mathbb Z_{(13)}[Y]/(\widehat F(Y)),\qquad z=Y/L.
\]
The checked first inverse is for \(m\). Once it is lifted,
\(W=N/m\) is defined in the same finite free algebra. To test
the second contact, work with the rank-two algebra on
\(U^2-sU+W=0\), put \(V=s-U\), and compute the **raw** doubled
Legendre contact \(D_{\rm raw}(z,U,V)=d_0+d_1U\).
It uses only integer operations; neither a primary seed read nor
a Legendre projection factor is divided. Test its norm
\[
 d_0^2+s d_0d_1+W d_1^2.
\]
The executable replay checks both reciprocal products equal \(1\)
in each entire monic quotient modulo 13, and checks the realized
quadratic relation and original two cubics on the same quotient.
It does not assume irreducibility or enumerate only prime-field
roots. The degree-24 minors and the norm degrees \(25,27,28,27\)
are recorded in the receipt.

Every modular unit lifts to a unit in \(\mathcal A\): use
multiplication on its finite free basis over the local ring
\(\mathbb Z_{(13)}\). The determinant is a unit, so multiplication
is invertible. Apply this first to \(m\), then to the norm after
the division by \(m\). Evaluation \(Y\mapsto Lz\) at any exact
characteristic-zero horizon root gives both nonzero values in
that field; there is no demand that the tableau, or \(z\), have
good reduction. Since the actual \(u,v\) have sum \(s\) and product
\(W\), the norm factors as
\((d_0+d_1u)(d_0+d_1v)\). The true raw contact kills the first
factor, a contradiction. Thus these four sums are excluded
mathematically in the guarded chart, without constructing \(H\)
or solving the full resultant in \(S\).

## Exact trust boundary and replay

The field binding of the raw contact and its quadratic norm
is native in `SDIRKSevenAAQuadraticNorm`. Its homomorphism
lemma works over commutative rings. The actual consequence
`no_actual_AA_four_sum_of_units` in `SDIRKSevenAAFourSums`
takes the full polynomial identity and an `AAFourSumCertificate`
for the two exact-field units as separate explicit inputs.
All structural endpoints use only `propext`,
`Classical.choice`, and `Quot.sound`. This packet introduces
no compiler axiom. The exact integer identity and finite unit
replay, including their written local-ring lift above, are not
yet compiled Lean proofs of those two inputs. The remaining
generic sums need the full joint arithmetic or another exact
exclusion before one can claim a native A/A theorem. No new
unrestricted lower bound is asserted here.

With Python 3, SymPy and python-flint 0.9:
```sh
sha256sum -c manifest.sha256
python3 -B generate-aa-w-projection.py .. --verify SDIRKSevenAAWProjectionData.lean
python3 -B check-aa-four-sums.py .. --verify AAFourSumsReceipt.json
```
The scripts read the adjacent complete, fourth-seam and visible-ghost
proof sources. Native modules in dependency order:
`SDIRKSevenAABorderCoefficients`, `SDIRKSevenAALiteralPencil`,
`SDIRKSevenAAFiniteContact`, `SDIRKSevenAAWProjectionData`,
`SDIRKSevenAAWProjection`, `SDIRKSevenAAQuadraticNorm`,
`SDIRKSevenAAFourSums`. Direct upstream imports outside this
packet are `SDIRKSevenScalarProjection` (native arithmetic
projection), `SDIRKSevenHermiteContacts` (native Hermite
deflation), and `SDIRKSevenCubicBezout` (native mixed projection).
The quadratic leaf needs only Mathlib's
`Algebra.QuadraticAlgebra.Defs`, not the larger `Basic` import.

Checked on Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Use `lean -j1 -M2400 --profile -o "$OBJ/$m.olean" "$m.lean"`
and the prior module directories on LEAN_PATH. The isolated
standard-only checks took about 12, 10, 15, 23, 26, 4, and 1
seconds wall in the listed order; import/cache timings vary.
