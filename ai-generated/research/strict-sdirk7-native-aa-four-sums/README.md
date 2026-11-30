# Actual strict SDIRK7 A/A: four sums with literal finite receipts

This packet discharges both finite premises of the
[previous guarded width-eight A/A interface](../strict-sdirk7-native-aa-ingress/README.md)
at \(u+v=0,1,3,4\). On the original tableau it assumes
\(\operatorname{HasOrder} 7\), lower triangularity, the same nonzero
diagonal, a visible weighted seed, all weights nonzero, both literal
A near taps live, the four interior border seed reads nonzero, and
the two spacings different from \(1,2\). No cross-bank clock separation,
nonzero center pivot, positivity, or order of a reversed tableau is
assumed. This is not an unrestricted native SDIRK7 lower bound.

## Exact projection, without the global identity

Put \(S=u+v\), \(W=uv\), and take the two exact cubic-in-\(W\)
coefficient lists from the existing \(Q,4P_{\rm bare}\) contact.
At each literal \(s=0,1,3,4\), `aa_four_determinant_exact`
checks the complete one-variable identity
\[
 \det B_{\rm ez}(s,z)=48z^{4+k_s}G_s(z).
\]
Here \(k_s=4,2,0,0\) and the respective degrees of \(G_s\) are
\(26,28,29,28\). This is verified in Lean by exact ring
normalization of four small polynomial identities, not by
finite tests or numerics. The preceding large two-variable
determinant identity is neither asserted nor assumed.
The actual \(W\) kills the Bézout determinant even if a leading
cubic coefficient happens to vanish; only the proved nonzero
horizon and the integer 48 are canceled.

Write \(G_s(z)=Lz^n+\sum_{j<n} c_j z^j\). The monic relation
over \(\mathbb Z\) is
\[
 f_s(Y)=Y^n+\sum_{j<n}c_j L^{n-1-j}Y^j,\qquad
 f_s(Lz)=L^{n-1}G_s(z).
\]
`fourPoly_eval` proves this generically for the literal
coefficient lists. The lead \(L\) is nonzero in the exact field,
and its reciprocal in the finite quotient is itself checked.
No value of a hypothetical \(z\) is reduced modulo 13.

## Whole-quotient products and the actual endpoint

The single program computes the cubic Bézout minor \(m\),
the companion numerator \(N\), and the norm of the raw doubled
Legendre contact in the two-coordinate algebra
\(U^2-SU+N/m=0\). The exact same operations are mapped to the
characteristic-zero field and to the monic quotient modulo 13.
The reciprocal tests verify \(m m^{-1}=1\) and
\(\mathcal N\mathcal N^{-1}=1\) on each entire finite quotient.
The division by \(m\) comes from this unit, not from an untested
orientational pivot. Arithmetic in the two-coordinate algebra
uses no inverse on pairs. The raw contact is not divided by
any Legendre, sample, or spacing factor.

The preexisting finite-free power-basis lift detects the exact
nonzero values at **every** horizon root. The field binding
`fourGates_field` proves that those tested values are the actual
cubic pivot and the actual raw norm, with no scaling or sign
left to check. Since actual \(m W=N\) and the actual raw contact
vanishes, the latter norm is zero, a contradiction.

- `no_actual_AA_four_sums_of_literal_replay` starts from the
  original `HasOrder` tableau and assumes only the explicit
  Boolean `fourPassed = true` in addition to the stated geometric
  guards. Its axioms are exactly `propext`,
  `Classical.choice`, and `Quot.sound`.
- `SDIRKSevenAAFourCompiled` is the separate, optional
  `native_decide` leaf for the finite Boolean. The actual
  convenience theorem `no_actual_AA_four_sums` adds exactly its
  one generated compiler axiom. Neither finite replay nor compiler
  reflection is used to justify a tableau equation.

## Replay and toolchains

```sh
sha256sum -c manifest.sha256
python3 -B generate-four-finite.py .. --verify SDIRKSevenAAFourFiniteData.lean
(cd ../strict-sdirk7-native-aa-ingress &&
  python3 -B check-aa-four-sums.py .. --verify AAFourSumsReceipt.json)
```
The parent Python checker (SymPy, python-flint 0.9) independently
checks the eight modular inverse products and their exact
horizon degree and scaling data. It is not a finite-field
sampling argument: each product is reduced in the whole quotient.

Stock build order: `SDIRKSevenAAFourFiniteData`,
`SDIRKSevenAAFourFiniteProgram`, `SDIRKSevenAAFourProgramMap`,
and optionally `SDIRKSevenAAFourCompiled`. Direct upstream
stock imports are `SDIRKSevenResidueCompute` and
`SDIRKSevenProgramMorphism` from the native mixed concrete packet.

Native build order: `SDIRKSevenAAFourSpecialProjection`,
`SDIRKSevenAAFourQuotient`, `SDIRKSevenAAFourProgramFields`,
`SDIRKSevenAAFourActual`, and optionally
`SDIRKSevenAAFourActualCompiled`.
Direct upstream native imports are the A/A ingress's
`SDIRKSevenAAFourSums` and the concrete mixed packet's
`SDIRKSevenConcreteMixedQuotient` and `SDIRKSevenResidueSound`.
The latter imports the standard-only monic quotient lift.

Native Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Use a direct check
`lean -j1 -M2400 --profile -o "$OUT/$m.olean" "$m.lean"`
with prior `LEAN_PATH` objects. The specialized one-variable
identities took about 47 seconds wall; the remaining native
leaves took about 3, 8, 1, and 1 seconds in order.
Generic symmetric sums, missing weight or border-seed guards,
and exceptional arithmetic strides remain separate native work.
