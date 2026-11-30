# Strict SDIRK7: both exceptional A/A gaps cannot occur

All four literal gap pairs
\((u,v)=(1,1),(1,2),(2,1),(2,2)\) are impossible for an
all-live eight-stage strict SDIRK method of ordinary order
at least seven with both nonzero physical near-edge taps.
The exclusion is native from the **original** `HasOrder 7 A b`,
over characteristic-zero fields including the reals. It needs
no prior compiled seed, visibility, or arithmetic receipts and
no ordinary-order assertion about a reversed method.

## Physical entrance

`actual_aa_visible_contact_of_bank_seeds` derives the true
normalized \(Q\) contact, raw Legendre projection, and all nine
actual pencil row equations from order, the common nonzero
diagonal, all live weights, both near taps, and the nonzero
three scalar seed samples in each bank. It adds **no nonexceptional
spacing guards** and no condition on center pivots or equality
of clocks across the two banks.

At each fixed gap, \(H_1(X)=X,\ H_2(X)=4\), so the scalar samples
are \(1,2,3\) or \(1,1,1\); all are earned natively rather than
imported from a finite third-read certificate. The four bank
identities interpret the three polynomial interpolants (two
Legendre/read columns and one seed column) at the literal first
or last three arithmetic clocks. Their denominators are
the actual scalar sample values and the constant nonzero
within-bank Lagrange denominators.

## One fixed determinant and four small exact exits

Use the same three `aaMinorCoeffs` row keys
\(((0,1),(1,0),(1,1))\) for all four corners; indices follow
`aaPair = (01,02,12)`. These literal coefficient rows annihilate
\((1,\sigma,\sigma^2)\) at the actual terminal scale, so their
determinant vanishes. The paid \(Q\) contact and \(z\ne0\) yield
the listed monic quadratic in \(z=\gamma^{-1}\).
The whole determinant, not its evaluations at guessed horizons,
has the following primitive remainder up to a proved nonzero
fixed scalar:

| Gap pair | Monic quadratic | Primitive determinant remainder |
|---|---|---|
| 1, 1 | \(z^2-10z+20\) | \(16320-5903z\) |
| 1, 2 | \(z^2-8z+12\) | \(2788z-17925\) |
| 2, 1 | \(z^2-8z+12\) | \(16054z-90591\) |
| 2, 2 | \(z^2-6z+6\) | \(323z-1528\) |

Here the expansions use literal signed rational coefficients.
The characteristic-zero contradiction is the small identity
\[
 c^2(z^2-az+b)-(cz-ca-d)(cz+d)=d^2+acd+bc^2.
\]
The right side is nonzero at the four corresponding integer
choices. No determinant slope, root, or interpolation pivot
is divided in this exit.

## Replay

With Python 3 and SymPy, from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B emit-aa-corners.py .. . --verify
```

The bundled independent stock computation loads the literal
integer polynomial bank tables (scaled by 24) and checks the
four full determinant coefficient identities and all four
small integer Bézout constants. It uses ordinary `by decide`
and **no** compiler axiom. Compile
`SDIRKSevenAACornerStockData` and then `SDIRKSevenAACornerStock`;
both passed direct stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
The second file took about 1–1.5 seconds per release.
The stock proof is an independent replay, not an assumption
of the actual-tableau endpoint.

With the already built predecessor modules on `LEAN_PATH`,
the structural files compile in this order:
`SDIRKSevenAAExceptionalActual`,
`SDIRKSevenAACornerBankData`, `SDIRKSevenAACornerBanks`,
and `SDIRKSevenAACornerScalar`. The first needs the previous
[second-seed support packet](../strict-sdirk7-native-aa-second-seed-guards/README.md)
and its ordinary A/A rank dependencies. The pinned direct check
was Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
`no_actual_all_live_AA_both_exceptional` uses only
`propext`, `Classical.choice` and `Quot.sound`.
The other stock releases are not Mathlib compatibility claims.

A single exceptional gap with the other gap outside \(\{1,2\}\),
and charts with zero weights or a zero near tap, are not covered by
this corner endpoint.
