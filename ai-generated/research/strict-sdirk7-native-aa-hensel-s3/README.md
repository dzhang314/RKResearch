# Exact native S=3 Hensel factor for the strict SDIRK7 A/A projection

`aa_sum_three_pow_dvd_of_replay` proves
\[
(S-3)^{10} \mid \operatorname{Res}_z(F,H)
\]
as a literal integral polynomial statement from `hensel3Passed = true`.
There is no `HasOrder` premise in this arithmetic result. The original
`HasOrder`-to-resultant proof and the actual four-sum guard are in the
[literal joint projection](../strict-sdirk7-native-aa-joint-projection/README.md).
This packet pays only the \(S=3\) factor of \(G\), not the other factors
or the subsequent geometric-fiber exclusion.

## A simultaneous reciprocal read, with no reciprocal division

Use \(T=S-3\) and the exact ring \(\mathbb Q[T]/(T^{10})\). The literal
10-entry rational vector is a common root \(\alpha(T)\) of the two
nominal reciprocal polynomials, of bounds 30 and 92. It starts at zero,
so cannot be inverted. The finite program substitutes \(3+T\) into the
original F/H coefficient arrays and checks both actual reciprocal reads
at exactly \(\alpha(T)\), reducing after each product modulo \(T^{10}\).

Instead of appealing to reciprocal resultant signs, use the original
Sylvester matrix with the test vector
\(j\mapsto\alpha^{121-j}\). Each shifted row is an appropriate multiple
of its reciprocal read, and the last coordinate is one. The adjugate
argument therefore forces the matrix determinant to vanish in the jet
ring, even over nonreduced coefficients. The translated power lemma
transfers this vanishing first to divisibility over \(\mathbb Q[S]\),
then to \(\mathbb Z[S]\) by monicity. No special sign, leading degree
preservation at \(S=3\), or reduction of unknown tableau entries is needed.

The independent Python script regenerates the root by exact Newton
coefficient corrections from the primary polynomial, rechecks both
original reciprocal reads in a separate FLINT rational polynomial ring,
and also rechecks the previous independent local rank-one norm route.
The ten fractions have maximum numerator/denominator lengths 13/8 digits.

## Replay and proof boundaries

```sh
sha256sum -c manifest.sha256
python3 -B generate-hensel3.py .. --verify SDIRKSevenAAHensel3Data.lean
```

The independent replay uses Python 3, SymPy and python-flint 0.9 and the
adjacent complete mathematical proof. Lean dependencies are the earlier
`SDIRKSevenTowerVector`, `SDIRKSevenAAPrimaryCoeffData`,
`SDIRKSevenAASecondaryHData`, `SDIRKSevenCoefficientResultant`, and
`SDIRKSevenAAJointProjection` with their declared imports. Compile in this
order, using `lean -j1 -o <out>/<module>.olean <module>.lean` and including
`<out>` and upstream search paths in `LEAN_PATH`:

1. `SDIRKSevenAAHensel3Data`, `SDIRKSevenAAJetProgram`.
2. `SDIRKSevenReciprocalResultant`, `SDIRKSevenAAJetSound`,
   `SDIRKSevenAAHensel3Actual`.
3. Optional: `SDIRKSevenAAHensel3Compiled`, `SDIRKSevenAAHensel3ActualCompiled`.

The structural endpoint uses only `propext`, `Classical.choice`, `Quot.sound`.
The optional unconditional `aa_sum_three_pow_dvd` adds only the isolated
`hensel3CompiledReceipt` compiler arithmetic axiom. The native statements
were checked at Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The stock data,
program and compiler leaf passed 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1.
