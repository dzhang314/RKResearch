# Exact native G cancellation for the strict SDIRK7 A/A projection

This packet discharges the other three exact Hensel factors of the
[integral F/H projection](../strict-sdirk7-native-aa-joint-projection/README.md).
Together with the separate [S=3 packet](../strict-sdirk7-native-aa-hensel-s3/README.md),
it proves exact integral divisibility
\[
S^{40}(S-1)^6(S-3)^{10}(S-4)^5\mid R(S).
\]
This is before coefficient reduction. `aaJointQuotient_degree_le` also proves the stripped nominal degree bound 1757. The fixed determinant uses the
full nominal polynomial widths 30 and 92, even when a leading degree
changes at an exceptional sum.

## Exact jets and small norms

Each table gives the negative lower coefficients of a monic equation
\(A(Z)\), over the exact ring \(\mathbb Q[T]/(T^e)\). Set \(S=a+T\).
The stock tape reads the original unnormalized `F` and `H` in
\((\mathbb Q[T]/(T^e))[Z]/(A)\), and checks `F = 0` and the determinant of
multiplication by `H` in the full power basis. The choice of factor does
not have to split, even at the base point.

| Sum \(a\) | Jet length \(e\) | Monic rank | Read |
|---:|---:|---:|---|
| 1 | 6 | 2 | ordinary |
| 4 | 5 | 2 | simultaneous reciprocal |
| 0 | 40 | 4 | ordinary |

The checker first transposes the source tape into columns in `Z`, then
reads each Taylor column before entering the outer quotient. The rank-four
case therefore checks the literal columns without a large symbolic
determinant or an exact global resultant expansion. In the independent
Python replay the small monic factor is reconstructed by rational Hensel
coefficient equations; its exact convolution with its partner is checked.
The replay then evaluates the original, unnormalized reads in the same
literal quotient, recomputes the small determinant by permutation, and
also runs the earlier exact local norm checker.

The reusable Lean structural lemma `fixedResultant_zero_of_powerBasis_norm`
works over any commutative base ring. Project the full Sylvester rows to
coordinates in the small algebra. The transposed multiplication matrix
of `H` is the top block on the first \(r\) shifted `H` rows; every other
`H` row is a linear combination of those rows, and the `F` rows project
to zero. The rectangular projection matrix has an identity top square;
completing it to a lower triangular block matrix of determinant one
makes the full determinant divisible by the small norm, without
cancelling a nilpotent. The S=4 case uses simultaneous reciprocal row
and column permutations, so no root is inverted. Exact zero of the jet
then yields the translated power factor by the earlier monic transfer.

## Actual versus arithmetic endpoints

- `aa_sum_one_pow_dvd_of_replay`, `aa_sum_four_pow_dvd_of_replay`, and
  `aa_sum_zero_pow_dvd_of_replay` each take only their one Boolean.
- `aa_joint_strip_dvd_of_jet_replays` takes four Booleans and combines
  coprime factors over the rationals. Only after forming the product does
  it transfer the monic divisibility to the integers: distinct shifts
  need not generate the unit ideal over the integers.
- `actual_guarded_AA_joint_quotient_of_replays` starts with original
  `HasOrder 7`, common nonzero diagonal, lower triangularity, visible
  seed, all eight live weights, both nonzero near-edge taps, four nonzero
  interior reads, and both arithmetic spacings away from 1 and 2. It
  proves that the actual sum annihilates the **exact stripped** (R/G).
  The separately paid actual four-sum guard is what allows cancellation
  at this field point. All earlier and current finite receipts are
  explicit, and this theorem uses only standard axioms.
- Optional `aa_joint_strip_dvd` supplies the four exact arithmetic
  receipts via four isolated compiler axioms. It is an arithmetic
  endpoint, not the physical tableau theorem.

The geometric degree-1757 residue quotient and full unit-ideal pencil
rank transfer remain a separate native task. These exact factors make
no new assertion about an unrestricted native stage minimum.

## Replay

With Python 3, SymPy and python-flint 0.9, from this directory run:

```sh
sha256sum -c manifest.sha256
for a in 1 4 0; do
  python3 -B generate-power-jets.py .. --tag "$a" --verify "SDIRKSevenAAHensel${a}Data.lean"
done
```

With the previous S=3 and joint-projection packages available on
`LEAN_PATH`, compile each of the following in order with
`lean -j1 -o <out>/<module>.olean <module>.lean`, and add `<out>` to that
search path:

1. `SDIRKSevenAAHensel1Data`, `SDIRKSevenAAHensel4Data`, `SDIRKSevenAAHensel0Data`,
   `SDIRKSevenAAPowerJetProgram`, `SDIRKSevenAAPowerJetData`.
2. `SDIRKSevenCompressedDeterminant`, `SDIRKSevenPowerBasisResultant`,
   `SDIRKSevenReverseSylvester`, `SDIRKSevenAAPowerJetSound`,
   `SDIRKSevenAAPowerJetResultant`, `SDIRKSevenAAStripExact`, `SDIRKSevenAAQuotDegree`.
3. Optional `SDIRKSevenAAPowerJetCompiled`, `SDIRKSevenAAStripCompiled`.

The intended native environment is Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The stock finite modules and all three compiler Booleans passed on Lean
4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1 (about 5–6 seconds total for the
three compiled arithmetic checks per release).
