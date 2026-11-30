# Strict SDIRK7 A/A: normalized mod-101 projection and integral first stage

This packet identifies the complete monic reduction of the **exact**
stripped joint projection, not just its roots over the prime field.
In the preceding [exact strip certificate](../strict-sdirk7-native-aa-hensel-strip/README.md),
`R` is the fixed Sylvester determinant of the integral coefficient
arrays for `F` and `H` (nominal degrees 30 and 92). Define

\[
G=S^{40}(S-1)^6(S-3)^{10}(S-4)^5,\qquad Q=R/G.
\]

The exact integral divisibility and the degree bound \(\deg Q\le 1757\)
precede reduction. Let \(p\) be the product of the seventeen literal
monic residue moduli in `SDIRKSevenAASpectral101Data.lean`. Their degrees
are

```text
1, 1, 2, 2, 4, 4, 7, 15, 17, 25, 40, 44, 60, 65, 175, 283, 1012.
```

## Whole quotient proof, not a sampled identity

1. For each full monic quotient \(B_i=(\mathbb Z/101)[S]/(p_i)\),
   the tape reads the original coefficient arrays of \(F,H\) at the
   same explicit \(Z_i\in B_i\) and checks both vanish. This uses
   polynomial quotient arithmetic, not rational-point enumeration,
   interpolation of a determinant, or irreducibility assumed in Lean.
   The degree-1012 read uses checked cached powers \(1,Z,\ldots,Z^{10}\)
   and separately reads the low 50 and remaining rear columns before
   recombining \(H=H_{<50}+Z^{50} H_{\ge 50}\).
2. The earlier fixed determinant theorem implies that \(p_i\) divides
   the mod-101 image of \(R\). The actual mask \(G\) and product of all
   preceding \(p_j\) each have a verified inverse in \(B_i\).
   These give \(p_i\mid\bar Q\) and coprimality against the previous
   product. Their product \(p\) is monic of degree 1757.
3. At the one literal sample \(S=5\), a full 122-by-122 right inverse
   of the **original** fixed Sylvester matrix is checked. Thus
   \(\bar R\ne0\); hence \(\bar Q\ne0\). Monic divisibility and the
   exact degree bound give
   \[
      \bar Q = C(\ell) p,\qquad \ell\ne0.
   \]
   This proves all coefficients, not a probability bound from one
   sample. The sample is used only for nonvanishing.
4. The optional printed coefficient-list identity is separately
   certified by full modular convolution and a generic Horner
   compatibility proof. No extra point evaluations are used.

The independent FLINT replay rebuilds the literal determinant
polynomial mod 101; it verifies its degree 1818, divides by the actual
\(G\), and obtains scalar \(\ell=23\) and sample determinant 53. It
reconstructs every common \(Z_i\), checks it in the whole quotient,
independently checks a linear \(\gcd(F,H)\) and an exact Bézout relation
over each residue field, verifies the mask and prefix inverses, and
reconstructs all packed data exactly. **Lean here proves the scale is
the reduction of the literal top integer coefficient and is nonzero;
the numerical value 23 is in the independent replay, not needed by
the native normalized quotient.**

## The first exact tower stage

A normalization in the residue must not be mistaken for good
reduction of an unknown characteristic-zero method. For any integral
polynomial of degree at most \(n>0\), let \(L\) be its coefficient
in slot \(n\). `scaledMonicRoot` gives an integral monic polynomial
whose evaluation at \(Y=L S\) is \(L^{n-1}Q(S)\), with no inversion in
the integral polynomial. The reduction sends this integral \(Y\)
to \(\bar L S\) in the *unscaled* monic residue model. The exact
power basis reduces to the ordinary residue power basis scaled by
the units \(\bar L^i\), which proves finite-free compatibility.

- `spectral101Scale_of_replays` identifies \(\bar L\) with \(\ell\)
  and gives the normalized equality with that literal coefficient.
- `spectral101_unit_detect` transports any residue unit to nonzero at
  any exact characteristic-zero point satisfying \(Q(S)=0\).
- `spectral101_sum_link` gives a denominator-aware exact/residue
  fraction for the original \(S\). The theorem does not assume the
  prospective actual tableau is integral or admits a reduction.
- The actual `HasOrder 7`-to-\(Q(S)=0\) theorem is
  `actual_guarded_AA_joint_quotient_of_replays` in the preceding
  exact strip packet. It retains its visible, fully live, A/A and
  nonexceptional bank guards. Neither that theorem nor this packet
  asserts that an integral tower for \(Z,W,u\) or a joint geometric
  unit ideal has already been certified.

## Axiom boundary

`aa_stripped_mod101_normalized_of_replays`,
`aa_stripped_mod101_degree_of_replays`, `spectral101Packed_sound`
and the scaled-root/physical-read lemmas have only standard axioms,
with their finite receipts as explicit premises. The optional
`aa_stripped_mod101_normalized` supplies precisely nine named compiler
leaves: the small and medium factor checks, the six isolated large
checks, and the sample inverse check. It still takes exact \(G\mid R\).
`res101CoeffsCompiled` is a separate tenth compiler leaf, used only
if choosing to discharge the optional printed coefficient list.
Exact jet receipts from the preceding strip are likewise separate.

## Replay

From this directory, with Python 3, SymPy and python-flint 0.9:

```sh
sha256sum -c manifest.sha256
python3 -B generate-spectral101.py .. --verify .
```

With the [exact strip](../strict-sdirk7-native-aa-hensel-strip/README.md),
[joint projection](../strict-sdirk7-native-aa-joint-projection/README.md)
and their existing dependencies built, use
`lean -j1 -o <out>/<module>.olean <module>.lean` and include `<out>`
in `LEAN_PATH`. Modules below are in dependency order.

1. Stock / Init: `SDIRKSevenAASpectral101Data`,
   `SDIRKSevenAASpectral101Program`, `SDIRKSevenAASpectral101SampleData`,
   `SDIRKSevenAASpectral101SampleProgram`, `SDIRKSevenAASpectral101LargeData`,
   `SDIRKSevenAASpectral101LargeParts`. Their earlier stock imports
   are `SDIRKSevenAAPrimaryCoeffData`, `SDIRKSevenTowerVector`,
   `SDIRKSevenAAJetProgram` and `SDIRKSevenAAPrimaryCoeffProgram`.
2. Optional stock arithmetic: `SDIRKSevenAASpectral101CompiledSmall`
   and `SDIRKSevenAASpectral101CompiledLarge{CacheCheck,Front,RearLow,RearHigh,RearCombine,Units}`.
   Compile the six isolated leaves separately.
3. Mathlib: `SDIRKSevenAABlockedHorner`,
   `SDIRKSevenAASpectral101Quotient`, `SDIRKSevenAASpectral101Sample`,
   `SDIRKSevenAASpectral101WideSound`, `SDIRKSevenAASpectral101Normalize`,
   `SDIRKSevenAASpectral101PackedCoeff`, `SDIRKSevenScaledMonicRoot`,
   `SDIRKSevenAASpectral101FirstStage`.
4. Optional Mathlib arithmetic join: `SDIRKSevenAASpectral101NormalizeCompiled`.

The intended native environment is Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Mathlib proof is
tested there, not on three other Mathlib revisions.
All thirteen stock modules, including the seven independent leaf modules,
passed on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. No large
monolithic native `decide` check is needed. On the direct 4.36.0
checks the largest individual arithmetic leaf took about 17 seconds.
