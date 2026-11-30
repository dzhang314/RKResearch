# Native strict SDIRK7: the five genuine mixed repeats

This formalizes the [exact two-rear mask](../strict-sdirk7-eight-real-mixed-two-rear-mask/README.md)
for the original eight-stage Z/A and A/Z tableaus. The conditional
endpoints take ordinary \(\operatorname{HasOrder} 7\), lower
triangularity, a shared nonzero diagonal, a visible weighted seed,
the corresponding literal taps, and one explicit finite Boolean
replay. They do not take nonzero individual weights or a reverse
ordinary-order theorem as assumptions. For A/Z the proof reflects
and reindexes the scalar clock, weight and seed lists from the
original method. Exceptional strides \(1,2\) are handled separately
by the existing [actual origin-only proof](../strict-sdirk7-native-mixed-quartics/README.md).

## Why exactly seven finite outputs suffice

For Z then A, the six fixed stage indices \((0,3,4,5,6,7)\)
have labels \((1,a,c,r_0,r_1,r_2)\). The two other stages have
labels \(1+u,3-u\) and the same seed, after normalization at the
true origin. The original Z ingress gives \(u\notin\{0,1,2\}\).
The nonzero product of the fifteen fixed differences distinguishes
all fixed stages. Any remaining repeat must be a hit by either
variable head on a non-origin fixed label. For each such hit,
both chosen rear stages are literal members of the arithmetic bank
and both avoid the hit. The indices, masks and erased-product
permutations are checked by ordinary finite \(\operatorname{decide}\).

For a hit at label \(t\), let \(k=4-t\) be the companion label and
\(\kappa=tk-2\). For each chosen rear clock \(r_i\), a degree-four
mask retains only the physical origin, the companion and that rear
stage. It kills the hitting stage and every other fixed stage.
Three degree-six ordinary reads give the formal erased-product
means \(W_0,W_k,W_i\). These are products of clock factors, not
cardinal fractions requiring distinct labels. Multiplying the
paid weighted-seed identity by \((k-1)(r_i-1)(r_i-k)\) gives
\[
 U_i=(k-r_i)W_0+(r_i-1)\kappa W_k
     =(k-1)\sigma V_i,\qquad V_i=H_{\rm A}(v,z-r_i)W_i .
\]
Both chosen rear stages share the same true arithmetic seed scale
\(\sigma\). There is **no** division by that scale, a weight, or a
label difference. Thus \(U_iV_j-U_jV_i=0\) even if the companion
also coincides with a fixed label. The stricter separate double-hit
and fixed-sum guards of the original written argument are unnecessary.
The native proof also requires no affine fourth-read denominator.

The actual nonexceptional method satisfies the degree-30 projection
in the horizon and the exact spacing equation. The verified center
equations give the six fixed labels after the finite test \(T\ne0\).
The new circuit has seven terminal units, \(T\), the fixed separation
product, and the five signed determinants. The free monic integer
quotient is the same \(\widehat F(Y)=11^{29}F_{30}(Y/11)\) used by
the [concrete mixed packet](../strict-sdirk7-native-mixed-concrete/README.md).
Every proposed modular inverse is checked by multiplication to one
in the entire quotient. The finite-free argument lifts these units
to every exact characteristic-zero horizon root. No reduction of a
hypothetical real tableau or \(13\)/\(23\)-adic integrality of its
unknown coefficients is required.

## Trust boundaries

- `SDIRKSevenThreeSlotMask` and `SDIRKSevenRepeatGeometry` give the
  reusable pivot-free geometry for any paid linear functional and
  arithmetic seed profile. `SDIRKSevenRepeatFieldGeometry` gives
  the exact semantics of the fixed clock labels and determinant
  circuit in an arbitrary field.
- `repeated_certificate_of_literal_replay`
  in `SDIRKSevenRepeatQuotient` proves the exact finite-lift interface,
  taking just the explicit `repeatPassed = true` hypothesis.
  `SDIRKSevenActualMixedRepeats` gives the repeated Z/A and A/Z
  endpoints on actual ordinary order. Neither module imports a
  compiler receipt.
- `SDIRKSevenVisibleMixed` combines the repeated endpoints with
  the separate true all-distinct proof. It has Boolean premises
  `allPassed = true` and `repeatPassed = true`, and does not assume
  or require clock distinctness.
- Only `SDIRKSevenRepeatCompiled` introduces the new compiler-backed
  receipt, via `native_decide`. The optional
  `SDIRKSevenVisibleMixedCompiled` supplies that single new compiler
  receipt for the repeated endpoints, or both separately named
  compiler receipts for the full visible mixed endpoints.

This packet does not exclude either zero visibility or the A/A
chart. It is not an unrestricted native lower bound.

## Exact replay and build order

Run
```sh
sha256sum -c manifest.sha256
python3 -B generate-repeat-data.py .. --verify SDIRKSevenRepeatData.lean
```
for the independent exact SymPy inverse verification at both 13
and 23. There are 17 and 16 distinct inverse witnesses, respectively.
The five reduction polynomials have degrees \(29,29,29,29,29\)
modulo 13 and \(29,29,29,28,29\) modulo 23. These are degrees in the
monic residue basis. The generator neither assumes irreducibility
nor tests only residue points: it verifies each product in the
whole quotient.

Stock sources, in order:
`SDIRKSevenRepeatProgram`, `SDIRKSevenRepeatData`,
`SDIRKSevenRepeatProgramMap` and optionally
`SDIRKSevenRepeatCompiled`. They use the preceding stock
`SDIRKSevenResidueCompute`, `SDIRKSevenConcreteMixedData` and
`SDIRKSevenProgramMorphism` from the concrete mixed packet.
Native sources, in a valid order:
`SDIRKSevenThreeSlotMask`, `SDIRKSevenRepeatGeometry`,
`SDIRKSevenRepeatFieldGeometry`, `SDIRKSevenRepeatQuotient`,
`SDIRKSevenActualMixedRepeats`, `SDIRKSevenVisibleMixed`,
and optionally `SDIRKSevenVisibleMixedCompiled`.
The native imports from other packets are
`SDIRKSevenConcreteAnchorSemantics`,
`SDIRKSevenConcreteMixedQuotient`, `SDIRKSevenResidueSound`,
`SDIRKSevenActualMixedAllDistinct`, optionally
`SDIRKSevenConcreteMixedCompiled` (all in the concrete mixed packet),
`SDIRKSevenActualMixedExceptional` (native mixed quartics), and
`SDIRKSevenLiteralFourthCardinals` (native mixed literal).
Use the corresponding earlier mixed packets to build those imports.

The native toolchain is Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
A direct check is
`lean -j1 -M3500 --profile -o "$OUT/$m.olean" "$m.lean"`
with `LEAN_PATH` pointing to the prior module outputs and Mathlib
dependencies. No broad rebuild, large compiler tape, or
compiler-dependent proof of a tableau identity is needed.

Successful pinned direct checks on the cached dependencies, with
import/elapsed wall seconds in parentheses: three-slot mask (38.3/42.6),
physical masks (46.4/56.8), exact field meanings (30.7/34.9),
finite quotient lift (10.3/12.5), actual repeated endpoints
(15.4/18.7), combined visible mixed endpoints (18.2/19.8), and
the optional compiled corollaries (40.0/41.9).
The `#print axioms` statements in those sources report only
\(\mathtt{propext},\mathtt{Classical.choice},\mathtt{Quot.sound}\)
for the conditional endpoints. The compiled repeated endpoints
report just one extra generated axiom from `repeatCompiledReceipt`;
the compiled full visible mixed endpoints report just that axiom and
the one from the prior `compiledLiteralReceipt`.
