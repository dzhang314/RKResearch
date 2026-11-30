# Native strict SDIRK7 obstruction for two literal cubic-pure head rows

For any characteristic-zero field, an eight-stage ordinary-order-seven
tableau with a nonzero common diagonal and lower triangularity cannot
have both literal third and fourth physical coordinates cubic-pure.
No signs, distinctness of remote clocks, output-weight guards, or
nonzero middle pairing are assumptions of this endpoint.

Together with strict-sdirk7-native-hidden-simple, the standard
structural theorem dispatches actual rear Z, terminal ghost G, and rear
A. The exact A/A spectral proof:
1. obtains the true paid Q, C1 and C2 contacts (including T=0);
2. binds their integer tapes to the original tableau with the two
   monic head equations, paying the actual fourth-clock and literal
   rear-tap/weight premises;
3. maps finite roots through fixed-size \(v\)-Sylvester determinants
   without assuming specialized leading coefficients;
4. takes rank-six multiplication determinants as integer polynomials
   in \(z\): the actual coefficient evaluation supplies a kernel
   vector with coordinate one, so it need not be injective;
5. uses verified exact support and a mod-101 Bézout identity to
   transfer along the injective characteristic-zero integer map,
   without reducing any proposed tableau entries.

The published mathematical projection is independently replayed with
full integer polynomials in the adjacent strict-sdirk7-hidden-aa-exact-norm
packet. The native certificate executes those sparse integer operations
and tests all discarded coefficients, both preserved degrees and the
entire modular identity. It deliberately uses the generic polynomial
list arithmetic, not the distinct internal Lean.Omega.IntList
multiplication.

## Compilation order and axiom scope

Requires strict-sdirk7-native-hidden-simple and the already published
strict SDIRK7 all-live common modules, including CoefficientResultant
and CoprimeResultantTransfer. In the pinned proof environment add:

1. SDIRKSevenSparseDetProgram, SDIRKSevenSparseDetTape,
   SDIRKSevenFiniteListEval.
2. SDIRKSevenHiddenSpectralProgram, SDIRKSevenHiddenSpectralData,
   SDIRKSevenHiddenSpectralLeaf (the only new compiler leaf).
3. SDIRKSevenHiddenSpectralRead, SDIRKSevenHiddenIntegerNorm,
   SDIRKSevenHiddenNormResidue, SDIRKSevenHiddenAAActual,
   SDIRKSevenHiddenAAActualCompiled.

The typed original-tableau endpoints `no_actual_double_cubic_pure_of_replays`,
`no_actual_two_ghost_hidden_of_replays`, and
`no_actual_five_clock_hidden_of_replays` depend on only the three standard
Lean axioms; each explicitly takes finite replay inputs. The endpoint
`no_actual_double_cubic_pure` supplies the two earlier exact Z/G leaves
and this one compiler-backed A/A integer-spectral check; no other
compiler axioms are used. See axiom-receipt.txt.

Proof checks use Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; compile directly with
`lean -j1 -M2200 -o "$OUT/$module.olean" "$module.lean"` and the correct
published caches on LEAN_PATH. The stock-checkable program/data/leaf
require only the listed portable imports. The A/A computation takes about
25 seconds on the pinned release. The two-ghost and five-distinct-live-clock
variants do **not** assert all fully hidden cases: at most four distinct live
clocks with more than two ghosts are not addressed here.

