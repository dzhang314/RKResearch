# Exact five-real-root coverage for the fixed original clock quintic

The literal clock polynomial D = 132 X^5 - 330 X^4 + 300 X^3 - 120 X^2 + 20 X - 1 has exactly five distinct real roots. The signed evaluations at 0, 1/5, 2/5, 3/5, 4/5 and 1 are respectively -1, 357/3125, -301/3125, 301/3125, -357/3125 and 1. The proof checks strict signs, applies the intermediate value theorem on each open fifth interval, and uses the actual degree bound and multiset-of-roots cardinality to rule out all other roots. No assumption about stages supplies the grid.

The theorem `actual_real_lobatto_five_grid` gives a strictly increasing Fin 5 enumeration, bounds every root strictly between 0 and 1, and characterizes every real root. The field-uniform two-root cardinal nonvanishing is separate; this real coverage theorem is not claimed for general ordered fields.

Direct public imports: `ERK12NativeCardinalPairBezout` (literal scalar polynomial) and `Mathlib.Basic.Real.Basic` (pinned public real type). Tactic and topology imports are private. On pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with a fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12RealLobattoFiveGrid.olean" ERK12RealLobattoFiveGrid.lean

Direct check 16.243 s. Only propext, Classical.choice, Quot.sound are used. No compiler receipt or unavailable broad polynomial-topology module is needed.
