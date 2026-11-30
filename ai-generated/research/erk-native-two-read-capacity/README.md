# Finite-dimensional capacity of one scalar and one head read

A finite-dimensional image contained in a core plus two lines adds at most two ranks. A clear scalar or head adds at most one rank; both clear means zero. A relation a I = v + b W with v in the core and a nonzero reduces the possible added rank to one, even if b vanishes. The separate exact recovery lemmas divide only by their explicitly nonzero pivot. There is no assumption about actual tableaux or that different fibres are simultaneously surjective.

Direct public import: Mathlib.LinearAlgebra.FiniteDimensional.Lemmas. One Abel tactic import is private. Replay pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERKNativeTwoReadCapacity.olean" ERKNativeTwoReadCapacity.lean

Direct replay 2.122 s. The endpoints print only propext, Classical.choice, Quot.sound.
