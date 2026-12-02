# Uniform anchored Jacobi primitives without division

Three symbolic derivative identities follow from the Jacobi ODE.
The theorem applies over a commutative ring and takes the actual
polynomial equation as a hypothesis. It does not assume a
coefficient field, use division, or assert any tableau incidence.
The identities supply the primitives used in the written general
literal length-two model comparison.

Lean 4.36.0, repository-pinned Mathlib, source then fresh import.
All three endpoints checked with only propext, Classical.choice,
and Quot.sound.
