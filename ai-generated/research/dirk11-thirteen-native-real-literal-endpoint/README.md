# Unconditional native real thirteen-stage DIRK11

The exact Lean endpoint is
`RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.exists_real_dirk11_exact`:

```lean
∃ A : Matrix (Fin 13) (Fin 13) ℝ, ∃ b : Fin 13 → ℝ,
  A.IsLowerTriangular ∧ HasOrder 11 A b ∧ ¬HasOrder 12 A b
```

The constructive real contact and its three ordinary roots
produce the actual inputs. The [physical assembly packet](../dirk11-thirteen-native-physical-tableau/)
constructs the sparse reverse operator, its chronological transpose
and scale, and the exact-order calculation. The order-twelve failure
is the nonzero normalized bush coming from J5(z)/J4(z), not a numerical
tree sweep. No assumption about the irreducibility of the elimination
polynomial is needed for this real existence theorem.

This packet pays the remaining MassLive inputs. A single expression
interpreter evaluates the two cardinal formulas over the reals and
outward-rounded rational boxes, with a soundness proof. The pure weights
use the integrated six-linear-factor Lagrange numerators, divided by
their nodal products. The six ghost/endpoint masses use cardinal
evaluation against the five fixed known masses. Lean identifies those
expressions with the literal weights and masses in the matrix theorem.
The only square root is enclosed by squaring exact rational endpoints.

There are six required pure-weight units, including the physical last
stage at reverse X=0 and the weighted stage at a. The seventh pure
weight, at physical origin, is still constructed and participates in
the seven-node quadrature, but is not one of the six required units.
There are five required unweighted ghost mass units; the sixth
unknown mass at physical origin participates in the low solve but
does not need a nonvanishing guard. The two stages at a remain
separate.

The extra closed sign ledger replays seven positive pure weights
and ghost signs (-,-,-,+,-) in the order (r,s,tau,Radau x,Radau y).
All required decisions and this ledger use kernel reduction and not
an external numeric oracle, native_decide, or an unchecked floating
point computation.

Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
With the already verified project dependencies and matching Mathlib
on LEAN_PATH, run `bash replay.sh /path/to/project/oleans`. It recompiles the guard, the
independent sign ledger, and the unconditional endpoint into a fresh
temporary directory. The endpoint's axiom report contains only
propext, Classical.choice, and Quot.sound.
