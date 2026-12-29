# Formal core

[RootDegreeSampling.lean](../../lean/RKCert/ReviewedNative/RootDegreeSampling.lean)
formalizes the degree-band reuse mechanism in a general filtered
commutative algebra. It uses the established tree algebra and
sampling infrastructure.

- The number of root branches is less than the order, and the root
  polynomial belongs to the filtration indexed by this number, even
  with arbitrary erroneous branch values.
- For a prefix reconstruction through order n, the root polynomial is
  exact when its order is at most n plus its root degree.
- A linear functional annihilating degrees up to d therefore gives
  the correct contribution through order n+d+1.
- Any finite family of these band contributions can be assembled with
  the base sampler, with independently chosen earlier prefixes.
- The integer batch-period lemma guarantees the required order.
- The batch weight identity relates the root polynomial to actual RK
  weights whenever the rows have the indicated linear action.

The full scheduled tableau construction, nested sampling count, and
directional-jet interpolation remain written mathematics. The separate
exact rational replay constructs the actual tableaux and verifies every
algebra-valued prefix on the test fixtures, as well as the stage-count
schedule for P=2 through 2048.

Audit: ai-generated/lean/AuditRootDegreeSampling.lean (11 declarations)
on Lean 4.34.1, 4.36.0 and 4.37.1. Only standard axioms; no sorryAx.
