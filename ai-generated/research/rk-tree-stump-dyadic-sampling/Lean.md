# Formal dyadic sampling construction

[RootDegreeSampling.lean](../../lean/RKCert/ReviewedNative/RootDegreeSampling.lean)
formalizes degree-band reuse in a general filtered commutative algebra.
It uses the established tree algebra and sampling infrastructure.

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

## Full schedule and width bound

[ChronologicalSampling.lean](../../lean/RKCert/ReviewedNative/ChronologicalSampling.lean)
constructs the actual chronological block matrix for any degree-band
schedule satisfying two simple conditions: all future batches have
zero output coefficients, and each older batch's effective polynomial
functional annihilates degrees that could depend on incorrect branch
values. A strong induction proves the simultaneous algebra-valued
prefix reconstruction. The theorem then enumerates the batches in
chronological order to obtain an ordinary explicit tableau.
The periodic-band specialization verifies these conditions using the
last multiple of the period d+1 and telescoping reconstruction.

[DyadicBudget.lean](../../lean/RKCert/ReviewedNative/DyadicBudget.lean)
defines the exact recursive dyadic stage budget and proves
that its sum over the first 2^k batch indices is k 2^k + 2.
[DyadicSampling.lean](../../lean/RKCert/ReviewedNative/DyadicSampling.lean)
uses nested degree-m samplers of cardinality C(m+1), and certifies
the actual ERK and prescribed-diagonal SDIRK tableaux of width
C(k+1)2^(k+1)+2C for every prefix up to order 2^(k+1).
The same matrix works for all output functionals and shorter prefixes.
No field assumptions are needed for this conditional schedule theorem;
a commutative ring suffices. The power-of-two result implies the
asymptotic quasi-linear width bound by rounding the required order up
to the next power of two.

## Monogenic models

[UnivariateDyadic.lean](../../lean/RKCert/ReviewedNative/UnivariateDyadic.lean)
constructs the nested sampling and reconstruction maps over every
infinite field. Evaluation on distinct nodes is injective on each
degree-bounded polynomial subspace, so a linear left inverse followed
by the target evaluation is the desired reconstruction.
For any surjective polynomial evaluation onto a finite-dimensional
algebra, selecting lifts of a finite basis gives a uniform degree bound.
The final theorem fixes a constant for the algebra alone, simultaneously
for every extension operator and every prescribed common diagonal.
This does not require separability or the field to be perfect.

The arbitrary finite-dimensional algebra result over infinite perfect
fields still uses the written directional-jet sampling construction.
The sharper non-power-of-two count in the original packet also remains
written. The separate exact rational replay constructs actual
tableaux and verifies every algebra-valued prefix on the fixtures,
as well as the stage-count schedule for P=2 through 2048.

## Audits

- ai-generated/lean/AuditRootDegreeSampling.lean: 11 declarations.
- ai-generated/lean/AuditDyadicSampling.lean: 32 declarations.
- ai-generated/lean/AuditUnivariateDyadic.lean: 12 declarations.

All on Lean 4.34.1, 4.36.0 and 4.37.1 with matching mathlib pins;
only standard axioms, no sorryAx.

## Subsequent algebraic reduction

The [monogenic cover theorem](../rk-tree-stump-monogenic-cover/README.md)
gives a shorter alternative to directional-jet sampling. It extends the
upper bound to every finite algebra over an infinite field whose residue
fields are simple extensions, without perfectness. The cover classification
is written; transfer and the coefficient-detection core are certified.
