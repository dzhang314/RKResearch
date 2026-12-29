# Formal finite-prefix obstructions

The bounded-grade annihilator argument in this packet has a shared
Lean core in [FilteredStump.lean](../../lean/RKCert/ReviewedNative/FilteredStump.lean).
The chronological arguments extend that core in
[FilteredChronological.lean](../../lean/RKCert/ReviewedNative/FilteredChronological.lean).
Both reuse formal rooted-sum combinations, filtered diagonal-shift
infrastructure and stump definitions rather than introducing a second
tree calculus.

## Nonsplit obstructions

* Substitution into a stump of cost \(H\) increases the grade bound
  by at most \(H\); the resulting scalar is a linear pairing.
  Prefix agreement through order \(p\) implies agreement of these
  pairings of combined grade at most \(p-1\).
* A combination of grade \(G\) whose stage values lie in a list of
  length \(m\) is annihilated by the rooted-sum product of its
  differences from the list entries. Its grade is at most \(Gm\).
* A nonzero square-zero algebra element cannot be annihilated by
  a product of distinct linear factors over the ground field.
  Neither can an element whose image in a field factor is outside the
  ground field. These facts are formalized separately.
* Finite-dimensionality of the dual and stump separation imply a
  uniform finite observation-cost bound; membership in the span of
  tree weights implies a finite-grade representative.
* Combining these statements gives the uniform obstruction
  \(p<Gs+H+1\) to matching prefixes with \(s\) RK stages,
  independent of sparsity. Over a finite ground field \(K\), replacing
  the distinct stage values by all of \(K\) gives a uniform order
  obstruction independent of \(s\).

The uniform results are stated for a reachable observable algebra element
satisfying the square-free polynomial nonvanishing criterion. Both the
square-zero and field-factor criteria imply this hypothesis. The
finite-dimensional classification is now also formalized in
[NonSplitClassification.lean](../../lean/RKCert/ReviewedNative/NonSplitClassification.lean).
A reduced finite-dimensional commutative algebra is a product of its
residue fields; if each is the ground field, the algebra is split.
Otherwise, lift an element outside the ground field in a residue field.
In the nonreduced case, a nonzero square-zero element supplies the
obstruction instead. Conversely, for a split algebra, the distinct
coordinate values of an element give a square-free annihilator.
This establishes the equivalence between splitting and individual
split square-free annihilation, and yields the uniform linear width
bound and finite-field cutoff for every reachable observable nonsplit
finite-dimensional commutative algebra, with no separate obstruction
hypothesis.

## Chronological obstructions

A common lemma expresses the essential mechanism. Suppose a formal
operation increases grade by at most \(d\), advances the initial zero
prefix in a candidate tableau by one coordinate, and can be iterated
\(s\) times without annihilating its initial reference element. If the
initial grade bound is \(G\) and the observation cost is at most \(H\),
then prefix matching forces
\[
p<G+sd+H+1.
\]
The proof iterates the operation exactly \(s\) times, uses chronological
vanishing to make the candidate vector zero, then uses a bounded-cost
stump to separate its nonzero reference counterpart. The operations
are allowed to vary from step to step.

* For a split reference model, a commutator of the extension matrix
  with coordinate multiplication advances chronological vanishing
  for any lower-triangular candidate. Left multiplication by the target
  coordinate selects a nonzero off-diagonal entry in the reference
  model. Following a periodic cycle gives \(d=2G+1\). No assumption
  of idempotence of candidate weight vectors is made.
* If the candidate has prescribed common diagonal \(a\), subtraction
  of \(aI\) followed by coordinate multiplication advances
  chronological vanishing with \(d=G+1\). A reference diagonal mismatch
  gives a nonzero eigenvalue on the corresponding coordinate. This
  includes ERK by taking \(a=0\); the grade constants are independent
  of the candidate's common diagonal.
* The bounded-grade pairing also transfers linear independence of
  any finite family of low-grade combinations from the observable
  reference model to a sufficiently long matching candidate.
  In particular, a split-coordinate model of dimension \(d\) requires
  at least \(d\) stages once \(G+H+1\le p\).
* The uniform split-model theorem selects a common \(G,H\) from
  reachability of the coordinate idempotents and separation by stumps,
  and proves all three lower bounds, over any field, for every matching
  tableau. The periodic-walk lemma gives the directed-cycle hypothesis
  from a finite cyclic sequence of nonzero edges.

The upper bound \(dp\) for a split model, with \(d\) coordinates, also
follows from the previously certified
[PrefixLayers.lean](../../lean/RKCert/ReviewedNative/PrefixLayers.lean)
construction, including a prescribed common diagonal. Thus the
underlying linear-growth bounds and eventual dimension floor are
formalized. The combinatorial topological-order characterization
and quantitative nonsplit upper interpolation bounds remain written.

## Audits

- ai-generated/lean/AuditFilteredStump.lean: 26 declarations.
- ai-generated/lean/AuditFilteredChronological.lean: 26 declarations.
- ai-generated/lean/AuditNonSplitClassification.lean: 4 declarations.

All compiled on Lean 4.34.1, 4.36.0 and 4.37.1 with matching mathlib
pins; only standard Lean axioms, no sorryAx.
The original checksummed replay packet remains unchanged.

## Subsequent upper-bound improvement

The [dyadic sampling construction](../rk-tree-stump-dyadic-sampling/README.md)
improves the nonsplit triangular upper bound from quadratic to
O(p log p) over infinite perfect fields. Its root-degree reuse
mechanism is formalized in RootDegreeSampling.lean and the complete
schedule is independently replayed in exact rational arithmetic.
The lower bound remains linear; the full scheduled construction
is still a written proof.

The full scheduled construction and power-of-two width count
are now also certified, conditional on nested linear-sized samplers
(ChronologicalSampling.lean, DyadicBudget.lean, DyadicSampling.lean).
For monogenic finite algebras UnivariateDyadic.lean constructs these
samplers over any infinite field, including imperfect fields.
For general finite algebras the directional-jet sampling argument
remains written mathematics.
