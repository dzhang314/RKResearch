# Actual clock–defect pairs and a finite root budget

Two independent elementary pieces of the all-dirty strict SDIRK8 analysis:

* **Generic** `PolynomialFibreBudget.lean`: a finite set whose projected fibre cardinalities are bounded by the corresponding root multiplicities has cardinality at most the degree of the polynomial. This holds over an integral domain; no splitting field, analytic order, or RK hypotheses are used. A separate simple cardinality lemma turns a uniform bound on finite subsets into exhaustion at the attained bound.
* **Actual tableau** `SDIRK8LegendreDistinctPairs.lean`: order eight, lower triangularity, all diagonal entries nonzero, width at most ten, and a nowhere-zero element of the genuine grade-two homogeneous defect space imply distinct pairs of the actual clock and that defect. Multiplication by the defect replaces the Volterra image in each tight grade step. Equality at two coordinates then propagates through grades zero, two, four and six, contradicting the full grade-six space. This needs neither an individually live output weight nor a common diagonal nor a graph. In characteristic zero the three genuine elementary-weight probes also give the cubic trace relation of weighted degree at most five, with coefficients represented as observable clock polynomials of degrees three and one.

The quartic counterpart is already independently checked as `Legendre.normalized_factor`. The new cubic is the physical equation, but this packet does not assert covariance of its coefficients, two midpoint stages, or the exclusion of an entire SDIRK8 chart. It is unrelated to numeric replay for the covered P34 factors.

## Replay

```sh
python3 -Bu replay.py --ancestor PATH_TO_COLD_OR_VERIFIED_OVERLAY \
  --source-checkout PATH_TO_RKResearch/ai-generated/lean \
  --library-root PATH_TO_LAKE_PACKAGES --lean PATH_TO_LEAN_4_36 \
  --output ABSENT_OVERLAY
```

The two source files were clean on Lean 4.36.0. A fresh audit imported the new objects and reported only propext, Classical.choice and Quot.sound for all four public declarations. The copy of the audit in this packet uses their final canonical module paths and remains to be independently replayed with that path spelling. The two proof sources are byte-identical to the worker-checked modules.
