# ERK12: exact real omitted Gaussian primitive

`GaussIntervalSubsets` proves that every set of up to four selected real roots distinct from the target is matched by an enumerated mask and by exactly the same nodal polynomial. This uses injectivity of the six real numeric labels, nodup of the selected indices, and exact finite-set product transfer. The sign theorem reads the unchanged finite Bool/Int table through its checked standard-axiom `decide` facts.

`RealGaussOmittedPrimitive` combines these with exhaustive real root boxes and the verified interpretation of the folded and scaled tape. Thus for every real root x of the fixed shifted Legendre six polynomial, and every set T of at most four other distinct roots, the ordinary primitive of X times the monic hull of T is nonzero at x. There is no assumed numerical identification, tolerance, real solver, compiled proof axiom, or claim over an arbitrary nonreal field.

Cold order: GaussIntervalSubsets, then RealGaussOmittedPrimitive; require GaussIntervalPrimitiveTape from the previous frozen packet, published exact interval semantics and portable table, as in the source imports. Checked on pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; all endpoint axioms are propext, Classical.choice and Quot.sound.
