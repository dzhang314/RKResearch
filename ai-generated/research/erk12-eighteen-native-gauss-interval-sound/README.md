# ERK12: exact integer intervals interpreted in the reals

`ERK12WidthEighteenGaussIntervalSound.lean` gives the real interpretation of the portable integer interval operations. It proves the point, addition, negation and multiplication rules (including min/max corner products), that a nonzero computed strong sign precludes real zero, and that the rational real boxes satisfy the exact interval interpretation. All statements are denominator-aware and no float computation enters the proofs.

Direct project source: `ERK12WidthEighteenGaussRealRootBoxes`; local Mathlib imports are as declared. Checked with pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; all printed axioms are standard only. Interpretation of the polynomial evaluation tape and completeness of its subset enumeration are separate work. This packet on its own is not an omitted-primitive certificate or a tableau exclusion.
