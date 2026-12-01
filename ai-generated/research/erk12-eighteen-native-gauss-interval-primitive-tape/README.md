# ERK12: verified folded interval primitive tape

The unchanged portable `primitive60` executable encloses exactly 60 times the ordinary primitive of X multiplied by its selected product of linear factors. This theorem allows any list of up to four factors and any real values contained in the corresponding input and target intervals; it uses no numerical assignments or assumptions about distinctness. Folding, real evaluation and coefficient scaling are bound natively. Root-set enumeration and final arithmetic nonvanishing are separate modules.

Direct source: `ERK12WidthEighteenGaussIntervalPrimitiveNorm`. Verified with pinned Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. `primitive60_holds` depends only on propext, Classical.choice and Quot.sound.
