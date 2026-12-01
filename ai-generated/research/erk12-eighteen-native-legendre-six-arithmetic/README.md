# Six exact cleared ordinary moments of shifted Legendre six

In ascending order the integer coefficients are
1, -42, 420, -1680, 3150, -2772, 924. For powers zero through five,
all six integral moments vanish. The common integer denominator is
27720; every literal denominator lies from one to twelve. No real
tableau-dependent inversion appears in the finite calculation.

The Lean module imports Init only and each moment theorem is kernel
checked without axioms. It passed stock 4.34.1, 4.35.0, 4.36.0 and
4.37.0-rc1 with one thread; for 4.36.0 use the full normal Lean
sysroot with the standard Init IR, not a stripped runtime missing
Init.Data.Iterators.Lemmas.Basic IR. No Mathlib was imported for any
version. Independent exact Fraction replay: python3 replay.py.
