# Shifted Euler polynomial and the two-root contradiction

Over any characteristic-zero field, a nonzero polynomial
satisfying the Euler equation \(XG'=\mu G\) is a monomial.
After a shift, a nonzero polynomial satisfying
\((X-a)F'=\mu F\) can only have roots at \(a\), so two
distinct roots give a contradiction. No real ordering or
polynomial splitting assumption is needed.

This is the polynomial core of the one-free fixed-model
rigidity test, not the transfer from actual rooted grades.

Replay the two listed files on Lean 4.36.0 with the pinned
Mathlib. Source and fresh importer passed in 1.247 s and 0.829 s
without lint warnings. All three endpoints use only propext,
Classical.choice and Quot.sound.
