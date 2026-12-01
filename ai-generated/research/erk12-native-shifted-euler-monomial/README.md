# Native shifted Euler equation

For a nonzero polynomial F over a characteristic-zero field, the
polynomial equation (X-a) F' = t F forces F to be one shifted monomial
with leading coefficient unchanged and t equal to its natural degree.
The proof translates by a with the Taylor ring homomorphism, compares
coefficients, and uses injectivity of natural casts in characteristic
zero. Any root of F equals a.

Endpoints: `shifted_euler_forces_single_power` and
`root_of_shifted_euler_eq_shift`. This is standalone polynomial algebra,
not a tableau result. Direct imports: Mathlib.Algebra.Polynomial.Taylor
and Mathlib.Tactic.LinearCombination. A single-thread direct
Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
check completed in 1.627 seconds and both axiom prints were
[propext, Classical.choice, Quot.sound].
