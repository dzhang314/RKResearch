# Sharp upper bound: algebraic circuit core

This is the first formalization stage of the sharp upper construction in
Marlon Moenius, *The stage threshold for real explicit Runge–Kutta methods of high order, with rates*,
[Zenodo 25683014](https://doi.org/10.5281/zenodo.25683014), Section 4.
The checked results below are **not yet a certified ordinary-order upper
bound**. The existing lower-bound certificate is independent of this work.

The circuit width in the paper is $w$. Write $n=w-1$, $W=n+2d$.
The state consists of $dW$ scalar coordinates. The terminal decoder is
linear and recovers every model word of length at most $n$ from inputs of
degree below $N$, provided the stated two spectral identities hold.
The theorem `exists_spectral_square_state_circuit` formalizes this
pre-diagonalization construction over any characteristic-zero field.

The implementation separates five logically distinct components:

- `SquareCircuitState`: the finite rectangle of scalar coordinates,
  the grade-dependent validity condition $k+s\le t$, linear letters,
  preservation under one letter and arbitrary finite words, and the exact
  block companion action. In early batches only the delayed contribution
  is disabled; the local companion coefficients are still present.
- `SquareCircuitPolynomial`: the existing native graded primitive,
  its clock commutator, the derivative conjugacy of the shifted clock,
  a Pascal recurrence for normal-order coefficients, and the realization
  of the abstract state as polynomial moments.
- `SquareCircuitReadout`: sum-of-jet functionals, separation by
  polynomial interpolation and root multiplicity, and one fixed linear
  decoder using exactly the finite state space.
- `SquareCircuitSpectral`: conversion of a site-annihilating polynomial
  and a differential annihilator into the monic normal-order relation.
  The actual diagonal companion coefficients are proved explicitly,
  rather than imported as a separate assumption.
- `SquareCircuitDifferential`: the canonical expansion of any product
  of factors $(1-X^2)\partial^2-X\partial+\lambda$ into coefficient
  polynomials. The coefficient of derivative order $j$ has degree at
  most $j$, the highest coefficient after $m$ factors is
  $(1-X^2)^m$, and all coefficients above order $2m$ vanish.

The remaining inputs to the local solver are the Chebyshev-node sum
annihilation and the existence of a pencil with distinct nonzero split
roots across batches, followed by the causal diagonal change of basis.
The nonlinear dense lifts, adjoint endpoint, and asymptotic schedule also
remain to be formalized. No new unconditional stage-count bound is
asserted here. The polynomial identities themselves are formal algebra;
the ordered-field requirements enter in selecting split roots.

`ai-generated/lean/AuditSquareCircuitCore.lean` imports the actual
formal modules and checks 88 declarations. The audit passed Lean
4.34.1, 4.36.0, and 4.37.1, with only standard Lean axioms.
