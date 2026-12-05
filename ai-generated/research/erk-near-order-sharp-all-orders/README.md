# Sharp coefficient growth for approximate order at every order

For a real explicit tableau with exactly $p$ stages, define

$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
$$

**Theorem.** For every fixed integer $p\ge5$,

$$
 \boxed{\inf_{M\le R}\delta=\Theta_p(R^{-2/(p-4)})\quad(R\to\infty).}
 \tag{2}
$$

Equivalently, there is a constant $K_p>0$ such that
$M^2\delta^{p-4}\ge K_p$ for every real $p$-stage explicit tableau,
and rational families attaining the indicated exponent. No lower-order
condition is required to hold exactly. The optimal leading constants
are not asserted.

## Proof organization

The two inequalities are supplied by the following independently
reviewed mathematical arguments, with exact symbolic arithmetic
replays. These are not yet a unified Lean formalization.

- Attainment: [the general constructive extension](../erk-near-order-balanced-hermite-confluent/extensions/README.md).
- Orders [five](../erk-near-order-five-quadratic/README.md),
  [six](../erk-near-order-six-universal-linear/README.md) and
  [seven](../erk-near-order-seven-sharp-two-thirds/README.md):
  the sharp individual obstructions.
- [Uniform distance-at-least-two clock constraint and the even-order proof](../erk-near-order-contiguous-clock-sharp-even/README.md):
  reduces every extended-real limiting clock sequence with vanishing
  residual to initial zeros, at most two consecutive exceptional
  positions, and terminal ones. It excludes every even-order
  sharp-cap counterexample and reduces the odd case to six geometries.
- For odd $p\ge9$, the [two-nonendpoint](../erk-near-order-odd-contiguous-two-nonendpoints/README.md),
  [monotone one-nonendpoint](../erk-near-order-odd-monotone-one-nonendpoint/README.md)
  and [swapped one-nonendpoint](../erk-near-order-odd-swapped-one-nonendpoint/README.md)
  proofs exclude all six remaining geometries.

In particular the infimum of the residual without a coefficient cap is
zero, but it is never attained. All nearly order-$p$ methods with $p$
stages must develop unbounded coefficients in a quantitatively sharp way.
This is a conditioning obstruction for approximate order, not a change
in the minimum number of stages for exact order, and not a bound on
actual ODE error or floating-point arithmetic error.

## Coefficient domains

The lower inequality transfers to every ordered field: choose a
positive rational $K_p$ strictly below the real infimum, formulate the
inequality using finite polynomial inequalities, transfer to real
closed fields, and restrict to ordered subfields of their real closures.
The rational constructions provide parameterized matching rates in
ordered fields wherever their parameter limits are meaningful.
The all-cap fractional-power asymptotic statement in (2) is asserted
over the reals; a non-Archimedean ordered field need not contain the
fractional powers needed to express the same asymptotic convention.
