# Optimal universal tableau over rings by a height-ordered Newton grid

This strengthens the earlier semilocal-ring construction: no
semilocality, field structure or Noetherian hypothesis is necessary.
It concerns a **single fixed matrix with variable output weights**
realizing all prescribed tree weights, not the minimum number of
stages for classical order $p$.

Let $R\ne0$ be a unital commutative ring and $p\ge1$. Suppose
$R$ contains a grid $x_0,\ldots,x_{p-1}$ with pairwise unit
differences. Translate the grid so that $x_0=0$. Let $T_p$
denote the ordinary unordered rooted trees of order at most $p$.
There exists a universal explicit matrix with exactly $|T_p|$
stages. The same width is optimal for unrestricted, DIRK, ERK and
each prescribed common diagonal. In particular the theorem applies
over every nonzero ring in which $(p-1)!$ is invertible.

## Proof

For a tree $t$, write $\alpha_t(u)$ for the multiplicity of
child tree $u$ immediately joined to its root. The extension
values desired at stage $t$ are $x_{\alpha_t(u)}$.
We construct one stage per tree, in increasing order of height,
and prove the stronger identity

$$
 \Phi_v(A)_t=\prod_u x_{\alpha_t(u)}^{\alpha_v(u)}
 \qquad(t,v\in T_p).
\tag{1}
$$

The empty product is one. For a fixed height cutoff the exponent
vectors of the corresponding trees are a lower set: if
$0\le\beta\le\alpha_t$ coordinatewise, deleting root branches gives
another tree of no greater order or height.

For any finite lower set $L$, the monomial evaluation matrix
$V_{\alpha,\beta}=\prod_u x_{\alpha(u)}^{\beta(u)}$ on the
corresponding grid is invertible over $R$. Indeed the multivariate
Newton polynomials

$$
 N_\beta(z)=\prod_u\prod_{j<\beta(u)}(z_u-x_j)
\tag{2}
$$

are a unitriangular change of basis from the monomials under an
order extending coordinatewise comparison. The matrix of their
evaluations on the grid is triangular under that same order,
with diagonal entries $\prod_u\prod_{j<\alpha(u)}
(x_{\alpha(u)}-x_j)$, all units.

Start with the leaf stage, whose row is zero. Suppose all stages
of height less than $h$ have been constructed, satisfy (1), and
read only earlier height layers. Their weight matrix restricted to
trees of height less than $h$ is invertible by the lower-set
argument. For each new tree $t$ of height $h$, solve against
this square weight matrix to choose its stage coefficients so that
the extension value on every earlier-height tree $u$ is
$x_{\alpha_t(u)}$. These coefficients exist over $R$ because the
matrix is invertible. The extension value on a tree $u$ of height
at least $h$ is automatically zero: its weight vanishes at every
earlier-height stage by explicit chronological layering. This is
also the desired value because $\alpha_t(u)=0$.

Thus for every possible child through order $p-1$ the extension
value is exactly the designated grid coordinate. Taking the product
over the root children gives (1) for every tree $v$. The new
stages read only the earlier layers, so the construction preserves
strict triangularity. Proceed to the maximum height to obtain
the square matrix on all $T_p$, which is invertible again by
(2). Every prescribed output then follows by solving the linear
output system.

The lower bound on a universal width is valid even over rings with
zero divisors: reduce a fixed surjective output map
$R^s\to R^{T_p}$ modulo any maximal ideal of the nonzero ring;
surjectivity of the reduction gives $s\ge |T_p|$ by dimension over
the residue field. A simultaneous scalar shift of the extension
operator and stage matrix acts by an invertible transformation on
the prescribed finite prefix, so adding any common diagonal gives
a universal tableau of the same width.

The assumption on factorial units supplies the grid of integers
$0,\ldots,p-1$. For $p=1$ a single stage suffices directly.

## Why ordering by height matters

An order-ordered construction can leave nonzero extension values
at old rows on newly introduced child trees. This makes it
difficult to select an actual complementary set of basis rows
over a general ring. Height-ordered construction avoids that
issue altogether: high-child values are exactly zero at old
stages, not merely unspecified. The same Newton matrix therefore
persists at each height layer.

For finite fields with $q<p$, replace $T_p$ by the set of
reduced-positive-multiplicity normal trees and use the full
$q$-element grid. The same proof applies: the normal exponent
vectors are still a lower set, and the finite-field power identity
identifies every ordinary tree with its normal representative.
In either case the stage count is exact.

## Verification status

The ordinary-tree height-grid specialization is a written proof,
not yet an end-to-end Lean theorem. The exact replay checks actual
tableau weights, height causality, all grid identities, inversion and
unit pivots over rational localizations, prime-power and mixed
composite rings, and small finite fields with reduced trees.

The companion Lean developments certify the generic tensor-grid
criterion over unit-separated rings, the full recursively feasible
module and its rank lower bound, the lower-set Newton determinant,
and the actual height-grid assembly from abstract exponent
multiplicity data. In particular
`LowerSetGrid.lowerSet_grid_det_unit` proves (2)'s invertibility,
and `HeightGridAssembly.exists_lowerSet_height_grid` constructs the
actual optimal-size explicit stage matrix assuming the finite
lower-set and height hypotheses on the index data. The remaining
Lean bridge is to instantiate these hypotheses for the ordinary
tree signatures. The proof above supplies that combinatorial
bridge in mathematical prose.
