# Exact principal-error scaling in modified-midpoint extrapolation

For an even number \(k\) of modified-midpoint substeps, use the
standard endpoint smoothing
\[
 y_1=y_0+(h/k)f(y_0),\qquad
 y_{i+2}=y_i+(2h/k)f(y_{i+1}),\qquad
 \widetilde y_k=\tfrac12(y_k+y_{k-1}+(h/k)f(y_k)).
\]
For a nonautonomous equation the time arguments are the corresponding
substep times, equivalently augment the autonomous system with time.
Let \(A_k,\mathbf b_k\) be this explicit tableau.

**Theorem.** For each rooted tree \(t\) of order \(n\), there is a
polynomial \(P_t\in\mathbb Q[X]\) of degree at most
\(\lfloor(n-1)/2\rfloor\), independent of the even positive integer
\(k\), such that
\[
 \mathbf b_k^T\boldsymbol\Phi_t(A_k)=P_t(k^{-2}),
 \qquad P_t(0)=1/t!.
\]
Consequently any \(m\) distinct positive even substep counts
\(k_1,\ldots,k_m\) with extrapolation weights exact in \(X=k^{-2}\)
through degree \(m-1\) yield an order-\(2m\) method. For **every**
tree of order \(2m+1\), its elementary-weight error is a fixed
tree-dependent rational number times \(\prod_i k_i^{-2}\).
Changing the grid thus scales the whole signed principal-error
profile by exactly the same positive factor, in either normalization.

## Proof

Fix a tree \(t\) of order \(n\). Write \(V_t(i)\) for the Butcher
weight vector's stage-\(i\) component multiplied by \(k^{n-1}\) and
\(G_t(i)\) for the corresponding component of
\(A_k\boldsymbol\Phi_t(A_k)\) multiplied by \(k^n\). These are
independent of \(k\) whenever \(0\le i\le k\), by the substep
recursion. They extend to all nonnegative integer indices by
\[
 V_\bullet(i)=1,\quad
 V_{[u_1,\ldots,u_r]}(i)=\prod_{j=1}^r G_{u_j}(i),
 \quad G_t(0)=0,\quad G_t(1)=V_t(0),
 \quad G_t(i+2)-G_t(i)=2V_t(i+1).
 \tag{1}
\]
In particular \(V_t(0)=0\) unless \(t=\bullet\).

We claim that the even-index and odd-index restrictions of \(V_t\)
are polynomials in \(i\) of degree at most \(n-1\), each with
coefficient \(1/\prod_j u_j!\) at degree \(n-1\) and parity
\((-1)^{n-1}\). The two polynomials for \(G_t\) have degree at most
\(n\), leading coefficient \(1/t!\), and parity \((-1)^n\).
These assertions follow simultaneously by induction on the tree.
For a leaf, \(V=1,G=i\). For the induction step, the product
identity in (1) establishes the claim for \(V\).

For \(G\), the difference operator \(g(i+2)-g(i)\) maps the
degree-at-most-\(n\) polynomials onto the degree-at-most-\(n-1\)
polynomials over the rationals, with kernel the constants; this
follows from its triangular action on monomials, whose top
coefficient is \(2n\). On each parity subsequence, (1) and the
initial value therefore specify a polynomial of degree at most
\(n\) with the stated leading coefficient. To check parity, if
\(g\) solves the polynomial difference equation, so does
\((-1)^n g(-i)\), by the parity of the opposite-parity \(V\)
polynomial. The even polynomial has \(g(0)=0\), so the two
solutions agree. The odd polynomial has
\(g(1)=V_t(0)\) and \(g(-1)=-V_t(0)\), the latter by
the difference equation at \(i=-1\). Since \(V_t(0)=0\)
when \(n>1\), it too agrees with its reflected polynomial.
This establishes the induction.

Denote the even and odd \(G_t\) polynomials by \(g_e,g_o\).
Endpoint smoothing and (1) give, for even \(k\),
\[
 k^n\mathbf b_k^T\boldsymbol\Phi_t(A_k)
 =\frac{g_e(k)}2+\frac{g_o(k-1)+g_o(k+1)}4.
 \tag{2}
\]
The right side is a polynomial in \(k\) of degree at most \(n\),
parity \((-1)^n\), leading coefficient \(1/t!\), and zero
constant coefficient (use \(g_e(0)=0\) and
\(g_o(-1)=-g_o(1)\)). Dividing by \(k^n\) proves the claimed
polynomial in \(k^{-2}\), including its degree bound.

For \(x_i=k_i^{-2}\), extrapolation exactness gives
\(\sum_i w_i x_i^j=\delta_{j0}\) for \(0\le j<m\). Applying it
to \(X^m-\prod_i(X-x_i)\), which has degree less than \(m\),
gives
\[
 \sum_i w_i x_i^m=(-1)^{m+1}\prod_i x_i.
 \tag{3}
\]
For \(|t|\le 2m\), the degree bound is at most \(m-1\), proving
the order conditions. For \(|t|=2m+1\), (3) multiplies the fixed
coefficient of \(X^m\) in \(P_t\); its sign, symmetry scaling,
and tree factorial are unchanged by the grid. This proves the
whole-profile statement.

## Formalized polynomial step

`RKCert/ReviewedNative/CentralDifference.lean` proves the following
polynomial lemmas over every characteristic-zero field. For
\(Dg(X)=g(X+1)-g(X-1)\), the coefficient of degree \(n\) in
\(D(X^{n+1})\) is \(2(n+1)\), and all higher coefficients vanish.
Induction on degree therefore gives a lift \(Dg=f\) of degree at most
\(n+1\) with coefficient \(f_n/(2(n+1))\) at degree \(n+1\).
If \(f\) has parity \((-1)^n\), the projection
\[
 \frac{g(X)+(-1)^{n+1}g(-X)}2
\]
preserves both the difference and the top coefficient and gives the
desired opposite parity. The anchored-lift theorem additionally
fixes either the value at zero or the value at one (the latter
equals \(f(0)/2\)); for even output parity it assumes \(f(0)=0\).
These are precisely the two anchors in (1), with \(f=2V_t\).
The subsequent module `RKCert/ReviewedNative/MidpointTreeProfile.lean`
absorbs the forest factorial into the weight vector and the tree
factorial into its primitive, so that every top coefficient is one.
It proves the two parity-subsequence polynomial profiles inductively
for every `RKResearch.FiniteRootedTree`, and the degree, parity,
leading coefficient, and zero constant of the smoothed endpoint
numerator. These statements are verified on Lean 4.34.1, 4.36.0,
and 4.37.1. The module `MidpointTableauBridge.lean` constructs the literal
strictly lower-triangular matrix and the standard smoothed output,
identifies its normalized tree weights with those sequences, and
handles the substep scaling. Finally `MidpointInverseSquare.lean`
proves the inverse-square polynomial degree and constant and combines
them with the moment identity in `grid_error`. This certifies the
all-order normalized scalar tree-weight product law for arbitrary
positive even counts and moment-exact combination weights over any
characteristic-zero field. The generic `SharedOriginCombination.lean`
then proves that an arbitrary family of explicit tableaux over a
commutative semiring can share their zero initial stage without
changing any elementary weight of the linear combination. Its
chronologically reindexed matrix has exactly one plus the sum of
the noninitial stage counts. In `MidpointExtrapolationTableau.lean`
this gives a literal explicit tableau of width \(1+2\sum_i j_i\) with
order at least \(2m\) and the grid-independent signed principal
error product law. Lagrange interpolation establishes existence of
weights for any distinct positive half-counts over every
characteristic-zero field.

## Exact output cancellation frontier

Write \(k_i=2j_i\), with distinct increasing positive integers
\(j_i\). The branch combination weights are
\[
 w_i=\frac{j_i^{2m-2}}{\prod_{l\ne i}(j_i^2-j_l^2)}.
\]
Each branch has nonnegative output weights summing to one; its
initial and final stage weights are \(1/(2k_i)\), and interior
weights are \(1/k_i\). Sharing the initial stage yields stage count
\(1+2\sum j_i\) and exact output L1 norm
\[
 \sum_i |w_i|(1-1/(4j_i))+
 \left|\sum_i w_i/(4j_i)\right|.
\]
The principal-error norm ratio to the minimum-width grid
\(j_i=i\) is \((m!/\prod_i j_i)^2\); this is a ratio of norms,
not squared norms.

`midpoint_grid.py` enumerates every increasing grid up to the
stage cost of order-matched Euler extrapolation and minimizes output
L1 exactly at each budget. The complete count is 227, 4,945 and
115,305 grids at orders 12, 16 and 20 respectively. All arithmetic
is rational, not numerical optimization. The complete [joint frontier](MIDPOINT-JOINT-FRONTIER.md) is now also
available; this earlier search is the one-objective
minimum cancellation at each stage budget, with the resulting
principal norm reported without further optimization. The best
cancellation at the largest budget is:

| Order | Minimum-width stages / L1 | Maximum-budget stages / L1 | Optimizing j | Principal norm ratio |
|---:|---|---|---|---:|
| 12 | 43 / 25.14 | 67 / 1.81 | 1,2,3,4,6,17 | 25/289 |
| 16 | 73 / 114.58 | 121 / 1.99 | 1,2,3,4,5,6,10,29 | 784/21025 |
| 20 | 111 / 536.19 | 191 / 2.20 | 1,2,3,4,5,6,7,9,15,43 | 256/16641 |

The 592 individual tree comparisons at orders 2, 4, 6 and 8 pass
exactly, including vanishing lower grades and the signed principal
ratio. The two extra order-12 grids independently pass the full
multiset Gram norm calculation in both normalizations. All nine
tested grids pass the augmented-span order checker.

The [Lean polynomial moment theorem](../../lean/RKCert/ReviewedNative/ExtrapolationPrincipalMoment.lean)
proves (3) and the resulting exact error formula for any polynomial
of degree at most \(m\), over an arbitrary nontrivial commutative
ring satisfying the assumed moments. The tree-specific parity proof of (1)–(2) is now Lean-formalized
in MidpointTreeProfile, MidpointTableauBridge, MidpointInverseSquare,
and MidpointExtrapolationTableau.

## Matched-work experiment

`midpoint_grid_probe.py` checks three grids per order (minimum
width, middle of the minimum-cancellation staircase, and maximum
budget). All output cancellation norms are checked directly on the
tableaux. The 288 solves use the same eight ODE mechanisms, time
interval, and work budget as the earlier high-order controls, now
including 256 significand bits. References are doubled from 512
to 1024 bits and checked against truncation error. At order 20 the
minimum-cancellation grid dramatically improves finite-precision
error, yet the minimum-width grid takes six steps rather than four
and remains preferable in the truncation-dominated high-precision
comparison:

| Precision | Order-20 minimum width | Middle | Minimum cancellation |
|---:|---:|---:|---:|
| 24 | 8.68e-8 | 5.39e-8 | 3.24e-8 |
| 53 | 1.80e-15 | 6.61e-17 | 5.22e-17 |
| 113 | 5.24e-34 | 4.50e-35 | 3.99e-35 |
| 256 | 2.61e-55 | 6.08e-55 | 1.34e-53 |

Entries are median absolute endpoint errors. These are controlled
experiments, not a broad unbiased ODE sample. There is no claim
that the larger grid is universally preferable or that a stage-count
bound has improved. The common signed profile identifies a clean
truncation direction; output cancellation and work remain distinct.

For an all-order construction with bounded or vanishing output cancellation,
see [rounded reciprocal grids](BOUNDED-MIDPOINT-GRIDS.md).

For a higher-grade extension of the scalar profile law, see
[higher error profiles](MIDPOINT-HIGHER-ERROR.md).
