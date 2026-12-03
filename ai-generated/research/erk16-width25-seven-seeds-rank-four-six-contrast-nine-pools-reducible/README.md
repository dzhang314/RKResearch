# Rank-four six contrasts with nine pools: the reducible beta pencil

Consider an original strictly explicit 25-stage tableau of
ordinary order sixteen over characteristic zero or \(103\).
Assume \(f_7=7,\ f_8=10\) in rooted grade (size minus one),
exactly seven numerical reflected quadratic-seed labels,
original blind rank four, six numerical true contrasts,
nine nonzero signed \(yb\)-pools, and the original origin
a true contrast. Write \(\Psi\) for the monic nine-pool
hull and \(F=\Psi/(Y-1)\). If
\[
                     F=B(Y)(Y-\lambda),\qquad B=J_7
\]
for the monic weight-\(Y(1-Y)\) Jacobi polynomial \(J_7\),
this chart is impossible in the two stated domains.
Equivalently, the \(J_6\) coefficient in
\(F=YJ_7+\mu J_7+\eta J_6\) must be nonzero in a
surviving chart. No forward mask, blind-leakage-zero
assumption, or full width-25 exclusion is used.

## 1. The original pool and reverse data

Write \(y=1-c\) and \(d=2A^{\mathsf T}(yb)-y^2b\).
The [full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), the original full \(E_8\) band
and the genuine degree-\((4,3)\) bounds for the actual
base pair \((Q,P)\), \(Q\ne0\), with true contrast
\(V=ybQ(y)-dP(y)\). The physical count
\(14+4+6+1=25\) forces fourteen seed rows
and six distinct physical true contrast rows. By the
[seventh-seven rank lemma](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md),
at least four of the seven numerical seed labels
have \(Q\ne0\): the eight-dimensional clock span has
seed rank \(\min(5,s)\) and seed kernel of dimension
at most four. Each distinct true contrast contributes a
nonzero pool: its possible seed contribution sums to
zero by the true pointwise fit and the zero signed
\(d\)-pool. The three other nonzero pools are seed-only,
at distinct roots of \(Q\) by the same relation.
The true contrast origin supplies the reflected label
\(1\); removing it from \(\Psi\) leaves eight distinct
roots outside \(\{0,1\}\) of the stated beta pencil,
by the first six paid \(Y(1-Y)\) moments.

The original last and prior true contrast labels \(a,b\)
are distinct nonzero roots of \(F\). The
[original grade-eight reverse port](../erk16-paid-physical-weak-ingress/README.md)
gives
\[
             I_{0,a}(YQ)=I_{0,a}(Y^2Q)
                          =I_{0,b}(Y(Y-a)Q)=0 .
\]
This is strict physical chronology. Their polynomial
normalization is the three-row system \(S_j,U_j\)
of the
[eight-pool scalar proof](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md),
before reduction or any division at a specialized value.
For direct evaluations on an arbitrary quartic
\(Q=\sum q_jY^j\), the first two solved rows are
\[
 \begin{split}
 q_0-3a^2q_2/10-2a^3q_3/5-3a^4q_4/7&=0,\\
 q_1+6a q_2/5+6a^2q_3/5+8a^3q_4/7&=0 ,
 \end{split}
\]
and the third is \(\sum_{j=2}^4q_jU_j(a,b)=0\).
The exact factor in the original prior primitive is
\(b^2(b-a)^2\), nonzero before specialization.

## 2. Three geometric tests on the reducible pencil

Since \(F\) is squarefree in the original chart, its
possible additional root \(\lambda\) is distinct from
the seven \(B\)-roots. Only three placements remain.

* **Both marked roots belong to \(B\).** At least two
  of the three missing seed-only roots belong to \(B\)
  as well. On the two-dimensional normalized reverse
  quartic plane at \(a,b\), these two other labels give
  two independent evaluations. All \(7\cdot6\binom52=420\)
  geometric choices are checked.
* **Only the last mark \(a\) belongs to \(B\).** All
  three missing roots belong to \(B\). On their monic
  cubic times an affine fit, the two normalized last
  rows at \(a\) already have rank two. All
  \(7\binom63=140\) choices are checked; the value of
  the other marked node is not needed.
* **Only the prior mark \(b\) belongs to \(B\).**
  Again the three missing roots belong to \(B\).
  Keep all three normalized rows on their cubic times
  an affine fit, now with *arbitrary* last variable
  \(a\). The gcd of the three two-by-two minors as
  univariate polynomials in \(a\) is one in each of
  the 140 geometric cases. No endpoint or leading
  degree guard on its specialization is imposed.

The replay works over the degree-four splitting field
of the reduction of \(B\), checking all geometric
choices rather than just prime-field clocks.
This proves the obstruction in characteristic \(103\).

## 3. Lift, including a possible escaping last root

Over characteristic zero the rational necessary
scalar equations, including the root separations and
an indicated nonzero fit coefficient, may be checked
over \(\overline{\mathbb Q}\) by the weak Nullstellensatz.
At any place over \(103\), the monic \(B\)-roots are
integral and their reductions remain mutually distinct,
because \(\bar B\) is squarefree. Scale the appropriate
fit plane coordinates projectively to be integral
with a unit entry. Thus both cases with last root in
\(B\) reduce directly on the checked original rows,
irrespective of integrality of the other root in the
second case. In the third case with \(a\) integral,
reduce the normalized polynomial rows and use the
univariate unit gcd, even if numerical labels coincide
on reduction.

If the third case has \(a\) of negative valuation,
set \(s=1/a\). Solve the two actual unmasked last
equations instead for the two highest coefficients:
\[
 \begin{split}
 q_3&=-3q_2s-(15/2)q_1s^2-20q_0s^3,\\
 q_4&=(21/10)q_2s^2+7q_1s^3+21q_0s^4.
 \end{split}
\]
After primitive projective normalization all \(q_i\)
are integral. The reduced nonzero fit would have
degree at most two, but the three monic missing
linear factors at distinct integral \(B\)-roots still
divide it. This excludes the escaping case. Hence the
whole reducible-pencil arm fails over characteristic zero
as well, without converting the genuine mixed pencil
to the reducible case.

Run with Python and python-flint:

    python3 replay.py
