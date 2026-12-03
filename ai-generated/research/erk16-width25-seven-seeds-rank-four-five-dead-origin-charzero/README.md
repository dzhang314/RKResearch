# Characteristic-zero lift of the extra-dead-origin five-contrast exclusion

An original strictly explicit 25-stage tableau of ordinary order
sixteen over a characteristic-zero field cannot have \(f_7=7,\ f_8=10\)
in rooted grade (size minus one), exactly seven numerical reflected
seed labels, original blind rank four, five distinct numerical true
contrasts and an extra dead physical origin. In particular this
excludes that scoped real chart. There is no unrestricted stage-floor
claim, and no conclusion about the nonsaturated nine-pool cell with
a nondead physical origin.

## 1. The scalar target and why reduction is not automatic

The [direct characteristic-103 proof](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md)
earns its scalar input in the original physical tableau.
There are exactly eight nonzero \(yb\)-pools; five are true contrasts
and three are seed-only roots of the actual nonzero quartic-or-lower
\(Q\). Their true monic hull is
\[
             \Psi(Y)=J(Y)+uB(Y),\qquad J=J_8,\quad B=J_7
\]
for the weight-\(Y\) monic Jacobi polynomials. The last and previous
actual contrast labels \(a,b\) are distinct nonzero roots of \(\Psi\),
and \(Q\) has a monic degree-three divisor consisting of three
different roots of \(\Psi/((Y-a)(Y-b))\).
The same original three paid reverse stops hold. We prove this
scalar system impossible in characteristic zero; we do not
assume reduction of the original tableau, its nodes, or \(u\).

Every displayed necessary scalar equation and its nonzero guards
are rational polynomial conditions, by recording the three
missing roots, their separation from the two marked roots, and
the coefficients of \(Q\). Normalize one nonzero coefficient
and encode separations and nonzero marked labels by an inverse.
If a solution exists in any characteristic-zero field, the
resulting polynomial ideal over \(\mathbb Q\) is proper, hence a
solution exists over \(\overline{\mathbb Q}\) by the weak
Nullstellensatz. Work in a number field containing that solution
and all roots of \(\Psi\), with a valuation over \(103\).
The Jacobi and normalized reverse row coefficients are integral
at that prime, by the pinned Rodrigues calculation and the
denominators of the displayed rows in the direct proof.

## 2. Integral pencil: preserve the full cubic divisor

If \(u\) is integral, the monic \(\Psi\) has integral
coefficients, so all its roots are integral. Normalize \(Q\)
to integral projective coefficients with at least one a unit.
The two last primitives and the earlier masked primitive,
divided by the actual nonzero factors as in the direct proof,
give before reduction
\[
        Q=\sum_{j=2}^{4}q_j S_j(Y;a),\qquad
        \sum_{j=2}^{4} q_j U_j(a,b)=0 .
\]
These are polynomial equations in integral coefficients.
In particular if the actual \(a,b\) specialize to the same
value the divided third row is still paid before specializing.
All divisions by the marked linear factors and the missing
monic cubic remain exact on reduction, by monic polynomial
division. Thus even if missing roots collide with one another
or with a marked root, the reduced divided hull and \(Q\)
still share a degree-three divisor with its full multiplicity.

In the special fibre, \(B(a)\ne0\) by coprimality of \(J,B\).
A repeated zero cannot be a root of the special \(\Psi\):
\(B(0)\) and \(B(0)J'(0)-J(0)B'(0)\) are units.
Therefore \(a,b\) do not both reduce to zero,
and at least one of the two normalized pivots \(U_2,U_3\)
remains a unit. The previously verified compact finite
scalar statement permits every other endpoint and collision.
It excludes the resulting special-fibre solution.

## 3. Nonintegral pencil: exactly one escaping root

If \(u\) is not integral, put \(\varepsilon=1/u\).
In reciprocal variable \(Z\), the polynomial
\[
             Z^8\bigl(B(1/Z)+\varepsilon J(1/Z)\bigr)
\]
has unit leading coefficient and reduction
\(Z\bigl(Z^7\bar B(1/Z)\bigr)\).
At \(103\), \(\bar B\) is squarefree of degree seven with
nonzero constant term. The reciprocal polynomial thus has
eight distinct reduced roots, one of which is zero.
The original \(\Psi\) has no zero root here, since \(uB(0)\)
dominates \(J(0)\); all eight reciprocals are integral.
Factoring and reducing the monic-normalized reciprocal
polynomial now shows that exactly one root of \(\Psi\) escapes
the valuation ring. The other seven reduce bijectively to
the seven distinct nonzero \(B\)-roots. This argument uses
neither no-collision assumptions on an original tableau
nor a strictly ordered coefficient field.

There are four possibilities for the escaping root.

* **Neither marked nor missing.** The two marked roots reduce
  to distinct \(B\)-roots and there are three different finite
  missing roots. Keep the normalized rows \(S_j,U_j\) in the
  reduced two-dimensional fit plane and impose the three
  remaining evaluations. The replay verifies rank two in
  all \(7\cdot6\binom53=420\) choices.
* **One of the missing roots.** Keep the same fit plane at
  the two distinct finite marked roots. Normalize \(Q\)
  projectively as above. Evaluation at the escaping missing
  root, after dividing by its fourth power, gives \(q_4=0\)
  on reduction: the other powers contribute positive valuation.
  The two distinct finite missing evaluations together with
  this leading-coefficient row have rank two in all 420 cases.
* **The earlier marked root \(b\).** The last root \(a\)
  and three missing roots have distinct finite \(B\)-residues.
  Divide the exact normalized \(U\)-row by \(b^3\); it
  reduces to \(q_4/7=0\). The remaining nonzero polynomial
  is a scalar multiple of the monic cubic on the three
  finite missing roots. The two genuinely paid unmasked
  primitive rows at \(a\) exclude that cubic in all
  \(7\binom63=140\) cases, checked independently of the
  earlier fit pivot.
* **The last marked root \(a\).** All three missing roots
  are finite. Scale the variable first, using
  \(\widehat Q(X)=Q(aX)\), and only then normalize its
  coefficients projectively. The three missing roots divided
  by \(a\) now reduce to zero. Monic division by their cubic
  is integral, so \(\overline{\widehat Q}\) is a nonzero
  polynomial in the span of \(X^3,X^4\). The two exact paid
  unmasked primitives at \(a\) give at \(X=1\) the moments
  against \(X,X^2\), and reduce there. Their determinant on
  that span is \(1/(5\cdot7)-1/6^2=1/1260\), a unit.
  This case does not use a finite earlier pivot.

The replay constructs \(\bar B\) in its degree-twelve splitting
field, and tests all geometric choices, not only prime-field
labels. Every nonintegral alternative and the integral
specialization are therefore impossible. Together with the
independently pinned direct finite proof, this is a
characteristic-zero transfer with all valuation boundaries
accounted for, not an inference from the finite answer alone.

Run the additional infinity checks with Python and python-flint:

    python3 replay.py
