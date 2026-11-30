# Two primitive zeros are impossible on a moving anchored Jacobi mesh

**Exact standalone real gate.** Let \(J_j\) be the monic degree
\(j\) orthogonal polynomial for \((1-y)\,dy\) on \([0,1]\),
and let
\[
               S(y)=(y-1)(J_7(y)+\lambda J_6(y)),\qquad
               \lambda\in\mathbb R .
\]
Let \(u\notin\{0,1\}\) be an actual root of \(S\), and let
\(P(y)\) be any monic quartic divisor of \(S(y)/(y-u)\).
Then
\[
                J[P](u)=\int_0^uP\ne0
                   \quad\hbox{or}\quad
                J[yP](u)=\int_0^u yP\ne0 .
\]
The symbol \(J[P]\) here denotes the primitive from zero,
not the indexed orthogonal polynomials \(J_j\). There is no
assumption about signs or ordering of all other roots, or
simple roots of \(S\) at its forced endpoint. The exclusions
of \(u=0\) and \(u=1\) are essential guards for the usage,
not covered by this parameter reduction.

## 1. Eliminate the moving parameter, and normalize the two exact norms

Consecutive monic orthogonal polynomials have no common root:
their three-term recurrence has nonzero subdiagonal coefficients
(the positive squared-norm ratios), so a common root would
propagate to \(J_0=1\). The roots of \(J_6\) are real and
simple by the standard sign-change argument for a positive
interior weight. Since \(u\ne1\), it follows \(J_6(u)\ne0\)
and \(\lambda=-J_7(u)/J_6(u)\).
The monic polynomial of the other seven roots is
\[
  T_u(y)=\frac{(y-1)(J_7(y)-J_7(u)J_6(y)/J_6(u))}{y-u}.
\]
Polynomial division has exact zero remainder. Define its
seven roots over an algebraic closure with multiplicity.
For each of the \(\binom74=35\) four-element *index* subsets,
let \(P_I(y)=\prod_{i\in I}(y-\rho_i)=\sum_{k=0}^4 p_{I,k}y^k\).
For \(e=0,1\) define the exact rational function
\[
  \Phi_e(u)=J_6(u)^{20}
          \prod_{|I|=4}\left(
                  \sum_{k=0}^4
                \frac{420\,p_{I,k}}{k+e+1}u^k\right).
\]
The term in parentheses is the polynomially cleared
\(420J[y^e P_I](u)/u^{e+1}\), with no residual
\(u\)-denominator. Thus the two alleged primitive zeros
make both \(\Phi_0,\Phi_1\) zero.

Here it is crucial that \(\Phi_e\) are true degree-260
polynomials of known leading coefficient, not just
evaluate-and-fit guesses modulo a prime. To see this,
their products are symmetric in the seven roots, so
before multiplication by \(J_6^{20}\) the only possible
rational poles are at roots of \(J_6\).
At such a root \(u_0\), the polynomial numerator
\(J_6(u)T_u(y)\) specializes exactly to
\[
             -J_7(u_0)(y-1)\frac{J_6(y)}{y-u_0},
\]
degree six with nonzero leading coefficient, whereas
its leading degree-seven coefficient has a simple
zero as a function of \(u\). Exactly one root of \(T_u\)
can have a pole there, and it is simple: in the
reciprocal polynomial, the root at zero is simple,
so this root lifts as a single simple zero at \(u_0\)
(the elementary implicit-function, or formal
simple-root lifting, argument). The other roots stay
bounded: before reversing they are roots of a monic
degree-six factor with bounded coefficients obtained
by factoring off this escaping root, or equivalently
there is no other root near zero in the reciprocal
coordinates. Each subset term is linear in any one
of its selected roots; the escaping root appears in
\(\binom63=20\) factors. Thus the unnormalized product
has at most a twentieth-order pole, canceled by the
displayed normalization. No finite rational pole
remains.

At infinity all the other seven roots stay bounded:
the monic degree-six quotient
\((J_7(y)-J_7(u)J_6(y)/J_6(u))/(y-u)\)
tends coefficientwise to \(J_6(y)\); this follows
by its pointwise limit at seven fixed \(y\) values,
since \(J_7(u)/J_6(u)\sim u\).
Multiplication by \(y-1\) adds just the fixed root.
Each monic quartic factor in the product thus has
bounded lower coefficients, and the normalized
primitive has leading asymptotic \(420u^4/(5+e)\).
The leading coefficient and degree are consequently
\[
      \deg\Phi_e = 6\cdot20 + 35\cdot4 = 260,\qquad
      [u^{260}]\Phi_e=(420/(5+e))^{35}.
\]

At each used prime \(p=1009,1013,1019\), the monic
\(J_6,J_7\) coefficients are \(p\)-integral by the
Rodrigues formula (all denominator factors are at
most 15). The symmetric formula for \(\Phi_e\) is
therefore in \(\mathbb Z_{(p)}[u,J_6(u)^{-1}]\).
Since the characteristic-zero pole analysis proved
it is a polynomial and \(J_6\) is monic, Euclidean
division by the relevant power of \(J_6\) shows
\(\Phi_e\in\mathbb Z_{(p)}[u]\).
The displayed leading coefficients are units.
Thus a coprime reduction of these **full-degree**
polynomials certifies characteristic-zero coprimality:
the full-degree Sylvester resultant reduces to the
nonzero modular resultant. An arbitrary candidate
real clock is never directly specialized modulo
a prime. No denominator or infinity alternative is
discarded by the modular computation.

## 2. Exact product computation without finding or ordering roots

Let \(C\) be the \(7\times 7\) companion matrix of the
monic \(T_u\). The fourth multiplicative compound
\(\bigwedge^4(yI-C)\) is a degree-four polynomial
matrix on the \(35\) ordered 4-subsets. If \(C\) has
distinct roots, conjugation to its eigenbasis shows
the compound eigenvalue polynomials are exactly
the \(P_I(y)\) above. Hence applying the linear
functional \(y^k\mapsto420u^k/(k+e+1)\) entrywise
and taking the determinant gives the unnormalized
product. The determinant identity continues when
roots repeat because it is a polynomial identity
in the companion coefficients; alternatively a
triangular form already gives the same diagonals.
Thus it applies also at modular values where roots
do not split or a repeat occurs.

* **build_norms.py** constructs the exact compound from
  the sparse columns of \(yI-C\), uses FLINT modular
  determinants and Newton interpolation at 261 safe
  parameter values, and checks at six extra values.
  It produces dense coefficient lists and a modular
  Bezout identity for both degree-260 polynomials at
  each prime. The factor \(J_6(u)^{20}\) is applied
  at every evaluated value. The nonzero leading
  coefficients of the two polynomials are
  \((251,506),(52,215),(242,991)\), respectively.
* **replay.py** independently re-derives the right
  Jacobi polynomial coefficients by exact rational
  Rodrigues reflection, divides out each given root
  by an independent synthetic procedure, builds the
  compound by successive exterior multiplication
  (using row masks), and computes determinants by
  its own modular Gaussian elimination. It verifies
  both supplied polynomials at 267 safe values
  at each prime; by the proved degree bound, already
  261 evaluations uniquely identify the reductions.
  It independently checks the dense Bezout identity
  \(U\Phi_0+V\Phi_1=1\) at all three places, with
  no third-party packages. One place is sufficient.

The exact companion evaluation is always made only at
values with \(J_6(u)\ne0\); the remembered full-degree
polynomial, rather than a rational function with
singular substitutions, is the object certified by
the resultant. The two primitive zeros from §1 would
be a true common algebraic zero in characteristic
zero. The exact modular Bezout excludes them, and
in particular excludes all real candidates.

## Replay and native checks

~~~sh
python3 -B replay.py
lean -j1 MovingMeshNorm.lean
sha256sum -c SHA256SUMS
~~~

Optionally regenerate moving_norm_receipt.json using
build_norms.py with Python FLINT. The module consumes
the dense coefficient lists at 1009 and verifies the
Bezout identity by an integer packing check with a
certified no-carry bound. More explicitly, each
coefficient of the sum of the two integer polynomial
products has size at most \(2\cdot261\cdot1008^2<2^{30}\).
The kernel checks all base-\(2^{30}\) digits against their
required residue modulo 1009, the coefficient range,
lengths, and the two leading residues. The prime's
identity is therefore a formally checked scalar leaf.
The mathematical normalization and compound identity,
and the independent finite evaluation replay linking
these polynomials to the mesh, are not a single native
Lean theorem.
