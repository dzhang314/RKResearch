# Sharp upper bound: algebraic circuit core

**Current status:** the sharp real and algebraically closed characteristic-zero
upper and lower coefficient is Lean-certified. The initial milestone descriptions
below are historical; later sections record the full construction, domain
transfer, and the rational-clock improvement.

This formalizes the local square-circuit construction in
Marlon Moenius, *The stage threshold for real explicit Runge–Kutta methods of high order, with rates*,
[Zenodo 25683014](https://doi.org/10.5281/zenodo.25683014), Section 4.
The checked results below are **not yet a certified ordinary-order upper
bound**. The existing lower-bound certificate is independent of this work.

The circuit width in the paper is $w$. Write $n=w-1$, $W=n+2d$.
The state consists of $dW$ scalar coordinates. The terminal decoder is
linear and recovers every model word of length at most $n$ from inputs of
degree below $N$, provided the stated two spectral identities hold.
The theorem `exists_spectral_square_state_circuit` supplies the
pre-diagonalization construction over any characteristic-zero field.
The theorem `exists_square_circuit_complete` now supplies the **full physical
local circuit** over conditionally complete ordered fields (in particular
the reals, specialized explicitly in `SquareCircuitReal`), with the clock diagonal at distinct nonzero sites and the
primitive strictly lower triangular. The sharp local dimension condition can
be relaxed from $d^2\geq N+w+d$ to $d^2+2\geq N+w+d$.

The original algebraic core separates five logically distinct components:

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

The ordered-site construction adds six modules:

- `SquareCircuitChebyshev`: an algebraic proof of the Chebyshev trace
  cancellation, using the backward second-kind recurrence and polynomial
  interpolation instead of trigonometric sums. This discharges the
  differential annihilator for the selected roots.
- `SquareCircuitDiagonal`: general causal diagonalization via spectral
  polynomials; a lower triangular matrix with distinct diagonal entries
  has an invertible lower triangular eigenframe.
- `SquareCircuitPhysical`: evaluation-coordinate change within each
  companion block, then causal diagonalization of the full clock and
  primitive. The exact word realization is preserved by conjugation.
- `SquareCircuitLocal`: the full physical local circuit for globally
  distinct split roots of the companion pencils.
- `SquareCircuitRoots`: algebraic interlacing gives the Chebyshev sites,
  and finite sign inequalities give the separated split root pencils.
  The only additional hypothesis is polynomial intermediate value.
- `SquareCircuitCompleteIVT`: a polynomial intermediate-value theorem
  from order completeness, using a finite coefficient bound and a
  supremum argument, with no trigonometric or topological assumptions.

The entire local circuit is therefore verified under polynomial IVT,
and that hypothesis is also discharged under conditional order
completeness. For general real closed (not necessarily complete) fields,
polynomial IVT is a standard consequence of real closedness; that
implication is not separately formalized here. The nonlinear dense lifts,
adjoint endpoint, and asymptotic schedule still remain to be formalized.
No new unconditional ordinary-order stage-count bound is asserted here.

`ai-generated/lean/AuditSquareCircuitCore.lean` imports the actual
formal modules and checks 175 declarations.
The audit passed Lean 4.34.1, 4.36.0, and 4.37.1 with only standard Lean axioms.

### Dense-lift algebraic core

The next layer is now formalized in two small independent modules.

- `TreeCoordinate`: the universal polynomial vector field indexed by
  rooted-tree representatives, with each component the product of the
  coordinates of its root branches. The grade-bounded restriction has
  a finite index type; every component depends only on lower grades.
  Its exact solution at the origin is the tree-factorial monomial.
  Evaluation at the canonical stages gives the actual human-authored
  Butcher weight vector, and the exact endpoint equation is equivalent
  to the human-authored `HasOrder` predicate in characteristic zero.
  The directional derivative is linear, and the Taylor remainder is
  in the square of any ideal containing the perturbation. This avoids
  analytic Taylor theory in the dense-lift construction.
- `GradedPathWord`: each coefficient with positive grade m has clock
  exponent less than m. In chronological order, a nonempty coefficient
  path consumes strictly fewer scalar letters than its total grade.
  Its alternating clock/primitive expression is proved equal to its
  scalar word. Constant matrix actions commute with the scalar linear
  actions, and matrix products compose correctly. All finite sums of
  retained vector-valued coefficient paths are therefore reproduced by
  a local circuit, with no commutation assumption on the matrices.

- `GradedRecurrence`: the full coefficient-level linear solve.
  For each shifted coefficient index m it enumerates precisely the
  finite paths of positive grade whose grade plus input index is m.
  It proves the coefficient recurrence for the finite path sum and
  uniqueness through every finite cutoff. A concrete scalar circuit
  thus reproduces the actual vector-valued recurrence solutions,
  not merely a chosen family of path terms; the site matrix diagonal
  acts by the correct clock powers and the symbolic clock by time
  monomials. This is the finite graded linear solver lemma.

The nonlinear correction equation is now verified by three further
modules.

- `DenseGrade`: bivariate polynomial grading, step-order congruence,
  coefficientwise time operators, exact step/time tree trajectory,
  strict RHS and derivative grading, and the quadratic Taylor
  remainder in the step-variable ideal.
- `DenseJacobian`: the finite tree-coordinate derivative is an
  actual linear map represented by a Jacobian matrix; its entries
  have the required time-grade bounds, and its finite Taylor
  remainder obeys the same ideal bound.
- `DenseInterpolation`: Lagrange interpolation at fixed distinct
  clocks preserves all the required coefficients of the graded
  RHS. The integrated residual has valuation at least k+1.
  For any predictor of dense order k and zero initial value, the
  exact error through the target order n (n ≤ 2k+2) equals the
  integrated interpolated residual plus the integral of the
  linearized correction. This is proved from the universal tree
  trajectory, without smooth ODE or B-series hypotheses.

- `GradedBridge`: shifted polynomial convolution, strict-grade
  matrix coefficients, model and site coefficient recurrences,
  and the resulting coefficientwise circuit decoding theorem. The
  decoder transfers every coefficient through the cutoff, including
  all degrees below the common input valuation. The final two
  theorems identify the actual universal finite Jacobian action
  and derive its matrix recurrence from the dense correction
  equation directly.

- `DenseProbe`: the actual nonlinear physical probe array is defined
  by a well-founded recursion in site order. Strict causality proves
  its valuation; specialization of the exact algebraic Taylor
  remainder gives its linearized matrix recurrence through the
  target grade. The resulting dense predictor correction theorem
  proves equality with the universal tree trajectory through the
  target order at all retained tree coordinates. The step-polynomial
  agreement lemmas are generalized to arbitrary commutative rings,
  so model and physical proofs share their algebra.

- `DenseStageProgram`: a stage bank is uniquely identified with the
  human-authored Butcher weights; arbitrary block appends preserve
  its stage equations. The concrete two-block matrix and polynomial
  output weights implement the nonlinear correction with exactly
  m interpolation stages and q circuit sites. The deterministic
  time cutoff is a linear projection, and preserves the dense
  conditions. The complete dense-order lift theorem gives the
  new matrix and weights, with degree at most m and zero constant
  term in each weight. Evaluation at one implies ordinary order.

- `DenseCircuit`: reindexing transports the word and tree equations
  and the scalar circuit maps. The lexicographic local circuit is
  flattened in row-major order to Fin stages, and the two appended
  blocks are reindexed to one strictly lower-triangular Fin tableau.
  The concrete `validDense_square_lift` and `validDense_step` give
  exact certified stage counts for every admissible lift, while
  preserving the polynomial degree and zero-origin properties.

- `DenseSchedule`: a backward integer schedule with jumps on the
  scale n^(3/4), exact even circuit dimensions, and recursive
  stage budget `denseCost n`. The all-order theorem
  `exists_erk_denseCost` gives an actual strictly lower triangular
  real tableau satisfying the ordinary rooted-tree order
  conditions at every n. No asymptotic inequality is a dependency
  of that theorem.

The reflected construction is now verified as well:

- `DenseAdjoint`: polynomial integration by parts, reflection and
  the exact adjoint endpoint identity modulo the target step order.
- `DenseLinear`: the dense RK tableau itself gives the homogeneous
  linear program. Clock and integration words acting on one
  correspond to caterpillar trees; differentiating the dense output
  weights gives the word decoder. This avoids a duplicate dense
  linear construction.
- `DenseTranspose`: exact discrete transpose cancellation modulo
  the retained step order, over any commutative ring.
- `DenseEndpointWeights`: integrating reflected output weights
  against the forward residual supplies the scalar probe encoder;
  the discrete adjoint cancellation eliminates all auxiliary adjoint
  variables.
- `DenseReflectedAppend`: the reversed strictly causal tableau is
  executed via the existing nonlinear probe and stage-bank machinery,
  appending p interpolation stages and exactly the number of sites
  of the second dense tableau. The actual real tableau existence
  theorem `exists_erk_sharpCost` proves the full ordinary rooted-tree
  order conditions with the explicit budget
  `sharpCost p = denseCost (p/2) + p + denseCost (p-p/2-1)`
  for every natural p, including zero.
- `DenseAsymptotic`: a telescoping algebraic potential bounds the
  dense stage budget and gives a fully formal epsilon comparison for
  the reflected budget. The final theorem combines this upper bound
  with the universal sharp lower theorem.

The actual imported-declaration audit, `ai-generated/lean/AuditDenseLiftCore.lean`,
includes all the reflected endpoint dependencies and the matching bracket.
All 285 entries of the real proof passed on Lean 4.34.1, 4.36.0 and 4.37.1,
with only the standard axioms.


## Quantitative estimate for the certified dense schedule

This estimate is written mathematics, not yet a Lean theorem. The
underlying integer recurrence and its actual real-tableau existence
theorem are Lean-certified.

For a target degree n > 0 set
\[
r=\min(\lfloor n/2\rfloor+1,\max(1,\lfloor\sqrt{n\lfloor\sqrt n\rfloor}\rfloor)),
\qquad w=r-1,\qquad d=2\left\lfloor\frac{\lfloor\sqrt{n+w}\rfloor+3}{2}\right\rfloor .
\]
The recursion reduces n to n-r, charging n stages when r=1 and
otherwise n+(r-1+2d-1)d stages. The sharpened local input degree is
N=n+1, rather than the more generous original k+2R.

For n at least 16 the cap does not reduce the square-root jump,
and n^(3/4)/2 <= r <= n^(3/4): indeed
floor(sqrt(n)) >= (3/4)sqrt(n) and the remaining floor loses at
most one. Also d <= sqrt(n+r)+3 <= sqrt(n)+r/(2sqrt(n))+3
<= 2sqrt(n). Hence the cost of this lift is at most
r sqrt(n)+13n, using r^2/(2sqrt(n)) <= n/2 and r <= n.
Replacing the right rectangle r sqrt(n) by the integral of sqrt(t)
from n-r to n increases the upper estimate by at most
r^2/sqrt(n) <= n. Thus each lift costs at most its integral plus
14n.

For every dyadic range [2^e,2^(e+1)), e >= 4, there are at most
1+2*2^(e/4) <= 3*2^(e/4) starting degrees, since all but the last
jump in the range remain separated by at least 2^(3e/4)/2.
Summing these degrees over the ranges gives less than 12 n^(5/4)
(the geometric ratio for summing backwards is 2^(-5/4) < 1/2).
The remaining tail with degree less than 16 costs at most 249
by the finite recurrence. In particular for all n >= 16,
\[
\texttt{denseCost}(n)\le \frac23 n^{3/2}+176n^{5/4}.
\]
The leading term is the desired dense-predictor coefficient 2/3.
The constants here are deliberately elementary, not optimized;
this estimate alone does not prove the sharper ordinary endpoint
coefficient sqrt(2)/3. Numerical examples of the integer schedule
are 352 stages at n=20, 44,118 at n=1,000, and 22,813,923,448 at
n=10,000,000. These bounds are asymptotic constructions, not
competitive finite-order minima.

## Sharp ordinary endpoint estimate

For \(p\ge34\), both half-order arguments of `denseCost` are at
least 16 and at most \(p/2\). Applying the preceding written bound
to each of them yields
\[
\texttt{sharpCost}(p)
\le \frac{\sqrt2}{3}p^{3/2}
   +176\,2^{-1/4}p^{5/4}+p.
\]
Thus the explicit stage budget has the sharp leading coefficient
\(\sqrt2/3\). The displayed quantitative remainder remains written
mathematics, not a Lean theorem; the sharp coefficient is independently
certified by the following simpler argument. No assertion is made
that the large remainder or these finite-order widths are optimal.


## Fully formal sharp asymptotic coefficient

The arithmetic certificate uses the potential
\[
P(n)\coloneqq n\sqrt n.
\]
For an integer \(h\ge2\) and \(n\ge16h^4\), the integer jump \(r\)
satisfies \(h\sqrt n\le r\le n/h\), and the circuit dimension \(d\)
satisfies \(hd\le(h+2)\sqrt n\). Consequently the lift cost \(L\)
obeys \(hL\le(h+11)r\sqrt n\). The elementary inequality
\[
2(P(n)-P(n-r))\ge3r\sqrt{n-r}
\]
follows by writing \(S=\sqrt n\), \(T=\sqrt{n-r}\) and observing
that the difference between its two sides is
\((S-T)^2(2S+T)\). Also \(hT\ge(h-1)S\). Combining these and
telescoping the recurrence gives, for all \(n\),
\[
3(h-1)\,\texttt{denseCost}(n)
\le 2(h+11)P(n)+3(h-1)\sum_{i<16h^4}\texttt{denseCost}(i).
\]
The finite tail is paid once. The two half-order potentials
sum to at most \(\sqrt2\,P(p)/2\). Taking \(h\) large and then
\(p\) large proves the upper coefficient by an explicit epsilon
argument, with no integration or real-power asymptotic machinery.

The theorem `RKResearch.Certified.Graded.DenseLift.rk_sharp_bracket`
combines the upper and lower bounds in exactly the same squared
rational comparison: for every \(\varepsilon>0\) rational there is
a threshold \(N\) such that for every \(p\ge N\),

- every ordinary order-\(p\) lower triangular tableau over any
  nonzero commutative unital ring has
  \(9s^2\ge(2-\varepsilon)p^3\);
- there exists an ordinary order-\(p\) real explicit tableau with
  \(9s^2\le(2+\varepsilon)p^3\).

Thus both ERK and DIRK over the reals have minimum stage count
asymptotic to \((\sqrt2/3)p^{3/2}\). The lower bound is uniform in
the coefficient ring; the upper construction certified here is
over the reals. The proof of the coefficient does not depend on
the separate written \(176n^{5/4}\) remainder estimate.

## Extension of the coefficient domain

The same construction and exact stage budget are now proved over
any ordered field satisfying `SquareCircuit.PolynomialIVT`: a
polynomial with opposite signs at two points has a root strictly
between them. This property holds in every real closed ordered
field. In the formal statement it is the explicit hypothesis,
rather than a dependency on a separate characterization of real
closed fields. All stage-order and reflection arguments are
unchanged; only the local square-circuit root selection uses this
property.

The entry point is `rk_sharp_bracket_ivt`, and the real entry point
`rk_sharp_bracket` is its specialization. The original real
theorem names and types are retained. The dense schedule and
coefficient arithmetic are shared, not duplicated. All 293 audit
entries passed on Lean 4.34.1, 4.36.0 and 4.37.1. This does not
establish the sharp upper coefficient over all ordered fields
(such as the rationals), arbitrary fields, or arbitrary rings.

## Rational pencils and totally real coefficient fields (written)

The ordered-field intermediate value hypothesis is stronger than
necessary. Let \(\mathbb Q^{\mathrm{tr}}\) be the field of totally
real algebraic numbers in \(\mathbb R\), namely the union of all
finite totally real Galois extensions of the rationals. It does not
satisfy polynomial IVT, since \(X^3-2\) changes sign between 1 and 2
but has no totally real algebraic root.

For positive even \(d\), the monic Chebyshev site polynomial and the
principal factor are
\[
H=2^{1-d}T_d,\qquad F=(1-X^2)^{d/2}.
\]
For a batch of \(W\) pencils choose the rational parameters
\(\epsilon_j=2^{-d}j/(W+1)\), \(1\le j\le W\). At the \(d+1\)
Chebyshev extrema \(\cos(k\pi/d)\), \(H\) alternates between
\(\pm2^{1-d}\) and \(0\le F\le1\). Thus \(H+\epsilon_jF\)
has opposite signs at adjacent extrema. Its degree is \(d\),
since its leading coefficient \(1+(-1)^{d/2}\epsilon_j\) is
nonzero. It follows that it has exactly \(d\) simple real roots,
all strictly between \(-1\) and \(1\). Zero is not a root:
\(|H(0)|=2^{1-d}>\epsilon_j\). Two pencils with different
parameters cannot share a root, because a common root would
give \(H=F=0\), impossible at either root of \(F\).
The same argument separates the pencils from \(H\) itself.

Each of these polynomials has rational coefficients and all
its roots are real. Their finite splitting fields are therefore
totally real Galois extensions, and the compositum contains all
site and clock coefficients. Normalize each pencil to monic form
by dividing by its leading coefficient. The existing
order-independent physical circuit construction applies over this
compositum: its hypotheses are exactly the Chebyshev sites and
distinct nonzero split pencil roots. The subsequent dense-stage
and reflected-endpoint constructions use only field operations
and the selected circuit maps. For each finite order, only finitely
many splitting fields are required. Thus the same exact stage
budget, and hence the coefficient \(\sqrt2/3\), holds over
\(\mathbb Q^{\mathrm{tr}}\) and any field containing a copy of it,
including any algebraically closed field of characteristic zero.
This extension of the domain is written mathematics; the Lean
entry point still formally assumes polynomial IVT at this revision.

The [local replay](rational-pencil-check.py) checks rational
Chebyshev pencils by Sturm root counts and polynomial gcds;
it is not a verification of a full tableau.

### Fixed-order reduction to finite fields and rings

For any fixed maximum order \(P\), take a finite totally real
Galois extension \(L\) containing the coefficients of the
constructed tableaux for all orders up to \(P\). There is an
integer \(M\), divisible by \(P!\), such that all these coefficients
are in \(\mathcal O_L[1/M]\). For a rational prime \(\ell\nmid M\)
splitting completely in \(L\), reduction at a prime ideal
\(\mathfrak p\mid\ell\) preserves all cleared rooted-tree order
conditions and triangular zeros. In fact
\(\mathcal O_L/\mathfrak p^k\cong\mathbb Z/\ell^k\mathbb Z\)
for every \(k\ge1\), since the local extension has residue degree
and ramification index one. Chebotarev gives a set of such primes
of density \(1/[L:\mathbb Q]\). The same budgets therefore hold
simultaneously through order \(P\) over these prime fields and
prime-power rings. This is a fixed-\(P\) statement, not a
uniform bound over all large primes, and does not assert a
sharp upper coefficient over the rationals or any fixed number
field.

### Field-independent construction interface

The local chronological circuit is the only field-dependent part of the
dense/reflected construction. `FinCircuitProvider` packages its exact
word identities, with the same stage count as before. The dense induction,
reflected endpoint construction, and asymptotic inequality now take this
provider over any characteristic-zero field, without an order hypothesis
on the field. All previous IVT and real theorem names are retained as
wrappers of the shared proofs. The six added definitions/theorems and
all 293 previous entries passed the three pinned Lean versions
(4.34.1, 4.36.0, 4.37.1).

### Algebraically closed fields: a separate general transfer theorem

Every finite-stage RK tableau over a characteristic-zero field has a
specialization over any algebraically closed characteristic-zero field
preserving all order conditions, all zero/nonzero entries of the matrix
and weight vector, and equalities between matrix entries. This applies
to ERK, DIRK, and strict SDIRK with the same stage count. It does not
preserve positivity, real ordering, or arbitrary inequalities.

The argument is independent of the sharp construction. Regard the finite
list of entries as variables of a polynomial ring over the rationals.
The kernel of evaluation at the original entries is a proper ideal.
Extend it to a maximal ideal; the weak Nullstellensatz gives a point
over the target field. Every polynomial identity transfers. To preserve
a finite list of nonvanishing expressions, add one reciprocal variable
per expression and impose that their product is one.

Consequently the exact minima over all algebraically closed
characteristic-zero fields agree with one another, and any real upper
bound transfers. In particular the matching asymptotic coefficient
sqrt(2)/3 holds for ERK and DIRK over every algebraically closed
characteristic-zero field, with the same recursive stage budget.
This corollary makes no assertion that real and algebraically closed
minima always coincide.

Formal source: `RKCert/ReviewedNative/Chronological/AlgebraicTableauTransfer.lean`;
entry points `exists_tableau_over_algClosed`,
`exists_erk_sharpCost_algClosed`, and `rk_sharp_bracket_algClosed`.
All six entries pass `AuditAlgebraicTableauTransfer.lean` on Lean
4.34.1, 4.36.0, and 4.37.1 with ordinary axioms only. The official
mathlib cache supplies the Nullstellensatz dependency on each pin.

The transfer also extends to every characteristic-zero commutative ring.
Choose a prime ideal disjoint from the nonzero natural multiples of
the identity, then pass to the fraction field of the resulting domain.
Specialize that field tableau as above. This preserves order, zero
entries, equalities, and nonvanishing of unit entries; nonunit entries
may disappear. Thus the least stage count attained over any
characteristic-zero commutative ring for ERK, DIRK, or SDIRK with unit
common diagonal agrees with the minimum over an algebraically closed
characteristic-zero field. This does not assert that every individual
ring attains the minimum. Nor does it apply to a merely nonzero
nilpotent common diagonal.

The additional two entries `exists_charZero_prime` and
`exists_ring_tableau_over_algClosed` pass all three pins, bringing the
transfer audit to eight entries.

### Stabilization in sufficiently large characteristics (written argument)

Fix a finite menu of stage counts, orders, and algebraically specified
patterns, including any finite list of nonvanishing polynomial guards.
Use the cleared tree equations and add inverse variables for the guards.
Every case is a finite polynomial feasibility problem over the integers.
By the Lefschetz principle, both feasibility and infeasibility over an
algebraically closed characteristic-zero field persist over every
algebraically closed field of characteristic \(\ell\) outside a finite
set of primes. One union of exceptional sets suffices for the entire
menu. In particular, all complex ERK, DIRK, and strict SDIRK exact
stage minima through any fixed maximum order stabilize in this sense
(take the stage budget large enough to contain the characteristic-zero
minima).

In fact there is a single positive integer \(D\) such that the entire
menu agrees over \(\mathbb F_{\ell^D}\) for all sufficiently large primes
\(\ell\). For each feasible case, the characteristic-zero specialization
theorem gives a witness over \(\overline{\mathbb Q}\). Choose a finite
Galois number field \(L\) containing the entries of all witnesses,
including the reciprocal variables. Exclude primes dividing their
common integral denominator and the discriminant of \(L\). At a prime
above any remaining \(\ell\), reduction of all witnesses gives solutions
over the residue field \(\mathbb F_{\ell^f}\). The residue degree \(f\)
divides \(D=[L:\mathbb Q]\), so this finite field embeds into
\(\mathbb F_{\ell^D}\).

For each infeasible case the Nullstellensatz provides a finite
polynomial certificate that 1 belongs to the ideal generated by the
equations, including the guard inverses. This certificate over
\(\overline{\mathbb Q}\) descends to \(\mathbb Q\): fixing the finitely
many monomials occurring in the multipliers gives a finite rational
linear system with a solution over the extension, hence a rational
solution by row reduction. Clear denominators. The resulting nonzero
integer in the integral ideal excludes solutions in every extension
field of any prime characteristic not dividing that integer. Taking a
union of the finitely many exceptional prime sets proves the claim.
The extension degree need not be optimal.

The base-field restriction is real. For two-stage strict SDIRK of order
three, the stability denominator is \((1-\gamma z)^2\) and the
numerator has degree at most two. Matching the cubic coefficient of
the exponential after multiplication by this denominator forces
\(6\gamma^2-6\gamma+1=0\). Conversely, take both weights equal to
\(1/2\), both diagonal entries equal to \(\gamma\), and the only
subdiagonal entry equal to \(1-2\gamma\). Direct substitution verifies
all four order conditions when the quadratic holds; the constant
term excludes \(\gamma=0\). For \(\ell>3\) this quadratic has roots in
\(\mathbb F_\ell\) exactly when 3 is a square, equivalently
\(\ell\equiv\pm1\pmod{12}\). It always has roots in the quadratic
extension. The derivative does not vanish at either root, so the
prime-field condition also lifts uniquely to every prime power.
The independent checker `characteristic-control-check.py` replays
93 primes and 184 individual prime-power lifts with all four order
conditions checked.

This is a fixed-order result: no uniform threshold merely
\(\ell>p\), no uniform sharp coefficient over prime fields, and no
asymptotic for a fixed finite characteristic are asserted. The minima
being transferred are the algebraically closed characteristic-zero
minima, not necessarily the real minima.

The algebraically closed characteristic stabilization is now formal.
`CharacteristicStabilization.lean` reduces an arbitrary set of
integer-polynomial equations in finitely many variables to a finite set
using Noetherianity. It then uses the Mathlib Lefschetz principle and
completeness of algebraically closed fields. This avoids any separate
finite enumeration of rooted trees. The tableau bridge proves
`tableau_stabilization` for arbitrary polynomial parametrizations and
additional equations; `shape_stabilization` covers the three triangular
classes, including reciprocal enforcement of a nonzero common diagonal.
`finite_menu_stabilization` gives a single natural prime threshold for
an arbitrary finite menu. All twenty audit entries passed Lean 4.34.1,
4.36.0, and 4.37.1 with ordinary axioms only. The stronger uniform finite
extension degree argument above remains written, not Lean-certified.

The same character theory also establishes an exact reduction of
coefficient domains. Over any fixed characteristic (zero or prime),
all algebraically closed fields have the same triangular stage
feasibility, and a tableau over any field transfers to an algebraically
closed field of that characteristic. For a nonzero commutative ring,
pass to any maximal-ideal residue field; the order conditions force
every natural integer from 1 through the requested order to be a
unit, so that residue characteristic is zero or a prime greater than
the order. The triangular zeros and a unit common diagonal survive
this map. Consequently an arbitrary-ring lower bound is equivalent
to the family of lower bounds over algebraically closed fields of
characteristic zero and of prime characteristic greater than the
order, for ERK, DIRK, and SDIRK with a unit common diagonal. This
equivalence need not hold for a merely nonzero common diagonal.

The seven additional audited entries include
`polynomial_same_characteristic`, `shape_same_characteristic`,
`field_shape_transfer` and `ring_shape_transfer`. All 27 entries
passed the same three Lean pins.

### Rational-clock circuit: half-density spectral recovery

The sharp real construction uses a sparse trace in a Chebyshev basis
to obtain about d² input degrees from d sampling sites. For rational
coefficients there is a simpler alternative which obtains
\(L=d(d+1)/2\) input degrees and allows **every** monic split feedback
polynomial of degree d. Its resulting ordinary ERK and DIRK stage
budget has leading coefficient \(2/3\). This independently attains
[Ketcheson’s earlier written bound](../ketcheson-large-field-upper/README.md)
over rational coefficients, with a complete Lean certificate. The coefficient
\(4/3\) was the previous uniform factorial-admissible-ring upper, not
the best written rational upper. The sharp real lower coefficient
\(\sqrt{2}/3\) is unchanged. The proof below gives the mathematical construction; the final subsection
records its Lean certification.

Choose rational sites \(x_1<\cdots<x_d\) and nonzero rational weights
\(w_i\). For ordinary polynomials define
\[
  \varphi(P)\coloneqq\sum_{i=1}^d w_i P^{(d)}(x_i).
\]
Consider the square matrix with rows \(m=0,\ldots,L-1\) and columns
\((j,k)\) for \(0\le j<d\), \(0\le k\le j\),
\[
  M_{m,(j,k)}=\sum_{i=1}^d w_i x_i^k(m)_j x_i^{m-j}.
\]
Terms with \(m<j\) are zero. We will show that the determinant, as a
polynomial in the weights, is not identically zero. This is the
step which allows all of the feedback clocks to be rational.

The following triangular interpolation argument avoids a determinant
expansion. For each j, replace the monomial basis
\(1,X,\ldots,X^j\) in its column block by the Lagrange basis at the
first j+1 sites, denoted \(\lambda_{j,i}\) for \(1\le i\le j+1\).
Set \(w_i=\varepsilon^{i-1}\) and divide the new column (j,i) by
\(w_i\). For nonzero epsilon these are invertible column operations.
The resulting matrix is polynomial in epsilon, since that column
has the term \(G^{(j)}(x_i)\) with coefficient one and additional
terms only at sites \(x_l\) with \(l>j+1\ge i\), weighted by
\(\lambda_{j,i}(x_l)\varepsilon^{l-i}\). At epsilon zero it is
exactly the Birkhoff interpolation matrix for the constraints
\(G^{(j)}(x_i)=0\) whenever \(i\le j+1\).

This constant matrix is nonsingular. A null vector of its transpose
would give a polynomial G of degree below L with the stated vanishing
derivatives. At the first site G has at least d zeros counted with
multiplicity. At each successive differentiation, Rolle's theorem
retains all but at most one of the accumulated zeros in the previous
interval, and the next site contributes d-r new zeros counted with
multiplicity to \(G^{(r)}\), for r=1,…,d−1. The new site is strictly
outside that interval. Consequently \(G^{(d-1)}\) has at least
\(L-(d-1)\) zeros, but degree at most \(L-d\). If that derivative
vanishes identically, the original multiplicity d at the first site
already implies G=0.

The determinant of the transformed matrix is therefore a polynomial
in epsilon with a nonzero constant coefficient; choose any positive
rational epsilon outside its finite root set. This proves that det M
as a polynomial in its d weights is nonzero. Its degree in each weight
is at most d, as follows from factoring M through the d derivative
coordinates at that site and determinant multilinearity. By
interpolation it has a nonzero evaluation on the Cartesian grid
\(\{1,\ldots,d+1\}^d\). In particular the sites and weights may all be
chosen rational, with positive integer weights.

Now prescribe an arbitrary monic polynomial \(U_t\) of degree d
having d distinct nonzero rational roots for each batch t, with
the root sets pairwise disjoint. Solve with this same matrix M
for polynomials \(F_{t,0},\ldots,F_{t,d-1}\), of respective degrees
at most \(0,\ldots,d-1\), such that
\[
  \sum_{i=1}^d w_i\left[
     U_t(x_i)G^{(d)}(x_i)
       +\sum_{j=0}^{d-1}F_{t,j}(x_i)G^{(j)}(x_i)
   \right]=0
\]
for every G of degree below L. This is an ordinary nonsingular
rational linear system. Set \(F_{t,d}=U_t\).
The existing differential-table normal-order conversion works
termwise with weights: it gives a monic Recovery relation with
clock coefficients equal to the negatives of the lower coefficients
of \(U_t\). It does not require the differential operators for
different batches to lie in a common pencil.

The terminal readout also works with weights: the shifted-clock
moments separate the values \(w_i G^{(j)}(x_i)\), so nonzero weights
allow exactly the same interpolation and multiplicity argument.
The coefficientwise state circuit and its conversion to physical
scalar sites then proceed unchanged. Choose the roots of \(U_t\)
to be, for example, consecutive positive integers, disjoint across
the batches. All circuit coefficients are rational. The budget
condition is \(N+w+d\le d(d+1)/2+2\), and the circuit has
\((w+2d-1)d\) sites.

For a dense lift to order n with jump r, any positive
integer d with \(n+r-2\le d(d-1)/2\) is sufficient; the existing lift requires
\(N=n+1, w=r-1\). For r>1 its cost is
\(n+(r+2d-2)d\); for r=1 the direct lift costs n.
Use the existing backwards schedule \(r=\Theta(n^{3/4})\).
For the certified dimension choice below, \(d=\sqrt{2n}+O(n^{1/4})\) and the lift cost is
\(r\sqrt{2n}+O(rn^{1/4})\). Summing along the decreasing schedule,
comparison with the integral of \(\sqrt{2n}\) gives dense cost
at most \((2\sqrt{2}/3)n^{3/2}+O(n^{5/4})\).
The reflected endpoint construction uses two dense half-order
programs and p interpolation stages, so the ordinary order-p cost
over the rationals is at most
\[
  \frac{2}{3}p^{3/2}+O(p^{5/4}).
\]
This applies to every characteristic-zero field, by coefficient
mapping, and every rational algebra. It does not yet yield a
uniform upper over rings for which only p! is invertible.

The independent checker `rational-weighted-circuit-check.py`
replays the Birkhoff determinants for d=2,…,10 and solves and
checks eighteen full rational differential annihilator systems with
two different split feedback polynomials per d. It verifies
\(M N=\mathrm{den}\,R\) with integer arithmetic, not floating-point
residuals. The argument above is independent of these finite checks.

The weighted circuit core is now Lean-certified. The readout and
physical realization are shared with the earlier sharp real circuit via
`terminalRead_ker_of_separation`,
`exists_terminal_decoder_of_ker`,
`exists_square_state_circuit_of_ker`, and
`exists_physical_square_circuit_of_ker`. The new
`exists_weighted_physical_circuit` allows a different differential
annihilator for each batch. All 189 local circuit audit entries and
all 299 dense-lift entries pass the three Lean versions. At this stage of the development, the weighted annihilator rank and
arithmetic scheduling proof were still outstanding. The exact
checker additionally verifies nonsingularity for geometric weights
\(w_i=2^{i-1}\) in the tested nine dimensions; the general existence
proof uses an unspecified rational epsilon outside finitely many roots,
not a claim that this specific choice works at every dimension.


#### Full rational upper certification

The Birkhoff interpolation proof is now formalized in
`BirkhoffRolle.lean`, including the localized Rolle count with
multiplicities, and the specialization to rational integer sites.
`RationalWeightedRank.lean` proves the nonzero determinant of the
Birkhoff matrix, the polynomial perturbation, the rational
annihilator for arbitrary degree-d leading polynomial, and the
fully split rational local circuit. In particular the weights need
not be found by a search over approximate tableaux.

The exact integer budget in `RationalDenseSchedule.lean` uses
`rationalDimension n w = denseDimension (2*n) (2*w)` rather than
the least possible d. It uses the same backward jump schedule,
interpolation and reflected endpoint construction as the real proof.
The theorem `exists_erk_rationalSharpCost` establishes actual
ordinary-order tableaux with rational coefficients, not merely
linear word order. The theorem
`exists_erk_rationalSharpCost_charZero` transfers the same budget
to every characteristic-zero field.

The asymptotic arithmetic is shared with the real construction by
the refactored `liftCost_potential_scaled`; the real argument remains
its scale-one specialization. Applying the same potential to the
rational dimension with scale sqrt(2), and the same half-potential
reflection argument, gives `rationalSharpCost_asymptotic` and
`rational_upper_two_thirds`. The latter certifies for each positive
real epsilon a threshold above which an ordinary ERK tableau exists
over every characteristic-zero field with stage count s satisfying
\(3s\le(2+\varepsilon)p^{3/2}\). The universal lower coefficient
sqrt(2)/3 remains the lower bound over those fields. No claim is
made that the rational upper coefficient is sharp.

All 8 Birkhoff, 22 rational-rank, 17 rational-dense, and 300
existing dense-lift audit entries (347 total) pass Lean 4.34.1,
4.36.0, and 4.37.1, with ordinary axioms only.

### Calculus-free generic Birkhoff certificate (written)

When the sites can be chosen freely, even the Rolle argument can
be replaced by a polynomial determinant argument. Write d sites
as variables \(X_1,\ldots,X_d\). The Birkhoff matrix has rows
\(m=0,\ldots,L-1\), columns \((i,j)\) with \(i=1,\ldots,d\) and
\(i-1\le j<d\), and entries \((m)_j X_i^{m-j}\), zero for m<j.
Let \(r_i=d-i+1\). In a site-block expansion of the determinant,
the power of \(X_i\) equals the sum of degrees allocated to its
block minus the fixed sum of its derivative indices. Thus the
unique lexicographically leading allocation (ordering
\(X_d>\cdots>X_1\)) assigns the largest remaining r_i monomial
degrees to each successive block, starting with site d. In each
block factor \((m)_{i-1}\) from row m. The remaining columns are
monic polynomials in m of consecutive degrees 0 through r_i−1,
so their determinant is a Vandermonde. All factorial factors
and differences are nonzero when the characteristic is zero or
a prime at least L. The generic determinant is consequently
nonzero in those characteristics.

The maximal degree in variable \(X_i\) is at most
\(r_i(L-d)\): take its r_i largest possible monomial degrees and
subtract the sum of derivative indices. Multiplying the
determinant by the Vandermonde of the site variables and by their
product raises each individual degree by d, to at most
\(d(L-d+1)\). Cartesian-grid interpolation therefore supplies
distinct, nonzero sites over any field of size greater than
\(d(L-d+1)\) in the indicated characteristics. The weighted
determinant then has degree at most d in each weight (its
individual site's contribution has rank at most d), so
nonvanishing weights may be chosen from any d+1 nonzero field
elements. This is a local rank statement. Split feedback also
requires at least dW distinct nonzero elements for W batches.

For formalization, an equivalent one-parameter certificate avoids
multivariate leading monomials. In zero-based indices, divide
monomial degrees into consecutive blocks of lengths d,d−1,…,1,
with b(m) denoting the site block of m. Set slopes
\(a_i=2(d-1-i)\), offsets \(c_0=0\), and
\(c_{i+1}=c_i+2M_i-1\), where M_i is the total length of blocks
0 through i. The affine functions \(g_i(m)=a_i m+c_i\) have
their unique minimum at i=b(m). Substituting \(X_i=t^{a_i}\)
and scaling row m by \(t^{-g_{b(m)}(m)}\) and column (i,j) by
\(t^{a_i j+c_i}\) yields entries
\[
 (m)_j t^{g_i(m)-g_{b(m)}(m)}.
\]
Every exponent is nonnegative; the constant matrix is precisely
the nonsingular block allocation above. Hence the determinant
polynomial is nonzero. For nonzero t the scalings are invertible.
This supplies a simple univariate alternative over infinite
fields; the multivariate degree bound above is preferable for
a guaranteed finite field size. The checker
`generic-birkhoff-check.py` independently verifies 220 constant
block certificates, all with explicit nonsingular modular site
tuples found from the univariate scaling, in dimensions 2–12.

This algebraic step does **not** yet give a new positive-characteristic
ordinary-order upper theorem. The finite degree cutoffs of the
polynomial primitive, readout, and reflection stages must also
be checked. The existing characteristic-zero rational result
remains fully certified separately.
