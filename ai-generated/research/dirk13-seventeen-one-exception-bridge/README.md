# A 17-stage real-algebraic DIRK realizing a nonzero two-exception grade-six bridge

**What is achieved.** There is an ordinary 17-stage real-algebraic
tableau of **exact order eleven** in which the scalar quadrature is
already exact through degree twelve; a true nonzero grade-six defect
pays all seven scalar tests and its self-product at order thirteen.
The grade-eleven repair is an exact full-rank linear construction, not
an inference of zero from a finite field. At original scale 1 every
such repaired tableau fails a true order-twelve condition by the same
displayed rational number. Seven different positive scalings eliminate
that specific contraction, but no scaling eliminates it and a second
one together. These are incomplete order-13 constructions. The real
ordinary order-13 interval is unchanged at **17–18**.

## Signed scalar quadrature and bridge

Let K(x,z)=sum_(j=0)^6 (2j+1)L_j(x)L_j(z), with shifted Legendre L.
It reproduces scalar degree ≤6 for integration I on [0,1].
Set e=1/2 and k=K(0,e)/K(0,1)=−5/16. The ordinary live profile is

    P(x) = k K(x,1) − K(x,e)
         = −105 x(66x^4−132x^3+84x²−18x+1)/8.

Give the terminal b_t=−1 and e the weight b_e=256/2125. Put
v=P except at v(1)=−215/16, v(e)=1075/256. These equal P(1)−k/b_t
and P(e)+1/b_e. Reproduction yields ⟨v,x^j⟩=0 (0≤j≤6);
the choice `k²/b_t+1/b_e=I(P²)` gives ⟨v,v⟩=0, using actual
signed weights. The origin has v(0)=0.

Remove the two fixed masses from Lebesgue integration to define
L(f)=I(f)−b_t f(1)−b_e f(e). The seven-atom Radau rule of L
has node 0 and the six roots of

    H=73788 X^6−241164 X^5+303534 X^4−184128 X^3+54936 X²−7266 X+301.

It is obtained by L(X H X^j)=0, j=0,...,5. The roots are distinct,
strictly interior, and avoid e, by exact Sturm counts; H(0)=301,
H(e)=−425/16, H(1)=1. Cardinal weights give exact degree 12 by nodal
division. They are positive since the Hankel matrix of L on degree ≤6
is positive definite (all seven positive minors are tested), and
each weight equals L(cardinal²). The origin weight is 1/49.
Thus the full scalar rule has exactly nine distinct nonzero-weight
labels, with eight positive weights and one negative weight.

## Actual rows, not abstract port assignments

Use the nine-row old Boole bank A₀ and its true degree-five decoder
D from `boole-old.json`; the only live old row is its explicit origin.
Its six decoded scalar monomials are exact, all actual old stage
elementary vectors through size six decode to their exact scalar
monomial, and the three old port evaluations at 1,3/2,2 are physical
row evaluations and actual rows integrate D there. These facts and
the actual rank-three size-seven band are checked by the
[existing Boole literal](../dirk12-eighteen-factorial-boole/splice18.py).
Optionally scale A₀ by s≠0 and its decoder's degree-k row by s^−k.

The eight new rows in forward chronology are the six roots of H in any
chosen order, followed by e, then 1. Let q=(D z_old), let E q denote
its evaluation at these eight clocks, and N any causal 8x8 new-to-new
matrix. The complete new linear map in arbitrary physical coordinates is

    (A z)_new = (Jq)(x) + v(x) [X^5]q + N (z_new−E q),   Jq(x)=I_0^x q.

Thus the first genuine high bridge is **A c^5−c^6/6 = v on live rows**.
The matrix is ordinary lower triangular with first diagonal zero and
second diagonal s/8 ≠0. It has 9+8=17 stages. All formulas below apply
to physical rows, not a system of uncoupled moment flags.

For the baseline `physical10.py`, let y=1−x and W_j=w y^j on the
eight new rows. Its transpose satisfies NᵀW₀=W₁, NᵀW₁=W₂/2 and
NᵀW₂=W₃/3+G. At the terminal G=0; at the first proper reverse row,
e, G_e=w_e(1−e)^3/6. At the six roots take G=w g(x), where g of
degree ≤5 is obtained from six exact linear moments
[
 G\perp (B,xB,x^2B,x^3B,v,xv),\qquad B=x(x-s)(x-3s/2)(x-2s).
]
The file implements the triangular system with only self, e and
terminal couplings. Its quotient arithmetic checks all 20,299 rooted
conditions through size thirteen: exact order ten before the following
repair. The simpler `physical.py` is the order-nine control.

## Exact real repair to order eleven

Set Z(z)=z_new−E(Dz_old), F=span{B,xB,x²B,v}. Impose the following
eight more linear conditions on N, preserving its three existing
transpose reads:

    NᵀW₃−W₄/4 annihilates F;    NᵀG annihilates F.

Each of the eight equations is genuine and linear with fixed G.
For a physical new-column index j a correction is specified by
z_i=w_i ΔN_ij, i≥j. To preserve three reads choose z on any four
indices `j,j+1,j+2,l` with l≥j+3 equal to the reciprocal derivative of
their nodal hull in the reflected ordinate; all other entries zero.
This kills degree 0,1,2 and its degree-3 read is 1. There are 15 such
triangular directions. Each of the eight equations reads the four F
evaluations at x_j and the same four times the order-three divided
difference of G_i/w_i on those four ordinates. `rank-eight.py` checks
that the 8x15 matrix has rank eight in **all 720 orders** of the six
distinct roots at the good split prime 9371; all denominators used
in these evaluations are units there. Any real root ordering can be
reduced by a prime above 9371 in the splitting field (the monic
polynomial has integral coefficients there; discriminant and weight
guards are units). The ordering may permute, which is why all 720 are
checked. Rank over the reals is at least eight, hence exactly eight.
Thus for the actual algebraic RHS the corrected N exists over the
real splitting field. For a deterministic representative, choose the
first nonsingular eight-column subset, set the remaining coefficients
zero and solve by Cramer's rule. This argument uses no lifting or
modular inference of equality. `replay-split.py` is a separate physical
all-tree check on the indicated finite fiber, not the real proof.

**Why these checks pay every tree through eleven.** For arbitrary
physical z and 0≤j≤3, the true order-(j+1) primitive error obtained
by pairing b y^j with A z, minus the primitive scalar test against z,
is exactly (NᵀW_j−W_(j+1)/(j+1))·Z(z). Substitute the displayed
physical row map: the v term vanishes by its scalar moments; the two
terms in Dz_old agree by scalar integration by parts. The only live
old row is the origin, where D really evaluates z_old.

For size ≤6 every ordinary stage elementary vector is its exact scalar
monomial on the live rows and the old part decodes to that monomial.
For size seven its nonterminal new part is α x⁶+βv. The discrepancy
(Dz_old−αx⁶) vanishes at 0 and the three copy clocks, hence it is in
B times the quadratics. Thus Z is in F. For a non-unary-root size-eight
vector the corresponding live form is αx⁷+βxv: the only possible
perturbed six-child has a single leaf companion, and all other children
integrate purely on the old copy rows. Consequently Z is in
B times the cubics plus span{xv}, killed by G. For a unary size-eight
vector A z₇, the polynomial J(Dz₇_old)−D(A₀ z₇_old) has degree
≤6 and still vanishes at 0 and the three old ports because the old rows
really are J(D) there. Its evaluation is killed by G, as is the v term.
The remaining read is (NᵀG)·Z(z₇)=0. This proves the required cubic
error is silent on all size-seven and size-eight inputs.

Now induct on root size n with an extra weight y^l, n+l≤11. If all
children have size ≤6, the root on live rows is its scalar monomial
plus at most one v times a scalar polynomial of degree ≤4; two
six-children cannot fit. The resulting discrepancy vanishes by the
seven v tests. Otherwise there is exactly one child of size m≥7;
the other integrated children are pure scalars on live rows and yield
a scalar times x^(n−1−m). Expand x^(n−1−m)y^l in powers y^j,
j≤10−m. Transfer each primitive by its true adjoint as above. Only
G on inputs size 7 or 8 and the quartic error on inputs size 7 can
occur; all vanish by the established tests. The remaining weighted
child is handled by induction (m+j+1≤11), and scalar integration by
parts is exact. This proves every grade through eleven.

## Exact boundary and the one-scale release

At s=1 the true cubic pairing against c⁸ is
[
  (A^T(b y^2)-b y^3/3)\cdot c^8=-655142473/23627337453720.
]
It uses order-12 rooted data only. The value is fixed by G: since
D(c_old^8) evaluates correctly on 0 and the old copies,
`x⁸−D(c_old⁸)=x⁴B+B P_3`, and the four lower terms are already
annihilated. Thus the real order-eleven construction is **exact**,
including every solution of the eight linear conditions.

Changing only s preserves the scalar rule and both bridge exceptions.
In Q[X]/((X−e)H), take the seven columns B,xB,...,x⁴B,v,xv;
the polynomial representing v includes the correction at e.
Their determinant is degree 15 in s. It is irreducible over Q and
has seven positive real roots; one is isolated in (9/95,11/116).
The six-root minor for the first six tests is coprime to this polynomial,
hence regular there, so the true c⁸ test vanishes. The second necessary
test `(Aᵀ(by²)−by³/3)·(c² A c⁵)` reduces there to G·(x²v): the
rest is in B times P₄. Its degree-12 determinant is coprime to the
degree-15 polynomial. At the simple root 9226 modulo 9371 the eight
order-eleven corrections have full rank in all 720 clock orders;
irreducibility and the same prime-place argument verify this over each
named real root. These are genuine order-eleven real repairs paying
the first new order-twelve contraction, not width-17 order-13 methods.

## Replay

Run `python3 -B derive.py` (SymPy); `physical.py`, `physical10.py`
and `rank-eight.py` require python-flint. `release-scale.py` uses
SymPy; `released-rank.py` checks both the exact univariate equations
and the degree-15 field's good-prime minor. `replay-split.py` also
uses NumPy. The six real roots enter `physical10.py` symmetrically,
so all pre-repair tree calculations take place in Q[X]/H, not floating
point. The repaired order-eleven statement is the separate exact
linear construction and rooted induction above. No new end-to-end
Lean order theorem is claimed.
