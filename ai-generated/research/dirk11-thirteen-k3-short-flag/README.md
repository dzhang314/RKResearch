# Short padded-defect check and explicit ghost recovery for DIRK11

**Update: the [characteristic-zero order proof](REAL-ORDER11.md) now discharges the full flag and makes 13 stages optimal over the reals.** The tests below are the earlier finite-quotient development; the new proof also establishes exact order over the constructed degree-4320 number field.

This packet reduces the order verification for the 13-stage K3
candidate to **27 action memberships, seven product memberships
and 26 terminal reads**, plus the low primitives, silence and
scalar moments. It also gives direct formulas for the three ghost
clocks in the degree-360 base field. The exact reconstructed
tableau still has to pass the characteristic-zero order test.
The real interval remains 13–14 stages.

## Padded spans, with no division by stage clocks

All stage-vector multiplications and powers in this section are
coordinatewise. Write c=A·1 and define

    E_m = m A c^(m−1) − c^m
    H_m = A(c^(m−4) E_3).

Assign birth grade m to E_m (m=3,…,9) and H_m (m=6,7,8).
In grade d≤9 let U_d be the span of c^(d−m) g over the generators
g of birth grade m≤d. Multiplication by c pads each generator to the
next grade by definition. E₁ and E₂ are checked to vanish.

For a forest of d vertices, let u be the product of the stage
vectors for its branches, where one branch contributes A applied
to the Butcher weight vector of its child tree. Write λ for the
product of the inverse tree factorials of the child trees.
Its defect is u−λc^d. The empty forest has zero defect. Giving a
forest a root and then taking its branch sends its defect v to

    Av + λ E_(d+1)/(d+1).

Combining forests of grades d and e with defects v,w gives

    v·w + λ_w c^e v + λ_v c^d w.

These are identities in any commutative coefficient ring where
the indicated positive integers are units. For products, it is
enough to test a pair of generators **once**, in the sum of its birth
grades. Padding either factor by c just pads the product by the sum
of the two shifts. Together with the A actions on the padded generators,
induction proves every forest defect of grade at most nine belongs
to its designated span.

At grade ten it is unnecessary to build another span. The output
weight b is checked directly on the 26 possible generators:
E₁₀, the ten padded previous generators, their ten possible A-actions
from grade nine, and the five unordered pairs born at total grade
ten. Together with the 37 lower-grade silence tests, these checks show
that b kills every defect through grade ten. The eleven scalar order
conditions (m+1)bᵀc^m=1 then give all the rooted conditions through
order 11. The module verifier requires unit pivots for its membership
checks and fails if any remainder is nonzero. It does not assume any
stage clock is a unit. Order-12 failure and DIRK shape are checked
in the original literal/forest packets.

For an exact characteristic-zero replay the same memberships can be
checked without field inversions in elimination. Let G have the
padded generators as columns and P be its verified pivot-row block.
The good reduction ensures det(P) is nonzero. A candidate vector v
is in the span precisely when its coordinates satisfy

    det(P) v = G adj(P) v_piv,

where v_piv is the restriction to the pivot rows. The same adjugate
is reusable for every membership at a given grade. This option is
not needed for the finite receipts below.

## A linear formula for the first ghost

Use the [two-ghost projection](../dirk11-thirteen-weighted-first-two-ghost-degree360/)
and let F be the genuine first-ghost cubic and P=R₂ its contact
quadratic after substituting the exact [a,p₀](../dirk11-thirteen-k3-unramified-9049/TRACE-RECONSTRUCTION.md).
The projected cofactor root r is a common root. Form the polynomial

    L(X) = P₂² F(X) − [ F₃ P₂ X + F₂ P₂ − F₃ P₁ ] P(X).

The cubic and quadratic coefficients cancel. At a common root
L(r)=0, so a nonzero L₁ gives r=−L₀/L₁. If the genuine second
quadratic has coefficients ℓ_i(r), the sum of its two roots gives

    s = −ℓ₁(r)/ℓ₂(r) − r.

For the third ghost set τ=−Γ₂/Γ₃−r−s. The marked r and s are
roots of Γ by the existing two-root contact. The field has
characteristic zero. Their separation and all the required
denominators are certified nonzero by good reduction at 9049.
The residue norms of P₂, L₁, ℓ₂(r) and Γ₃ are 143, 970, 3508 and 3400.
The r, s and τ formulas agree coefficient by coefficient with the
Hensel roots; the supplied replay checks them at precision four.
This is an explicit rational description of the ghost scalars
in the base field, not a verification of the remaining order
identities.

For dense exact evaluation one can avoid inversions in constructing
P and the Γ trace. In the rank-four quotient by (X−1)S, let M
be multiplication by P_g. Write U′=adj(M)h_c and V′=adj(M)δ.
Then the wedge of U′ and V′ has a common factor det(M)² relative
to the inverse-based wedge. The induced common scaling of P
cancels in −L₀/L₁. And V′(X)U′(r)−U′(X)V′(r) is a nonzero multiple
of Γ, so its top coefficient ratio gives the same τ.
No split old-clock extension is required for these scalars.

## Exact arithmetic backend

The adapter implements the binary-form order multiplication table
in four integer polynomial convolutions. Write the leading-first
defining vector as (f₀,…,f_n), and use the integral basis 1 and
ζ_i=f₀z^i+⋯+f_(i−1)z for 1≤i<n. Put ζ_n=−f_n. For the positive-index
coordinate polynomials A(T),B(T), with F*(T)=Σ f_i T^(n−i), take

    R = A·high(BF*) − B·low(AF*),

where high selects degrees >n and low selects degrees ≤n.
The ζ_k coefficient is [T^(n+k)]R with the two scalar cross-terms;
fold the k=n term into the scalar using ζ_n=−f_n. In the multiplication
table the signed indicator for the contribution at k,
1_{i,j<k}−1_{i,j≥k}, equals 1_{i<k}+1_{j<k}−1, which gives the
two truncations above. This is division-free. The test compares
108 nonmonic signed cases with exact rational polynomial
division and four dense cases at 9049⁴ with a separate modular
quotient implementation. See [Wood, §2.1](https://www.math.toronto.edu/~ila/Wood1.pdf)
for the integral multiplication table.

## Replay

With Node.js and Python 3 with `python-flint==0.9.0`:

    node replay.mjs 331
    RK_EXPONENT=4 node replay.mjs 9049
    python3 -B audit_binary_order.py

These are exact arithmetic certificates and a mathematical span
argument, not a new end-to-end Lean theorem.

The [bounded trace reconstruction of r](TRACE-R.md) recovers its
exact integer numerator using 5,216 digits, independently of the
linear-remainder formula. It matches the 109, 131 and 331 reductions.
