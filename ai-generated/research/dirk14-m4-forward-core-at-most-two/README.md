# DIRK14, width 19, M₄ surplus: the forward invariant core has dimension at most two

Continue only the precise real terminal-one, C(2), width-nineteen,
full E₁₁ [M₄ chart](../dirk14-m4-cubic-hiding/README.md)
and its [f₄=2 restriction](../dirk14-m4-forces-quartic-rank-two/README.md).
Let U_f be the maximal forward C-invariant subspace of the genuine
F₆, where C is the original forward clock diagonal. This packet shows
dim U_f≠3, hence dim U_f=1 or 2. It does not eliminate either
remaining dimension or give a new general stage floor.

The proof includes a weighted, signed version of the grade-five
five-debut obstruction. The quotient is never asserted to be a
Runge–Kutta tableau, and there is no closure premise on the products
inside U_f.

## 1. Exact pure rooms when dim U_f=3

From the forward detector plus one-escape argument and backward
comparison already proved for the M₄ chart,

    F₆=U_f⊕w P₁(c),    F₇=U_f⊕w P₂(c),
    F₄⊂U_f,            F₅⊂U_f⊕span(w).

Thus dim F₅≤4. It is at least three: if F₄ were C-invariant,
the genuine two-detector outgoing inequality would force dim F₅≥4;
if not, F₄+C F₄ inside F₅ already has rank at least three.
If dim F₅=3 the same argument shows F₄ is not invariant and
F₅=F₄+C F₄=U_f. If dim F₅=4 then F₅=U_f⊕span(w).

Quotient by U_f using earliest chronological pivots within each
clock block, with original forward chronological order. Write π
for cancellation followed by deletion, E for insertion of zeros
at deleted pivots, Q=I−Eπ, N=π A E, β=π1, and use x for the
retained clock. The matrix remains lower triangular; π commutes with
clock evaluations. Since b annihilates U_f, the original output factors
through π; thus for all deg P≤13 the resulting linear functional is
exact on β P, even with zero β coordinates or signed output. No
division by β at such coordinates is used.

## 2. If F₅=U_f, the two exact primitive ranks already contradict

Here π A F₄=0 (original A raises grade by one). Therefore π A U_f
has rank at most dim(U_f/F₄)=1. For deg P≤4 the true original
polynomial primitive error is in F₅=U_f. Hence

    N(β P(x))−β (JP)(x) = −π A Q P(c) ∈ π A U_f.

There are at least two distinct nonzero clocks with some physical
nonzero β, else the square of a polynomial of degree≤2 vanishing
at zero and the only possible other label would have zero
quadrature and positive integral. Use the first two distinct
nonzero β-weighted chronological debuts, a and b. For
P=x(x−a)(x−b)T with deg T≤1, β P is literally zero through the
second debut on all physical rows, including zero-base ones;
hence so is N(β P). The two values of β JP there must come
from the fixed rank-at-most-one space on the right. They
actually have rank two: β is individually nonzero at both
selected rows, and if JP vanishes at a,b it has three double
roots 0,a,b but degree at most five. This is impossible.
This argument did not use F₅ as a coordinatewise mask algebra.

## 3. If F₅=U_f+w, the projected grade-five bank

Write W=πw, X=diag(x). For m=5,6, deg P≤m and deg R≤m−5,
use the true numerical inputs βP−W R. Their primitive rules are

    N(βP−W R)−β JP ∈ W P_(m−4)(x).

For m=5, K_N(βP)∈W P₂, where K_N=XN−NX−N².
Indeed before projecting these are ordinary primitive discrepancies
from P(c)−w R(c) through F₆,F₇ and commutators of P(c)
through F₇. Compensation produces a primitive correction in
π A U_f⊂π F₆ (affine head), and commutator corrections in
π(A U_f+C A U_f+A² U_f)⊂π F₇ (quadratic head), by the
same exact two-advance expansion as in the cubic hiding packet.
Bona fide forward U_f is grade five here, so all these
payments are valid. The same primitive result applies
with R=0 to all degrees below five.

These identities alone imply there are at most four distinct
nonzero labels with nonzero β. Here is the signed physical proof
so that zero-base head rows are not silently deleted.

Let x₁,…,x₅ be the first five such debuts. They exist in this
application: with at most four such labels, the square of x
times their nodal product costs≤10 and annihilates the true
scalar quadrature, a contradiction. In the following W_i means
W/β only on the actual selected weighted rows.

At t=1,2,3, if W_t=0, the anchored nodal input
β x∏_(j<t)(x−x_j) has nonzero pivot, and its zero head commutator
at that pivot forces a zero diagonal. Primitive tests of that
same input times every polynomial of degree≤t−1 then give a
nonsingular x dx Gram contradiction after rescaling to its
nonzero clock. Thus W₁,W₂,W₃ are all nonzero. At the fifth debut
even if W₅=0 its diagonal is zero: use β x∏_(j≤4)(x−x_j);
its commutator is in W P₂ and vanishes at the first three
actual W-nonzero weighted rows, hence vanishes everywhere.

At the **inclusive** cut t=3,4, impose the prefix conditions
on βP−W R up through that debut; m=t+2 and deg R≤t−3.
Let D list the numerical labels of each earlier or current
repeated nonzero-base ratio disagreement, each head-active
zero label, and **every** seen zero-base but W-nonzero row,
including head-only labels. For each of these require R=0.
At each of the t weighted representatives require
P(x_i)=W_i R(x_i); P is anchored at zero. These conditions
are sufficient on the whole physical prefix. For any fixed
D their solution space has dimension at least
2+dim{R∈P_(t−3):R|D=0}; projection to P is injective provided
the first t representatives have W_i≠0 (and already the
first three guarantee injectivity when t=4). N of the
input is zero through the prefix. The genuine primitive
error is in W times degree t−2 with the same D zeros,
since the equation β JP=W R_out is true at all these
physical rows, with JP anchored at zero. Its possible
values on the t representatives thus have rank at most
1+dim{R∈P_(t−3):R|D=0}. A nonzero P can be chosen with
JP zero at all t representatives. Then
JP=x² V_t g, V_t=∏_(j≤t)(x−x_j), deg g≤1.
At every nonzero W representative differentiating and
taking the first two barycentric moments of R yields
singularity of the real symmetric matrix

    H_t=Σ_(i≤t) (x_i²/W_i) (1,x_i)ᵗ (1,x_i),

with the coefficients of the nonzero g in its kernel.

We need W₄≠0 to use the inclusive t=4 matrix; it comes
from the **strict-before-fifth** cut. Use m=6, deg R≤1
and the four previous labels, with D including only
the earlier physical rows as above. The input vanishes
strictly before the fifth, so its primitive is zero
through the fifth by the already paid zero diagonal.
The same dimension count forces a nonzero P with
JP=λ x² V₅ and λ≠0 by its degree. At the four earlier
selected rows P(x_i)=W_i R(x_i)=λ x_i²(x_i−x₅)V₄'(x_i),
nonzero. In particular W₄≠0. Its two divided differences
now give H₄(−x₅,1)ᵗ=0.

H₃ is rank one: it is singular but its three entries
cannot all be zero because Vandermonde separates the
three nonzero x_i²/W_i. The rank-one update H₄−H₃ is
nonzero with direction (1,x₄), and H₄ is singular.
Thus H₃ has the same direction, since the determinant
of two real rank-one symmetric forms along independent
directions is their nonzero scalar product times a
squared exterior determinant. The kernel at
(−x₅,1), not orthogonal to (1,x₄), forces H₄=0.
Vandermonde then yields, up to one common nonzero scale,

    W_i=x_i² V₄'(x_i)  (i=1,…,4).

The remainder is exactly the scalar four-knot skeleton
in section "For clarity recall the algebraic four-knot skeleton"
of the existing [refunded five-knot theorem](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md).
Its hypotheses are genuinely paid here: the two anchored
inputs xV₃ and xV₄ vanish on their inclusive physical prefixes,
are both degree≤5, and their true advances give the specified
affine primitive multipliers on the first three and the first
four nonzero W representatives. No ratio or value is required
at other physical rows in that scalar proof. It yields, normalizing
u=x₄=1 and the common W scale accordingly, the identities for
B₁=J[xV₄], B₂=J[x²V₄],

    B_j = x²(P_j V₄' + R_(j−1) V₄),
    P₁=(x−1)/18, R₀=−1/18,
    P₂=(18x−2)P₁/14, R₁=[(18x−2)R₀−(x−1)]/14.

Now β xV₄ and β x²V₄ are zero strictly before fifth; since its
diagonal is zero, the same two actual primitive rules fit these
B_j by W times an affine and a quadratic, respectively, through
that debut. The first four readings determine both polynomials
as P₁,P₂. At the fifth z=x₅ the two relations eliminate its
unknown W₅ and require (R₀P₂−R₁P₁)(z)=0, after canceling only
the nonzero z² V₄(z). But this polynomial is (z−1)²/252.
Contradiction. The replay and Lean check independently validate
the last integer-cleared nonzero coefficient and the rank-one
determinant. This finishes the weighted extension and rules
out dim U_f=3.

## Reproduce

    python3 -B replay.py
    lean -j1 FiveDebutScalar.lean
    sha256sum -c SHA256SUMS

The final scalar identities are stock Lean checked; the signed
prefix dimension and RK application are mathematical.
