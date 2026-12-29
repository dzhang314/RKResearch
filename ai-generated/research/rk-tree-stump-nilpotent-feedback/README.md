# Multiproduct sampling and linear-width nilpotent feedback

The preceding height theorem removes the logarithmic factor for
bounded-height outputs and split persistent factors. This packet
extends that result to some reachable nonsplit algebras whose
persistent height ideal is the entire algebra.

## 1. Multiproduct sampling

**Theorem.** Let S be a nonzero finite-dimensional commutative
algebra over an infinite perfect field K. There is a constant c
depending only on S such that, for each m, linear maps X and R
can be chosen between S and K^(c(m+1)), with

    R(X(v_1) .* ... .* X(v_r)) = v_1 ... v_r

for every r <= m and arbitrary elements v_i of S. The empty
product is included. The same maps work simultaneously for
all such products.

This is the underlying sampling property in the earlier
finite-algebra construction, isolated from the particular
extension operator. Use the finite polynomial-curve cover of S.
Choose a linear section into its covering subalgebra, lift
the images linearly to bounded-degree polynomial tuples, and
evaluate these tuples at nested interpolation nodes. Products
of at most m lifts have degree at most c_0 m in each component.
Reconstruct by ordinary interpolation, evaluate in the covering
algebra, and apply the quotient map. A linear retraction onto
the covering subalgebra permits the reconstruction to be defined
on all sampled vectors. Choosing the same lift for all factors
gives the asserted identity. The proof also holds over any
infinite field if all residue fields of S are simple.

## 2. Driven downstream algebra

Let B be any upstream commutative algebra, with extension D.
Let S be as above, and extend to the algebra B times S via

    F(u,v) = (D u, G u + T v),

with linear maps G:B -> S and T:S -> S. Suppose there is a fixed
finite ideal filtration

    J_0 = S,  T(J_i) contained in J_(i+1),  J_H = 0.

For example, T=0 has H=1, and multiplication by a nilpotent
element has such a filtration by powers of its principal ideal.
Neither the input G nor the complete extension F needs to have
bounded tree height. A filtration of the self-feedback T alone
is sufficient.

**Theorem.** If an explicit upstream matrix of width s realizes
all linear outputs of B through order p, the product algebra
has an explicit prefix realization of width at most

    s + (H+1)c p.

The cost is additive in the upstream width, rather than
multiplicative. In particular an O(p) upstream construction
extends to an O(p) construction for the entire product.

Choose a multiproduct sampler with m=p-1 and width cp. Append
H+1 blocks of cp stages. The initial block has zero dependencies.
Every later block reads the original upstream matrix through the
linear observations X G and reads the preceding downstream
block through X T R. This is strictly lower triangular.

For a tree t, let v_t be its reference downstream weight and
let v_t^(i) be R applied to the literal stage weight in block i.
At every noninitial block, the multiproduct identity gives

    v_t^(i) = product over branches u of
                (G(w_u) + T(v_u^(i-1))),

where w_u denotes the exactly reconstructed upstream weight.
There are at most p-1 branches in every tree of order <= p.
The reference identity uses v_u in place of v_u^(i-1).

Now proceed by induction on i, simultaneously for all trees
of order <= p. The initial error belongs to J_0. If the errors
in the preceding layer belong to J_(i-1), the differences in
every factor in the displayed product belong to J_i, because
G(w_u) cancels and T raises the ideal filtration. Products of
elements congruent modulo an ideal remain congruent. Thus the
new error belongs to J_i. At block H it is zero. Read the last
downstream block and the untouched upstream matrix to obtain
any linear output of the product algebra.

For a prescribed common diagonal a, apply the theorem to the
upstream operator D-aI and feedback T-aI, then add aI to the
combined explicit matrix. The same additive bound holds if the
shifted feedback admits the indicated ideal filtration and the
shifted upstream has an explicit prefix realization.

## 3. Consequences and a nonsplit persistent example

By induction on the blocks, a fixed product of finite algebras
with a block-triangular extension admits linear explicit width
if each diagonal block is either split coordinate algebra (use
p Picard blocks) or has nilpotent ideal feedback (use H+1
sampled blocks). The first block may be handled by treating
the preceding algebra as an independent scalar component with
zero coupling. This covers all acyclic feedback between such
blocks, without a restriction on their off-diagonal couplings.
For prescribed common diagonals use the corresponding shifted
block maps. This iterative consequence is written; the two-block
construction, including the shifted version, is Lean-certified.

For a small nonsplit example, take K times K[epsilon]/(epsilon^2),
with

    D(u)=u,
    G(u)=2u,
    T(v)=epsilon*v.

The leaf weight is (1,1,0) in the basis of the scalar and dual
components. The two-vertex bush and three-vertex bush have
weights (1,2,1) and (1,4,4), respectively. These three vectors
span the full reference algebra. Furthermore the two-vertex
weight is a unit in that algebra. Thus the height-one ideal
is the entire nonsplit reference algebra and remains unchanged;
the previous split-persistent-ideal criterion does not apply.

Nevertheless T raises the two-step nilpotent ideal filtration,
and interpolation at p distinct nodes gives a downstream
multiproduct sampler with exactly p rows. With p scalar
Picard stages upstream and three p-row downstream blocks the
construction gives a 4p-stage explicit prefix realization
(and the corresponding shifted common-diagonal variants).
The example is not an assertion that 4p is minimal.

A genuinely recurrent nonsplit diagonal block whose feedback
does not raise such an ideal filtration remains outside these
linear-width results. We have not proved an unconditional O(p)
triangular upper for arbitrary finite algebras, nor a superlinear
lower bound. No classical RK stage minimum is changed.

## Verification

[MultiproductSampler.lean](../../lean/RKCert/ReviewedNative/MultiproductSampler.lean)
contains four audited entry points for the sampler.

[NilpotentFeedback.lean](../../lean/RKCert/ReviewedNative/NilpotentFeedback.lean)
contains eleven audited entry points for the branch products,
ideal error propagation, chronological matrix and linear overhead
theorems. All fifteen passed Lean 4.34.1, 4.36.0 and 4.37.1
with standard axioms only and no sorryAx.

The exact replay checks 630 dual-number multiproduct coordinates
and 5,328 actual tableau coordinates for the persistent nonsplit
example, through orders 3, 5, 7 and 9 and common diagonals 0,
1/3 and -2. It independently checks the reachability determinant.

Run `python3 -B replay.py | diff -u replay.expected.txt -`.
