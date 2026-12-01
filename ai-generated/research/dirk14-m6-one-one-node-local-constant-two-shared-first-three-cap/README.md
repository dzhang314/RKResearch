# Original real DIRK14 M6 (1,1), two shared roots: one early triple misses a mark

**Exact scope.** In the original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, restrict to the node-local constant-forward (1,1) **cleanless two-shared** j=2 case of the [exact menu](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md). At least one actual retained orientation sees at most **one** of the two marked labels among its first three actual retained heads. This is strictly stronger than forbidding both banks from starting with two marks. It permits the affine pole to be at either mark and leaves all later continuations open.

## 1. The two genuine products are already paid

The [pole-safe signed product](../dirk14-m6-one-one-node-local-constant-two-shared-double-marked-exclusion/README.md) §1 proves, on the two actual amplitude pairs at the two distinct proper fixed labels a,b in the forward coordinate,

    u_a v_a/C_a = u_b v_b/C_b,
    C_s = 1/[β_s D′(s)].

The u,v here are the unnormalized genuine w values. β_s in C_s is the **fixed** positive Lobatto mass. The product identity is paid directly by q[P₀ w²+D₀ w], with P₀ affine and D₀ quartic and no evaluation of D₀/P₀ at a marked pole. The class-summed actual ordinary weights, including the one duplicate, are the ones used in its two-atom identity.

By the [literal boundary](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and the [genuine two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md), the first three retained head rows are the true first three distinct nonzero weighted debuts in each direction. No pure zero, later same-clock second amplitude or absent physical row can replace one there. The forward and inverse measured rows at a shared label are its two actual different amplitude classes: the two early raw/retained prefixes are disjoint and the unique duplicate's earlier-forward representative is used. In either genuine bank the actual measured ratios are proportional to w with a single nonzero bank scale; the inverse scalar denominator is a signed ordinary **class sum**, not the fixed β_s or an individual raw weight.

## 2. Exhaust the actual first-three types that measure both marks

Suppose each actual first-three prefix observes both labels. Either its first two clocks are the two marks (AAR), or one mark is third and the first two contain the other mark and one regular (RAA or ARA). In local clock t the true paid primitive is φ=I[t(t−A)(t−B)], where A,B are the actual first two clocks and I integrates from zero. The normalized ratios equal φ at all three paid positions. The genuine third equation of the [actual cubic commutator](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md) §1 is

    z(A²+B²−4AB)+AB(A+B)=0.

For AAR the two measured twelvefold primitive values are s³(2t−s), t³(2s−t), at the two local proper marks s,t in either listed order. The true regular third exists in the premise and is not needed for these product values.

For RAA/ARA let d be the one actual regular clock, s the earlier local mark and t the actual third mark. The primitive is symmetric in the first two listed arguments d,s after the actual causal reads. The third equation is exactly

    (s+t)d²+(s²−4st)d+t s²=0,

and the two actual twelvefold primitive values at s,t are

    s³(2d−s),       3t⁴−4(d+s)t³+6ds t².

These depend affinely on d. Both assignments of the earlier marked clock are allowed. There is no model match at an undefined pole: the primitive reads are at genuine weighted rows, and neither formula divides by a regular value or by P₀.

Use x and y=1−x for the original opposite banks. Divide out their common nonzero normalization factors in the paid equality. With F_x,F_y the twelvefold primitive values at mark a (at y=1−a for F_y) and G_x,G_y the values at b, its necessary equation is

    C_b F_x F_y − C_a G_x G_y=0.

Both AAR was excluded in the preceding leaf. In the other cases the left side is bilinear in the one or two actual parameters d, each subject only to its genuine quadratic. The arithmetic deliberately includes every root of that quadratic, even one that could not occur as a distinct regular clock. No inadmissible fiber is silently removed and no new stage order is assumed at the fourth.

## 3. Standard-library exact lift with both homogeneous leading guards

At each of 1237, 202751 and 202987 the code reconstructs the six distinct fixed roots, their reflection and the exact cardinal denominators of C_s. The actual leading coefficient s+t of each genuine quadratic is positive for the real proper labels and has independently verified nonzero residue at every ordered fixed pair. Thus at a place over one such prime, both possible real regular parameters are integral; no unknown coefficient can escape to infinity at that place. The code takes the norm of the bilinear expression in the residue algebra obtained by imposing each monic quadratic. For a degree-one placeholder on an AAR side the expression does not use the variable. Every norm is nonzero, so the expression is a unit in that finite algebra and cannot map to zero under evaluation at any pair of roots into an algebraic closure. This also handles repeated quadratic roots or coincident clocks without assuming separability. Separately a 2×2 or 4×4 determinant of multiplication checks the same norm from the full product basis. The scan covers sixty one-quadratic and sixty two-quadratic actual paired prefixes per prime (all fixed pairs and chronological mark placements). A genuine characteristic-zero zero would reduce to a zero in one of those checked algebras. Contradiction.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

There is no new Lean statement or unrestricted real lower-bound change.
