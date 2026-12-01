# Original real DIRK14 width 19: complete M6 two-reverse/one-forward exclusion

**Original-tableau theorem.** There is no real ordinary lower triangular RK method of order 14 and exactly 19 physical stages with full E11, actual M6 double gain E7→E8 and actual invariant-core dimensions (k,z)=(2,1). Neither a numerical q-pool sign or support assumption nor a low forward rank or geometry assumption remains. This excludes only one of the original full-E11 M6 invariant-rank cells. It is not a complete M6 exclusion, an assertion about any of the other three gain placements, or a stronger unrestricted real stage bound.

## 1. Bind the actual inputs before the split

The [original full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md) starts from the literal original tableau, not a merged bank. It pays C(2), the actual origin and terminal, D1=D2=0, the true F6/F7 terminal-zero constraints, actual nonzero reflected cubic d, and the M6 rank sequence. Here k is the dimension of the largest clock-invariant subspace U_r of M6=Ann E7, and z is the analogous dimension of U_f in F6. They are not counts of distinct or individually nonzero weights. The actual pure flag has f3=1, f6=5 and f7=6. The actual signed dimensions at M3,M4,M5,M6,M7⁰ are 1,2,3,5,6. The original numerical B∞=Ann U_r is only used as a clock-invariant trace, not automatically as a higher stage flag.

The [original M6 low-core ingress](../dirk14-m6-original-low-core-exits/README.md), §§1,2,5, provides the following facts at these ranks:

* M4 is not invariant; M5=M4+C M4 (equivalently with inverse Y). The backward cap places d in U_r at k=2. It is node-local: clock invariance would project any support on two labels into two directions and C d together with d would fill the actual M4 with the invariant U_r. More labels would already need more than two independent invariant directions. Thus the actual d, not a selected aggregate, is supported at one real clock.
* At z=1 any nonlocal forward cubic is excluded. Therefore the genuine h=Ac²−c³/3 spans U_f, a literal one-dimensional local space.
* If every **numerical** q pool vanishes, the whole (2,1) case is already excluded in §5. No inference from raw support is used to decide which fork holds.

All that remains at this point has at least one nonzero numerical q pool. The true F5 cap U_f+w P2 bounds f5≤4; the strict consecutive incoming/outgoing steps from f3=1 give f5≥3, as paid in the [unsaturated ingress](../dirk14-m6-one-forward-local-reverse-unsaturated-affine-exits/README.md). These are the actual ranks prior to any causal projection. When f5=3, that same ingress gives F4=span(h,w L_f), with L_f a true nonzero polynomial of degree at most one. Thus the following cases are disjoint and exhaustive.

## 2. Exact split and endpoints

| Remaining original branch | First paid contradiction or continuation |
| --- | --- |
| All numerical q pools zero | [Original low-core proof, §5](../dirk14-m6-original-low-core-exits/README.md). No requirement on f5. |
| Nonzero numerical q pools, f5=4 | [Saturated nonzero-pool exit](../dirk14-m6-one-forward-local-reverse-saturated-nonzero-pool-exclusion/README.md), using the node-local d already proved at k=2. |
| Nonzero numerical q pools, f5=3, L_f constant | [Direct rank-only constant exit](../dirk14-m6-two-reverse-one-forward-constant-rank-only-constant-exclusion/README.md). It forces every numerical ordinary bw pool to vanish, then uses all paid q moments of degree 0–9 and the constant factor to get bw in the actual M4 intersection Rd. The real fixed inverse cubic applies. This is the preferred endpoint; none of its older constant-factor subcharts are needed. |
| Nonzero numerical q pools, f5=3, L_f genuinely affine, except the shared nongrid case | [Unsaturated affine guarded exits](../dirk14-m6-one-forward-local-reverse-unsaturated-affine-exits/README.md), §§1–2, and the actual [fixed reverse cubic proof](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md), §§1–3. The remaining e component must be nonzero, with its actual local clock at the forward affine root ν, neither a root of G nor numerical 1. This guards both numeric endpoints and preterminal repeats without assuming an erased copy. |
| Nonzero numerical q pools, f5=3, genuine affine and that actual shared nongrid pole | The exact guarded chronological sequence below. |

In the last branch the [shared nongrid reduction](../dirk14-m6-two-reverse-one-forward-affine-shared-nongrid-reduction/README.md) binds the finite possible inverse mark t=1−ν and the actual eight-head numerical trace to the original F/E flags. The [trailing-pure gap](../dirk14-m6-two-reverse-one-forward-affine-nongrid-trailing-pure-gap/README.md) forms the genuine causal d-only reverse correction and same-clock ordinary shear: it keeps the second axis e′ on the one early β-live t row, and proves why its actual advance is not a lower-grade local refund. The [fourth-and-fifth gaps](../dirk14-m6-two-reverse-one-forward-affine-nongrid-fourth-and-fifth-gaps/README.md) eliminate every pure row before weighted four and any pure t before weighted five. The [all-heads-after-fifth proof](../dirk14-m6-two-reverse-one-forward-affine-nongrid-all-heads-after-fifth/README.md) rules out the other pure heads before weighted five.

The [scoped sixth exclusion](../dirk14-m6-two-reverse-one-forward-affine-nongrid-sixth-exclusion/README.md) closes the now-exhaustive comparison. If the first pure row follows weighted five but precedes six, the true M6/M7⁰ matched-head diagonal contacts and anchored degree-six scalar force two guarded cubics to share its clock, impossible. Otherwise all six weighted rows have a genuine pure-free prefix. Its degree-six scalar anchored at the five fixed weighted clocks agrees through the sixth with a multiple of the **retained** e′; its paid advance gives the sixth linear constraint, whereas the matched R primitive gives the sixth quadratic. Their padded determinant is nonzero on the complete lower residue tower. The validated unit leading coefficients and exact factor counts ensure every actual characteristic-zero amplitude would have reduced to one of the checked fibres. Neither the ghost clock nor the sixth amplitude is assumed integral. The physical proof requires no low-grade e quotient or full numerical equality of E8.

This exhausts all original (k,z)=(2,1) branches at the M6 gain. In particular **there is no remaining f5 or q-pool hypothesis in the conclusion**. Other nonzero-core M6 cells and other full-eleven gain placements are outside this join. The documented unrestricted real DIRK14 interval is unchanged.

## 3. Replay and arithmetic scope

The manifest pins all eleven direct mathematical and executable predecessors named above, in explanatory order. Their files are verified individually. This small join adds no new scalar arithmetic, no Lean theorem, and no claim about unrelated dispatcher branches.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
# Within the sibling sixth-exclusion packet, with python-flint available:
bash replay.sh both direct
~~~
