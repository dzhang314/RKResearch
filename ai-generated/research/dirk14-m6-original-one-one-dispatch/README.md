# Original real DIRK14 M6 (1,1): disjoint branch ledger

**Scope.** Original real ordinary lower triangular RK of order 14 with 19 physical stages, full E11, actual M6 double gain E7→E8, actual invariant-core dimensions (k,z)=(1,1). This is an input-pinned inventory and partial-dispatch theorem, not a complete exclusion. It does not use the (2,1) endpoint in a stronger dimension.

## 1. Truly original inputs and fork

The [full-eleven dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md) pays C(2), the literal origin and terminal, D1=D2=0 and the actual nonzero reflected cubic d. The [M6 low-core exits](../dirk14-m6-original-low-core-exits/README.md), §§1,2,5, give the numerical trace V=Ann U_r, actual U_f=Rh for the true local forward cubic h, and no all-zero numerical q case. For the last assertion the zero-pool inequality there would read 11−1−1≤7+1, which is false. All remaining cases therefore have a nonzero numerical q pool, at least twelve nonzero supported numerical labels from the paid degrees 0–10.

The true F5 cap is U_f+wP2. The strict forward steps from f3=1 through f5, as paid by the forward two-detector argument in the [unsaturated ingress](../dirk14-m6-one-forward-local-reverse-unsaturated-affine-exits/README.md), place f5 in {3,4}. This part of that argument uses only the actual forward low flags, not a d projection. For f5=3 the genuine F4 head is w L_f with a nonzero polynomial of degree at most one. Distinguish d clock-local from d nonlocal in the original tableau, rather than from the number of nonzero pooled ordinary labels.

## 2. Local d: exactly the following open subcases

The actual local d spans U_r. If f5=4, the [original saturated nonzero-pool exit](../dirk14-m6-one-forward-local-reverse-saturated-nonzero-pool-exclusion/README.md) excludes it. In the remaining unsaturated case:

* If L_f is genuinely affine, the [guarded unsaturated exits](../dirk14-m6-one-forward-local-reverse-unsaturated-affine-exits/README.md) leave only L_f proportional to the true affine reverse factor L_r. This is a real matching factor, not a promise that its root is proper or that w is constant there. It remains open here.
* If L_f is constant, the [tight Gram and clean theorem](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) forces radical exactly the cubic mask, class inertia (13,4,1) or (12,5,1), unique physical duplicate, raw q-silence on every actual clean class, and the literal origin weight 1/56. The chart has at most one proper clean and either fourteen or fifteen headed classes. The true profile P from the grade-six endpoint sum has degree at most three.
  * With zero proper cleans, the chart stays open with the stated rank, sign and clock conditions.
  * With one proper clean ρ, the [one-root proof](../dirk14-m6-one-one-node-local-constant-one-clean-coprime/README.md) and [extra-root proof](../dirk14-m6-one-one-node-local-constant-one-clean-extra-root/README.md) require gcd(D,P) proportional to x−ρ, deg P≤2, and if P is quadratic, actual affine reverse factor L proportional to P/(x−ρ). This leaves the linear and matched quadratic profiles; a numerical agreement with the fixed Lobatto measure is not an increased ordinary order. The [two-sided chronological proof](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) requires two early heads in either true retained orientation. A third proper clean is possible only in the quadratic case with an explicitly pinned nongrid second root, and cannot be third in both banks.

The Gram form argument through radical and inertia needs neither w∈F4 nor a literal class algebra: in any of the node-local cases, bh∈Rd, and all numerical bw pools being zero would force bw∈Rd by the paid nonzero q moments, contradicting the true fixed-grid reverse cubic. Therefore the same tight inertia statement on V holds in the matching affine case, but the binary/clean classification of the constant case does not transfer without a new proof. In particular no w² membership at the affine pole is inferred.

## 3. Nonlocal d: actual short polynomial flags, not a folded local bank

The true M3 cap is U_r+Rq. Let e span the clock-local U_r axis, with clock θ. Nonlocal d has a nonzero q coefficient, so after normalizing q write d=q+αe. Since raw q is nodewise perpendicular to U_r and has at least six labels, d uses at least six raw labels. It follows from the actual ranks and clock advances that

    M4 = d P1,    M5 = d P2,    M6 = U_r + d P3.

In particular M4∩U_r=M5∩U_r=0. The pure cubic h is local and its actual bh belongs to M3=Rd. It follows that bh=0 literally (a nonzero locally supported vector cannot be a multiple of this d). The true forward mask rows therefore all have raw ordinary weight zero. On any still-open subcase in which bw has a nonzero numerical pool, the same radical-and-inertia equality on V holds: the proof uses bh annihilating V and at least nine numerical bw-supported labels from its genuine degrees 0–7, not locality of d otherwise. This is a form on V, not an inertia assertion on arbitrary individual raw weights.

For clarity the actual unsaturated and saturated constraints are:

| Nonlocal branch | Exact remaining head-weight form |
| --- | --- |
| f5=4 | bw=λd for some real λ. Indeed bw and c²bw are in the true M5 by the genuine saturated F5=U_f+wP2. Comparing their d polynomials on at least six actual d labels forces a polynomial of degree at most two multiplied by x² still to have degree at most two, hence constant. |
| f5=3, constant L_f | bw=d L, deg L≤1, since w is genuine F4. |
| f5=3, genuinely affine L_f | bw=λd+ζe with ζ L_f(θ)=0. Compare the true b w L_f in M4 with bw=u+q Q3 in M6, using local Euclidean q-orthogonality to U_r at at least six labels. The polynomial relation L_f Q3=R1 gives Q3 constant, and the remaining e coefficient must vanish after multiplication by L_f. |

This also separates the zero **ordinary-head** pool fork from the already excluded zero **q** pool fork. Since d and q have the same numerical pools and there are at least twelve nonzero such pools, in the first two rows all bw pools vanish exactly when bw=0 literally. In the last they vanish exactly when λ=0, which still permits a genuine nonzero e source at an actual shared forward pole. None of these nonlocal forks is claimed excluded here. In particular the d-only one-axis causal reduction used for the local case is not applied to a nonlocal d.

## Replay and handoff

The eight pinned predecessors supply exactly the original ingress, the two proved local exclusions, and the new constant-cell necessary conditions. This ledger adds no separate arithmetic or native theorem.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The real unrestricted DIRK14 interval remains unchanged.
