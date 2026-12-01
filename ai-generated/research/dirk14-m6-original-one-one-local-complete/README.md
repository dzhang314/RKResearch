# Original real DIRK14 M6 (1,1): the entire clock-local true reverse cubic case is impossible

**Exact scope.** An original real ordinary width-19 order-14 C(2) lower triangular RK tableau with full E11 and actual M6 double gain E7→E8 cannot have core ranks (k,z)=(1,1) and **clock-local true reverse cubic d**. No assumption on f5, the forward low factor, the number of clean classes or the status of the coordinate algebra is required beyond these original ones. This does not exclude the distinct nonlocal d branch or an unrestricted width.

The [original (1,1) dispatcher](../dirk14-m6-original-one-one-dispatch/README.md) pays the genuine low ranks at the original tableau, its local forward cubic core, nonzero numerical q pools (the zero-pool inequality fails), and f5 in {3,4}. With d local its span is the true reverse invariant core. The remaining cases exhaust the actual forward factors:

* For f5=4, the [original saturated nonzero-pool theorem](../dirk14-m6-one-forward-local-reverse-saturated-nonzero-pool-exclusion/README.md) applies at k=1 and z=1.
* For f5=3 with actual constant forward factor, the [local constant-forward complete proof](../dirk14-m6-one-one-node-local-constant-original-constant-forward-complete/README.md) covers both constant and affine reflected factors and every actual clean/shared case.
* For f5=3 with genuinely affine forward factor, the [actual unsaturated exits](../dirk14-m6-one-forward-local-reverse-unsaturated-affine-exits/README.md) remove nonmatching factors under these exact hypotheses. The [complete matching-affine proof](../dirk14-m6-one-one-matching-affine-complete/README.md) removes the remaining genuine matching factors, including all endpoint/nonalgebra triples.

This mathematical join does not apply a d-only projection to nonlocal d. The M6 branch at (k,z)=(1,1) with nonlocal d remains a separate question, along with other chart ranks/gain placements. In particular no global stage interval changes.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

Five exact input pins, no new numerical or Lean theorem.
