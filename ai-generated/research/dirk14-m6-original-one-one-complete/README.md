# Original real DIRK14 at width 19: the whole M6 one-axis-per-side cell is impossible

**Result and exact scope.** There is no original real ordinary 19-stage lower triangular Runge–Kutta tableau of order 14 with full \(E_{11}\), the actual double gain \(E_7\to E_8\) (the \(M_6\) case), and original invariant-core ranks \((k,z)=(1,1)\). These are the ranks of the maximal actual diagonal-invariant subspaces of \(M_6\) and \(F_6\), respectively, not counts of weighted rows. No \(f_5\), ordinary sign, distinct-clock, clean-class, locality, numerical head-pool or coordinate-algebra hypothesis is added. This is not an unrestricted width-19 exclusion or a claim about the other three gain locations.

## Exhaustive dispatch at the original tableau

The [original one-one dispatcher](../dirk14-m6-original-one-one-dispatch/README.md) §§1,3 pays the genuine \(C(2)\), the literal endpoints and reverse \(d=D_3\ne0\), the actual local forward cubic \(h\), nonzero numerical \(q\) pools, and all lower forward ranks needed here. In particular \(F_3=\mathbb Rh\), the true \(F_4\) strictly contains \(F_3\), \(F_4\subset\mathbb Rh+w\mathcal P_1\), and \(f_5\in\{3,4\}\).

1. **Actual \(d\) is clock-local.** The [entire original local case](../dirk14-m6-original-one-one-local-complete/README.md) excludes it for both \(f_5\), both forward factor types, every clean/shared-label case, and all endpoint and nonalgebra geometries under these exact ranks.
2. **Actual \(d\) is not clock-local.** The original nonlocal \(M_4=d\mathcal P_1\), \(M_5=d\mathcal P_2\) apply without projecting away \(d\). Take the genuine \(F_4\) alternatives as follows. If \(f_4=3\), its true cap is equality and \(w\in F_4\); if \(f_4=2\), it is spanned by \(h,wL\) with a nonzero \(L\in\mathcal P_1\). Constant \(L\) again gives \(w\in F_4\). In the remaining case \(L\) is genuinely affine; this classification does not require \(f_5=3\). The disjoint ordinary-head-pool fork then is:
   * **Some numerical pool of the actual \(bw\) is nonzero.** If \(w\in F_4\), the [constant-forward live-bw exclusion](../dirk14-m6-one-one-nonlocal-constant-live-complete/README.md) applies. Otherwise the [actual affine profile separation](../dirk14-m6-one-one-nonlocal-affine-live-profile/README.md) leaves only the [coprime quartic](../dirk14-m6-one-one-nonlocal-affine-coprime-complete/README.md) and [divisible quartic](../dirk14-m6-one-one-nonlocal-affine-divisible-complete/README.md), which both have been excluded. Those profiles use genuine \(v=wL\in F_4\), not \(w\) at grade four. If \(f_5=4\), the stronger paid raw \(bw=\lambda d\) is compatible with all these exact arguments and adds no remaining case.
   * **Every numerical pool of the actual \(bw\) is zero.** The [original zero-bw ghost exclusion](../dirk14-m6-one-one-nonlocal-zero-bw-complete/README.md) handles all raw forms allowed by the original dispatcher, including a possible unpooled \(e\) term at a shared affine pole before its prefix detector. Its later two-cut argument uses actual ordinary-zero ghosts and genuine later weighted cleans with retained \(d\). This is not the already excluded zero numerical \(q\) pool fork.

Locality tests refer to the whole original raw \(d\); repeated numerical abscissae are not identified. All branches preserve the original amount and placement of the double gain. This join only binds the scoped source theorems. It supplies no new standalone arithmetic, native Lean tableau theorem or wider stage interval.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The seven direct endpoint manifests are immutable. The zero-bw subtree additionally exposes separate standard and direct recursive exact replays.
