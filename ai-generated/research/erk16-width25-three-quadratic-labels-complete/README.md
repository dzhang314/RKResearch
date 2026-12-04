# The three-quadratic-label ERK16 width-25 chart is empty

A real strictly explicit 25-stage tableau of ordinary rooted order sixteen cannot have \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and exactly three numerical clocks on its actual quadratic reverse seed. The [already closed weighted-quadratic branches](../erk16-width25-real-scope-ledger/README.md) handle \(\mathbf b\odot\mathbf q\ne0\). We exclude the remaining \(\mathbf b\odot\mathbf q=0\) branch. This leaves the one- and two-label gates; it does not prove an unconditional width-25 exclusion.

## 1. Intersect with every inactive signed seed relation

Use the [all-rank Lobatto theorem](../erk16-three-label-exact-lobatto-residual/README.md). Let \(S\) be the coordinate algebra spanned by the \(z\) nonorigin silent axes and the indicators of the \(r\) active signed seed fibres, with \(m_{\rm act}\) actual active seed sites. It contains \(F_8\) and the full original cyclic \(W_{10}\). All original exterior coordinates (including the literal origin if silent) have clocks on the nine-point Lobatto grid, and each of the nine clocks has a live exterior site. The three true signed seed fibres each have zero signed pool, so each has at least two physical sites; at most one fibre is a triple by the [matched physical count](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md).

Let \(t\) count the inactive seed fibres with a nonorigin silent site in \(S\), and define
\[
               \widetilde S\coloneqq
                  S\cap\bigcap_{\ell\ \mathrm{inactive}}
                              \ker\bigl((\mathbf d^{(\ell)})^\mathsf T\bigr) .
\tag{1}
\]
Here \(\mathbf d^{(\ell)}\) is the actual signed row of the original fibre. The \(t\) nonzero restricted rows act on mutually disjoint silent coordinate blocks and are independent. They are clock-eigenrows, so \(\widetilde S\) is invariant of rank \(z+r-t\). All rows \(U\) of the signed seed span annihilate \(E_{11}\), and \(F_8,W_{10}\) are in that full space; thus both are inside \(\widetilde S\).

Every inactive fibre not counted in \(t\) lies entirely outside \(S\), including a possible literal origin. Each such fibre consumes at least one exterior duplicate at its own seed clock. Counting the nine distinct exterior Lobatto sites gives
\[
              25-z-m_{\rm act}-9\ \ge\ 3-r-t .
\tag{2}
\]
Since \(m_{\rm act}\ge2r\), this gives \(\dim\widetilde S\le13\).

## 2. The thirteen-dimensional case is forced, with exact physical counts

If \(\dim\widetilde S\le11\), the [two actual clock-span steps](../erk16-three-label-exact-lobatto-residual/README.md#2-the-original-eighth-pure-space-is-in-the-coordinate-algebra) applied to \(F_8\subseteq\widetilde S\) contradict the anchored caps \(f_{10}\le13,\ f_{11}\le15\). Only clock invariance and the ranks are used in those two steps, not closure under pointwise products.

If \(\dim\widetilde S=12\), the [three-step clock argument](../erk16-three-label-lobatto-twelve-coordinates-excluded/README.md) puts \(\widetilde S\) in \(F_{11}\). Let \(\mathbf h\in E_{11}^\perp\) be the original reverse head, whose actual support uses at least four numerical labels outside the three seed clocks. As it annihilates (1), on \(S\) its restriction is a linear combination of the inactive signed-fibre rows restricted to \(S\). Any possibly nonzero pooled contribution from these restrictions is at a seed clock that also occurs outside \(S\): if the fibre is entirely inside \(S\), its signed pool is zero. Thus all potentially nonzero numeric \(\mathbf h\)-pools lie on the nine outside Lobatto labels. Its scalar moments through degree eight make them all zero. In particular, each of the four nonseed \(\mathbf h\)-clocks must have a duplicated outside label: \(\mathbf h\) is zero at every nonseed axis in \(S\). After the \(3-r-t\) required duplicated seed labels, the number of surplus exterior coordinates is at most
\[
               (25-z-m_{\rm act}-9)-(3-r-t)
                               =1+2r-m_{\rm act}\le1 ,
\]
using \(z+r-t=12\). It cannot supply four nonseed duplicates.

Therefore \(\dim\widetilde S=13\), and (2) is exact with \(m_{\rm act}=2r\). Every active fibre is a pair; every fully exterior inactive fibre is also a pair and uses exactly its one duplicate label. No other exterior labels are duplicated. In particular each inactive fibre having a site in \(S\) has at most one outside coordinate. A triple, if present, is unique, inactive, and has either two or three physical silent sites in \(S\). The phrase “outside” here counts original physical coordinates, not signed numerical pools.

## 3. Reduce the thirteen coordinates to one of the two excluded quartic charts

First enforce all inactive **pair** relations in (1). For a pair with one silent site in \(S\), its constraint removes that literal axis. Its numerical clock is already outside at the mate, hence Lobatto. For a pair with both sites in \(S\), the opposite signed coefficients constrain their values to agree: merge those two axes into one silent indicator atom, retaining the physical difference read in any causal quotient. The resulting space \(S^*\) is a coordinate subalgebra. Outside \(S^*\) all clocks are Lobatto, since the only added exterior coordinates are removed silent axes at the mates' labels; every nonseed outside label remains physically unique. The original nine live outside sites are still outside \(S^*\).

If there is no triple, \(S^*=\widetilde S\) has thirteen atoms. If there is a triple, \(S^*\) has fourteen atoms and the final constraint in (1) acts only on its silent members at the one numerical clock \(\xi\) of that triple. It leaves \(\widetilde S\) of dimension thirteen.

In either case the restriction of \(\mathbf h^\mathsf T\) to \(\widetilde S\) has at least four nonzero clock components. If it had at most three, all nonzero numerical \(\mathbf h\)-pools would lie on the nine exterior labels together with those at most three clocks. In the triple case the exceptional label \(\xi\) does not introduce an uncounted pool: if a triple member is outside \(S^*\), \(\xi\) is already Lobatto; if all three are inside, the constant indicator at that clock is in \(\widetilde S\) by their signed zero sum. Scalar interpolation through degree eleven would make all pools zero. But at a nonseed label, either a nonzero \(\mathbf h\)-site is inside the algebra without any signed-fibre constraint, or its single exterior site needs an inside contribution to cancel. Either forces a nonzero restriction component at that label. There are at least four such nonseed labels, a contradiction.

The signed span \(U\) is identically zero on \(\widetilde S\) by construction. The actual \(L_6=E_8^\perp=U+\mathbf h\mathbb R[Y]_{\le3}\) and the four independent moments thus give
\[
       F_8=\{\mathbf v\in\widetilde S:
                          \mathbf h^\mathsf T C^j\mathbf v=0,\ 0\le j\le3\}.
\tag{3}
\]
Indeed the kernel on the thirteen-dimensional space has rank nine, which is the actual rank of \(F_8\).

If there is no triple, apply the [thirteen-atom quartic obstruction](../erk16-three-label-lobatto-thirteen-coordinates-excluded/README.md) with the coordinate algebra \(\widetilde S\). The needed data are the actual scalar and pure grades, (3), \(W_{10}\subseteq\widetilde S\), and at least two nonzero exterior clocks on whose reads \(F_8\) vanishes. These hold here. A silent pair merged into a single atom may carry the quadratic block, but its constant value is read from its earliest original site and the difference reads have zero constant and zero generator. No deleted physical site is identified with a merely numerical duplicate.

If there is a triple, apply the [one defective clock quartic obstruction](../erk16-three-label-lobatto-weighted-rank-two-excluded/README.md#2-the-inactive-triple-has-just-one-defective-clock-direction) on \(S^*,\widetilde S\). We spell out why it needs no weighted-rank-two premise after this point. On the two or three silent members of the inactive triple, every actual \(v\in F_6\) satisfies both the linear and quadratic seed constraints: \(\mathbf d^\mathsf T v=0\) and \(\mathbf d^\mathsf T v^{\odot2}=0\), since \(F_6\subseteq E_{13}\) and \(v^{\odot2}\in F_{12}\). The other signed fibres contribute zero to these two constraints (active and merged pairs are uniform, removed axes and fully outside inactive fibres have zero input). On two silent triple members the nonzero subtotal forces both entries of \(v\) to be zero; on all three the zero signed total forces constant values, by the one-dimensional nondegenerate quadratic form on \(\ker(\mathbf d^\mathsf T)\) modulo the constant. This supplies the same single clock defect direction \(\Delta\), absent from every \(F_6\) vector, and in particular absent from \(V,\mathbf w\). Elsewhere the actual \(S^*\) atoms are an ordinary coordinate algebra.

The remainder of the masked quartic obstruction uses only that one deficit, (3), the rank-thirteen space, and the genuine paid outside grade-eight read. In forward invariant rank two, the real \(\mathbf w\in F_3\) gives \(\mathbf h\)-weighted clock moments through degree eight. Its joint clock/head quotient has no mismatched interior scalar inputs away from \(\xi\): a nonzero \(\mathbf w\)-pool at \(\xi\), or an absent restriction there, spends the one \(H/V\) direction at \(\xi\) via \(\Delta\). If there are eleven restriction clocks, \(H=V\) and the one omitted \(\mathbf w\)-pool is at \(\xi\) instead. In rank one the actual tilted \(A\mathbf q=p(C)\mathbf w\bmod V\) gives moments through nine, and the eleven-pool Cauchy comparison gives a cubic \(B=R/p\) matching \(A\mathbf q\) at every head off \(\xi\); a possible root-head is treated by its nonzero pool, not by division at that clock. A constant \(p\) is already excluded by the paid grade-three chronology. These are precisely the two cases of the referenced one-defect proof, with \(\widetilde S\) and the actual \(S^*\) atoms as specified above.

In both cases the exceptional numerical clock is removed by the mask \(X-\xi\). All genuine outside-\(S^*\) rows kill \(F_8\), and there are at least two distinct nonzero outside clocks to earn the three first and two second masked primitives. Their degrees are unchanged (scalar through seven, actual unary grade through eight). The real quartic determinant is nonzero at every ratio different from zero and one, by its quadratic factor \(15z^2-24z+10\). This excludes the remaining triple case.

Thus no three-label actual width-25 tableau remains. The one- and two-label cases are separate.
