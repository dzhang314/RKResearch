# One silent site with a zero weighted quadratic defect has a rigid two-fibre core

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the rooted order conditions through order sixteen. Use rooted grade equal to tree size minus one. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and exactly three numerical labels on the original quadratic reverse seed \(\mathbf d\). Suppose
\(\mathbf b\odot\mathbf q=0\), where \(\mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2}\) and \(\mathbf c=A\mathbf1\), and exactly one actual output weight is zero.

**Theorem.** The silent site is physical stage two. The pure ranks are \(f_3=2,\ f_4=4\). If \(\mathbf v\coloneqq A\mathbf e_2\), then \(\mathbf b\odot\mathbf v\) is nonzero on exactly two of the three original seed fibres. The weighted fourth space sees the head modulo the seed span. Let \(\eta\) be the label of the third seed fibre and \(\kappa\) the coefficient in its actual normalized fourth fit, defined in (4) below. If \(\kappa\ne0\), the only remaining endpoint possibility is \(b_o=b_t=1/72\) with every \(F_8\) terminal read zero. If \(\kappa=0\), the same endpoint restriction holds whenever the third fibre is at forward clock one or \(b_i/d_i\) is uniform on its physical seed sites.

Neither the case of several silent sites nor both of the remaining one-silent-fit alternatives is claimed impossible.

## 1. Locate the silent site and determine the cubic pure space

There is a first physical stage with \(c_i\ne0\) because the ordinary first moment is \(1/2\). At this first stage \(A\mathbf c\) has zero read by strictness, so \(q_i=-c_i^2\ne0\), and hence it is the unique silent stage. All preceding zero-clock stages have identical rooted profiles: the one-vertex profile is one; every larger profile is zero by the defining recursion and induction on tree size. If there were two of them, their physical roles could be merged into the earliest one, adding its input taps and output weight, with every rooted elementary weight unchanged and strict triangularity preserved. This would contradict the [established 25-stage floor](../erk16-arbitrary-ring-floor25/README.md). Thus the silent stage is two, \(\mathbf e_2\in F_2\), and \(\mathbf q=-c_2^2\mathbf e_2\). In particular \(d_2=h_2=0\) because \(\mathbf e_2\in E_8\) and \(L_6=E_8^\perp\), where \(\mathbf h\) is the normalized generator of \(L_3/U\) with \(U=\operatorname{span}(\mathbf d,C\mathbf d,C^2\mathbf d)\), \(C=\operatorname{diag}(\mathbf c)\).

The column \(\mathbf v=A\mathbf e_2\) is nonzero, for otherwise the silent stage could be deleted outright. Its \(i=2\) entry is zero, so every nonzero entry has nonzero ordinary weight. By the [exact original grade counts](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md),
\[
              \mathbf b\odot \mathbf v\in
                     \mathbf b\odot F_3\subseteq\operatorname{span}(\mathbf d,C\mathbf d).
                                                                                \tag{1}
\]
A nonzero affine multiplier on three distinct seed labels is nonzero on at least two. If it were nonzero on all three, the three separate physical clock parts of \(\mathbf v\) would span an invariant rank-three subspace of \(F_5\) by quadratic clock interpolation. Adding the independent clock axis \(\mathbf e_2\) would give an invariant rank-four subspace in \(F_5\), forcing \(f_6\ge7\) by the [paid forward Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean), contrary to six. Thus \(\mathbf v\) occupies exactly two seed fibres, called the core below; its nonzero value is uniform on each by the [original seed uniformity](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). Equation (1) then gives \(b_i/d_i\) constant per core fibre and zero ordinary \(b\)-pool on each of those physical fibres.

Likewise if \(\mathbf b\odot F_3\) had rank two, we could take a genuine grade-three column with weighted row \(\mathbf d\), subtract its stage-two value times \(\mathbf e_2\), then use its three physical clock parts in \(F_5\) together with \(\mathbf e_2\). This would give the same impossible Hermite gain. Hence \(\mathbf b\odot F_3\) has rank one and \(F_3=\operatorname{span}(\mathbf e_2,\mathbf v)\), since the only silent coordinate is two.

## 2. Rule out the invisible forward fourth advance

If \(f_4=3\) then
\[
                  F_4=\operatorname{span}(\mathbf e_2,\mathbf v,C\mathbf v).
\]
Put \(\mathbf w\coloneqq\mathbf c-c_2\mathbf e_2\) and let \(V=\operatorname{span}(\mathbf v,C\mathbf v)\), the space of separate physical clock parts of the two-fibre column \(\mathbf v\). From the actual forward order construction, the input-degree one, two and three primitive defects
\[
                    (m+2)A(C^m\mathbf w)-C^{m+1}\mathbf w,\qquad m=0,1,2,
                                                                                \tag{2}
\]
lie in \(\operatorname{span}(\mathbf e_2,\mathbf v,C\mathbf v)\): the original \(\mathbf c\)-defects are in \(F_2,F_3,F_4\), and removal of \(c_2\mathbf e_2\) introduces only multiples of \(\mathbf v\) and \(\mathbf e_2\). Their values at stage two are zero, because \(\mathbf w\) vanishes there and before it. Thus all three rows in (2) are in \(V\). Also \(A\mathbf v\in F_4\) and its stage-two value is zero, so \(A\mathbf v\in V\).

Here is the resulting forward calculation on the actual stages. If \(\mathbf v_\alpha\) are the two separate physical fibre parts and \(i_\alpha\) their first sites, put \(k_\alpha=w_{i_\alpha}/v_{i_\alpha}\) and \(\boldsymbol\delta=\mathbf w-\sum k_\alpha\mathbf v_\alpha\). The sum of the two incoming \((A\mathbf v_\alpha)_i\) at each site is the corresponding entry of \(A\mathbf v\in V\). Up to the second fibre's first occurrence, only the earlier fibre can contribute incoming values by strictness. Hence those values are uniquely determined as a fixed multiple of \(v_i\) for each seed clock, and vanish off the support. Forward induction using the first primitive in (2) now makes \(\boldsymbol\delta\) zero through both reference indices: compare with the first occurrence of a given clock for a repeated physical seed, use the zero incoming value offseed, and use \(w_i=0\) at clock zero. At later sites, subtract the reference at the same seed label times \(v_i/v_{i_\alpha}\), or zero offseed. The two incoming differences have sum zero and hence one degree of freedom. Subtracting the reference in each of (2) leaves
\[
                \frac{c_i^{m+1}}{m+2}\delta_i
                       =\xi_i M_m+[A(C^m\boldsymbol\delta)]_i,\qquad m=0,1,2 ,
\]
where \(M_m\) is the difference of the two \(k_\alpha\alpha^m\) and the reference incoming \(\boldsymbol\delta\) is zero. At the first nonzero \(\boldsymbol\delta\), its clock \(r\ne0\) makes \((M_0,M_1,M_2)\) proportional to \((r/2,r^2/3,r^3/4)\). If all earlier nonzero \(\boldsymbol\delta\) has clock \(r\), the incoming vector is proportional to \((1,r,r^2)\). At a nonzero current entry of clock \(x\), the determinant with \((x/2,x^2/3,x^3/4)\) is \(r^2x(x-r)^2/24\); it must vanish, so \(x=r\). This exact determinant is [already replayed](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md).

Thus the nonzero entries of \(\mathbf w\) use at most three clock values. The only nonzero clock removed from \(\mathbf c\) in forming \(\mathbf w\) was \(c_2\); counting it and zero gives at most five scalar values on the original stages. A squared nodal polynomial of degree at most ten contradicts the scalar moments. So \(f_4\ne3\), hence \(f_4=4\).

Now \(\mathbf b\odot F_4\) has dimension three. If it were contained in \(U\) it would equal \(U\), and \(F_4\) would be invariant: the weighted image is invariant and the only weighted kernel is \(\mathbb R\mathbf e_2\subset F_4\). The paid outgoing gain at grade four would give \(f_5\ge6\), impossible. Thus the head direction is genuinely present.

## 3. Normalize the paid fourth fit and eliminate the stated endpoint cases

Let \(U_2\subseteq U\) be the span of the two physical signed core rows. They are the independent weighted images of \(\mathbf v,C\mathbf v\) in \(F_4\). Let \(\eta\) be the third forward seed label. With \(\mathbf h\) normalized to zero at every physical seed finisher, choose the quartic pure column by subtracting the two core parts and the stage-two value as necessary:
\[
                    \mathbf u\in F_4,\qquad
                    \mathbf b\odot\mathbf u
                                  =\widetilde{\mathbf h}\coloneqq\mathbf h+\kappa\mathbf d_\eta,
                       \qquad u_2=0.                                         \tag{4}
\]
Here \(\mathbf d_\eta\) is the signed seed row supported on the inactive fibre. Uniformity of \(F_4\) on each seed fibre gives \(\mathbf u=0\) on the two core fibres (use their last physical sites in (4)). On the inactive fibre its constant value is nonzero if \(\kappa\ne0\), by the last site there, and zero if \(\kappa=0\). Thus if \(\kappa\ne0\) the entire inactive fibre consists of actual head sites for \(\widetilde{\mathbf h}\). If \(\kappa=0\), \(\mathbf h\) is disjoint from the whole seed support.

The invariant span of \(\mathbf e_2,\mathbf v,C\mathbf v\) and the actual marks of \(\mathbf u\) give \(W=F_7+CF_7\) of rank eight and
\[
                  \mathbf b\odot W=U_2+\widetilde{\mathbf h}\,\mathbb R[X]_{\le4}(\mathbf c).
                                                                                \tag{5}
\]
Indeed \(F_4\) is their span at grade four; each next span through \(F_7\) attains \(f_5,f_6,f_7=5,6,7\) by the independent head marks modulo the seed span (at least seven distinct nonzero quotient clock components). The same marks at degree four yield rank eight in \(W\). The ghost axis is unweighted throughout. All columns in \(W\) vanish at the terminal; so does \(\mathbf u^{\odot2}\) there since the terminal is live and \(\widetilde h_t=0\).

First suppose \(b_t\ne1/72\). The actual terminal pure cardinal has terminal value \(1-72b_t\ne0\) by the [original endpoint calculation](../erk16-width25-eighth-nine-three-quadratic-labels-visible-pair-endpoints/README.md), hence \(W=\ker(\operatorname{ev}_t|F_8)\) and \(\mathbf u^{\odot2}\in W\). By (5) and disjointness from the core, \(\mathbf b\odot\mathbf u^{\odot2}=\widetilde{\mathbf h}\odot R(\mathbf c)\) for a nonzero \(R\) of degree at most four. Thus \(u_i=R(c_i)\) whenever \(\widetilde h_i\ne0\). If every \(\widetilde{\mathbf h}\)-pool cancels, then so does its ordinary \(b\)-pool, and there are at least fourteen head sites. The core two fibres account for at least four more sites and ordinary zero pools, and there is also the actual silent second stage. The remaining at most six numerical ordinary pools contradict scalar precision fifteen. Hence there are at least thirteen distinct nonzero head pools.

If \(\kappa\ne0\), the inactive fibre uses at least two head sites at one clock, so there are at least fourteen physical head sites. The count \(4+14+1+2=21\) for core, head, silent stage and literal endpoints leaves at most four distinct proper clean clocks (live sites outside core and head); here clean sites are outside the whole original seed and original head as well. Exactly the [clean scalar argument](../erk16-width25-eighth-nine-three-quadratic-labels-visible-fourth-complete/README.md) now applies:
* the ordinary \(R(X)\,dX\) moment through test degree eleven is supplied by clean live sites, since the core pools cancel, head moments equal those of \(\widetilde{\mathbf h}\), and the unique silent site contributes zero;
* positivity forces \(r+2k\ge10\) for \(r=\deg R\) and \(k\) proper nonzero-\(R\) clean labels. For \((r,k)=(4,3),(2,4)\), the actual reverse first stop and Jacobi check exclude the case;
* in the saturated \(k=4,\ r=3,4\) cases, the two first forward and reverse primitive pairs are earned in the same way. The two core indicators are true pure columns in \(F_4\) from \(\mathbf v,C\mathbf v\). For the forward masks one can clear the one additional site with the literal pure axis \(\mathbf e_2\in F_2\) if needed; its advance vanishes at clean by (1). The pure head is \(\mathbf u\), with (5) and the actual \(F_7\) fit supported only on core and head. In reverse, clear the two core rows with \(U_2\) and use \(\widetilde{\mathbf h}\in L_3\); its marked transposes and the paid primitive discrepancies vanish at clean because they are in \(L_6\). This re-establishes both outer pairs and the six \(X(1-X)\)-weighted global tests of the same scalar theorem, on the actual original physical sites. That theorem closes the case.

If \(\kappa=0\) and the inactive fibre is at forward clock one or has constant \(b_i/d_i\), the analogous boundary case is sufficient. All six or seven seed sites are disjoint from the thirteen or more head sites, so the physical count with the silent stage and the two endpoints leaves at most three proper clean clocks. The inactive seed contribution to the moments with \(X(1-X)\) vanishes, either at clock one or by its signed pool cancellation. Thus \(r+2k\ge10\) forces \(r=4,k=3\), and \(RT\) is the fixed degree-seven Jacobi grid factorization. For the actual reverse \(Y\)-test the inactive fibre is zero at clock one or can be cleared by its \(U\)-row, respectively. The same exact fixed-grid reverse stop excludes this case.

Finally, if \(b_t=1/72\) and either \(b_o\ne1/72\) or some \(F_8\) column has nonzero terminal value, then \(W=\ker(\operatorname{ev}_t|F_8)\) still holds. In the first condition use the actual origin cardinal value \(72b_o-1\) from the endpoint calculation. Now both \(\mathbf u^2\) and the terminal pure cardinal are in \(W\). On the head, (5) gives \(u_i=R(c_i)\) and \(-c_i L'(c_i)/72=R(c_i)T(c_i)\) with both degrees at most four; the at least thirteen nonzero pools give the polynomial identity. The same terminal fixed-grid reverse argument in the [pair endpoint proof](../erk16-width25-eighth-nine-three-quadratic-labels-visible-pair-endpoints/README.md) applies. In the \(\kappa=0\) case it uses the same stated condition on the inactive fibre: if at clock one it contributes no reverse mask, and otherwise its ordinary pool cancels and its individual reverse read is cleared by its \(U\)-row. In either case (5) and the terminal fit force the live nonseed nonhead clean clocks to be zero, one, or an interior Lobatto root. The four roots of \(T\) need ordinary clean representatives by the positive \(R\)-weighted grid test (the inactive clock-one contribution does not affect any proper grid node). A last nonzero actual reverse clean read therefore exists and is among the same 280 excluded stops, including the endpoint receiver allowed there.

These are written scoped exclusions using the pinned exact scalar certificates. The remaining alternatives are not a claim of a general order-sixteen stage lower bound or an end-to-end Lean theorem.
