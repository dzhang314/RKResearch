# The entire zero-β signed-rank-three cubic cover fails at a forced on-fifth clock

There is no order-nine strict SDIRK tableau over a characteristic-zero field with width ≤13, exact active depth seven, ordinary cubic pure rank two, signed cubic pure rank three, ℓ=2, β=0 and forward singleton k=5 or 6. No assumptions on individual weights or pooling. This does **not** exclude k=4, whose two fifth-height clocks are generally free, or the distinct signed-rank-two sectors. The unrestricted interval is still 13–14.

Use the [original cubic head and its true-source derivation](../sdirk-nine-seven-edge-zero-beta-signed-three-cubic-heads/README.md). In its normalized physical coordinates N=A/g−I, H=diag(h), q=(1/g−2)/7 let Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, and let Lⱼ be the shifted normalized Laguerre scalar profile of Fⱼ. The eight known rows are the source, u,v, the two second sites t=2q,z, the two third c=3q,x=q+2z−2, and on-fourth a=4q. These form a predecessor-closed subgraph: the third off cannot feed the on-fourth in a single edge, since that would put it on a longest path. No chronological order between independent rows is needed. Through these eight rows the defect d is 1/2 at the source and zero elsewhere.

## Integral reconstruction on the marked head field

The original z-cubic is irreducible over the degree-eight diagonal field and its primitive norm is irreducible of degree 24, so every possible original pair (q,z) identifies the same abstract K=Q(q,z). At **each** of 263:q=108,z=209 and 457:q=314,z=102, D and the original cubic are full degree and their selected roots have unit derivatives. Hensel first embeds the diagonal field, then K into the chosen local field. The original quadratic X²−2X−1 splits with two distinct simple roots at both places. Every extension of the place retains the two marked roots and their differences, and both orders are checked. There is no assumption that a particular real embedding arbitrarily specializes to a prescribed different conjugate: a fixed presentation of the entire field admits the given place. The 16 real candidate heads in particular are covered.

At each place verify T=7q+2 and every small integration denominator are units. Reconstruct the actual R₄ through the unique ordinary cardinal values at distinct u,v,t,z,c: the source read is zero and c has nonzero R₄,c. This gives F₃,c=λ₇/R₄,c. In R₃, the product R₃,c F₃,c is given by the two-mark test with the other two last clocks x,a removed, so R₃,c is determined. The true source read again vanishes and the six remaining weights R₃,u,R₃,v,R₃,t,R₃,z,R₃,x,R₃,a follow from the six scalar moments by the unit Vandermonde at u,v,t,z,x,a. Check R₃,x and R₃,a are units. The separate product R₃,x F₃,x therefore gives F₃,x. Explicitly the F₃,x residues are 61 and 278, respectively; neither is forced by an arbitrary choice of local real embedding.

At each second site the true parameter-free cubic and clean d give its two first-neighbour tap sums as in the head theorem. On the on-third only t feeds it at the previous level, with coefficient F₃,c/(N²1)ₜ. On the **actual** off-third, let V_t,V_z be its two lower taps multiplied by the corresponding individual F₂ feeds. Then V_t+V_z=F₃,x, tV_t+zV_z=(2x/3)F₃,x by the true third-row mean. Invert the checked distinct pair t,z and the two nonzero F₂ feeds. The remaining first-neighbour taps use the original u,v weighted Vandermonde, and the source tap restores the stated row sum. Finally R₃N=R₄ with proved unit R₃,a reconstructs each on-fourth coefficient, with its off-third coefficient zero. The literal scripts check all eight row sums and these exact maximal feeds. This is a lift of the known physical eight rows in K(u,v); arbitrary further tableau coefficients or raw output weights need not be integral.

## One unknown off-fourth site and one fixed on-fifth site

The true R₂=bᵀN² can see only the eight known rows, the off-fourth y and on-fifth e=5q (possibly some individual readings zero). If k=5 there is only this fifth row; if k=6 the other fifth is off-longest and has only one remaining outgoing hop. The distinct shifts y≠e follow from their common true reversed height pair. No assumption on the off-fifth actual output is involved.

Use the nine actual ordinary stage columns of grade ≤4
```
1, h, h², h³, h⁴, F₃, h F₃, F₄, d .
```
Their respective formal models are the five powers, L₃,hL₃,L₄,0. The 8×9 evaluation on the known rows has rank eight at each complete place: the minor omitting the first column has residues 68,195 at 263 and 219,238 at 457 for the two orders. Hence it is a unit originally. Normalize the uniquely vanishing column K on these eight by this pivot, and let k(h) be its computed scalar profile. For the actual Q(h)=(h−e)(h−y) every visible row kills Q(H)K, either by the true clock factor or the physical column. Its original model test is
```
μ₂(h(h−e)k) = y μ₂((h−e)k),
```
where μ₂ is the established R₂ functional. The slope specializes to 13 and 180 respectively, a unit in every marked orientation. Thus y is algebraic in this field and integral with residues 120 and 345. The eight evaluated Q(hᵢ) are all units; their full residue lists are printed. No arbitrary numerical gap to a late unknown was divided out.

Let the eight cardinal columns from that same minor have models pᵢ. The original grade-six products Q(H) times these columns give **actual** R₂,ᵢ=μ₂(Qpᵢ)/Q(hᵢ) on all eight earlier sites. They use word profiles and ordinary multiplication, not a signed-square argument. On the two remaining sites we may now compare the paid F₃-square, of grade 2+3+3=8. After subtracting those eight known contributions, denote by mⱼ the residual readings of hʲ (0≤j≤2), by nⱼ the residual readings of hʲF₃ (0≤j≤1), and by S the residual F₃² reading. The latter model is the actual square L₃². Two sites with any signed or zero readings imply the polynomial Gram identity
```
(m₀m₂−m₁²) S − m₂ n₀² + 2m₁ n₀ n₁ − m₀ n₁² = 0.
```
This follows by substitution into the three-by-three Gram determinant of 1,h,F₃ at two sites. It does not divide by a remaining reading or by the two-site Gram minor. But the entire residual, assembled from already integral head and cardinal data, is 215 modulo 263 and 171 modulo 457 in **both** first-donor orders. Each place proves original nonzero independently. The auxiliary direct replay also reconstructs both late contributions as separate weights, whose residues happen to be units there; this extra division is not used in the primary contradiction.

## Reproduction

`python3 -Bu certify.py` (python-flint 0.9) uses the prior literal head constructor with the full cubic-field and local-rank checks, then computes the cardinal kernel, slope, eight original noncollision guards and the undivided Gram. `python3 -Bu direct.py` (stdlib) reconstructs every strict matrix row again, integrates the formal polynomials by repeated primitives and solves one simultaneous 9×9 system for the eight weighted cardinal coefficients and y. Comparing the two remaining *literal* F₃² values gives 170 vs 111 at 263, 164 vs 2 at 457, and the same normalized two nonzero Gram residuals. `python3 -Bu kernel.py` checks the small [portable modular receipts](../../lean/RKCert/ReviewedNative/SDIRK9ZeroBetaFifthOn.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` checks its public importer. Only finite arithmetic is asserted native.
