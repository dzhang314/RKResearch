# One original quintuple square across every collision and zero mass

For a strict common nonzero diagonal g over a characteristic-zero field, ordinary order ≥8, width ≤10 and exact active depth eight, suppose the true forward doubled height is 1, 6 or 7 and every original quadratic defect is nonzero. In the [true bilateral clock parameters](../sdirk-eight-depth-eight-long-prefix-mass-calibration/README.md) a **single explicit primitive polynomial F(g,v,x) of tridegree (80,49,8)** vanishes. This includes true coincident fourth/fifth long clocks and does not presume nonzero weights for the five-site observation. It is a necessary constraint, not exclusion of the entire D42 chart, of all-dirty methods, or of width ten.

## Square and two literal late sites

Use the same data and integral quadratic f as in the [prefix mass calibration](../sdirk-eight-depth-eight-long-prefix-mass-calibration/README.md). The long normalized defect vector d is actual, not derived from a signed square. The [all-dirty simple complete intersection](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md) implies every individual original b is nonzero (the order-eight [field clock theorem](../sdirk-eight-all-dirty-clock-census/README.md) records this). Thus divide individual signed d by its own z only where the signed interpretation requires this. Write d_i^*=κg²d_i/z_i. For the true opposite short grade-three row p=8!W*, supported through long level 4, use weights w_i=p_i z_i and write μ(P)=∑w_iP(y_i). In ordinary-long orientation, the genuine quadratic defect and its square give ∑w_i d_i^* y_i^j=0 for j≤2 and ∑w_i(d_i^*)²=0. For signed-long (forward double 1), Bδ is nonzero because every b and δ_i is nonzero. The genuine saturated transport Bδ=αd′, α≠0, gives Bδ²/α² in the signed degree-four zero-profile space; see [the signed square proof for precisely this long orientation](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md#the-two-large-factors-five-actual-singleton-stages). It yields the same square pairing. Merely squaring arbitrary signed moment vectors would not justify this step.

Let k(X)=(X−y₀)(X−y₁)(X−y₂), r=A and s=B. The global identity f(Y)z−H=κg²d gives d_i^*=f(y_i) at the first three labels. Put u_i=d_i^*−f(y_i). It is supported on the two actual labels r,s, and
```
∑w_i u_i²=μ(f²),       ∑w_i u_i P(y_i)=−μ(f P)  (deg P≤2).
```
The quantities
```
m_r=μ(k(Y)(Y−s)),  m_s=μ(k(Y)(Y−r)),
e_s=μ(f(Y)(Y−s)),  e_r=μ(f(Y)(Y−r))
```
therefore equal w_r k(r)(r−s), w_s k(s)(s−r), −w_r u_r(r−s), −w_s u_s(s−r) respectively. They can be zero. Direct multiplication of the square identity gives the generally unshortened polynomial
```
(r−s)μ(f²)m_r m_s−k(r)m_s e_s²+k(s)m_r e_r²=0.
```

## Why the divided expression is valid even when the actual clocks coincide

Let k[r,s] be the polynomial divided difference of the monic cubic k; it takes value k′(r) at r=s. Using m_s=m_r−(r−s)μ(k), e_r=e_s−(r−s)μ(f) and the identity k(r)−k(s)=(r−s)k[r,s], the full left-hand side is identically (r−s) times
```
μ(f²)m_r m_s−k[r,s]m_s e_s²+k(s)μ(k)e_s²−k(s)m_r μ(f)(e_r+e_s).
```
For distinct r,s this vanishes. If the true r=s, the actual five-site support gives *both* m_r=m_s=0, and the two literal linear defect readings give e_s=e_r=0, independent of the split masses or split defect values. Thus the displayed divided expression also vanishes there; it was not inferred by canceling r−s on a repeated root. When a weight or a difference from an early site is zero, the same undivided stage equalities apply.

In q=A_d=3B_d, a=A_n and b=3B_n write r=a/q, s=b/q and multiply the divided expression by q⁵. The quartic moment reads have no other clock denominator. In particular q²k[r,s]=a²+ab+b²+q(a+b)[X²]k+q²[X]k. The exact result in Z[g,v,x] is **534362651099136 g⁶ F**, where F is primitive with 31,239 monomials and coefficient-stream SHA-256 `0cab3c20c47759a7f745aecff010f0f85f2304b5abdd0349d72b7de8f1936b3e`. q is truly nonzero by the [original two-map proof](../sdirk-eight-depth-eight-two-live-clock-maps/README.md); only strict g and integer content are removed from the cleared divided form. No extra factor involving κ, v, a clock collision, a mass or a derivative was canceled.

Run `python3 -Bu certify.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py` with Python-FLINT 0.9.0. The complete original polynomial and the undivided-to-divided identity are reconstructed exactly. Independent literal first-five-stage row solves recover the original square residual on each of the six complete D42(3,v) residue factors; the full F evaluation agrees up to its independently measured nonzero factor on each. The rational fixtures also include a real repeated clock with different individual defects and each zero-mass case. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [six finite comparison identities](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightDirtyLongFiveSquare.lean) and a public consumer. Neither the integer elimination nor the physical reduction is being called a native tableau no-go.
