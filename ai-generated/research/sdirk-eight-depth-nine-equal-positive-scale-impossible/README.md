# Equal ratios and defect scale +1 cannot occur at all-dirty depth nine

Assume ordinary order ≥8 over a characteristic-zero field, at most ten lower triangular stages, common g≠0, exact active depth nine, every individual quadratic defect nonzero and the two true initial normalized ratios equal to u. Let λ be the original defect divided by the normalized signed-reverse defect on the **same** stage as in the [equal-ratio calibration](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md). Then **λ cannot equal +1**. This is not an exclusion of all positive λ in an ordered field. The proof on the regular component below has no remaining exceptional diagonal, repeated-root or prefix-rank clause. The [separate complete (7,6) no-go](../sdirk-eight-depth-nine-equal-lost-impossible/README.md) supplies the other component; it is not reproved by assuming an invertible 3-by-4 clock calibration. The unrestricted real width interval remains 10–11.

## Six literal early and late stages force two different midpoint residuals

Scale z=2δ/g² and use the centered **physical** clock t=c−1/2. The [original simple complete intersection](../clock-localized-tail/tied-stage-floor/SIMPLE-LEGENDRE-COMPLETE-INTERSECTION-AND-WEIGHTS.md) gives ten distinct physical pairs; over an algebraic closure these are all its points, and their Jacobians are nonzero. Rescale the two defining equations by nonzero constants if needed and write
```
U=L₄(t)−z[A₂(t)+Bz],       V=L₃(t)−z[D₃(t)+F₁(t)z].
```
The traces L₄,L₃ are even and odd respectively, L₄(0)≠0, B≠0, and the other polynomial degrees are at most their subscripts. In particular every clock has at most two possible residuals. The two first-three clock progressions are local reflections and the respective normalized first-three defects are the same 1,β,τ because the ratios are equal. With λ=1 this makes the six actual physical pairs in the first and last three stages closed under (t,z)↦(−t,z). They are six different **pairs**, even if one clock were reused. The physical scaling law holds with each original individual weight proved nonzero by the complete intersection. No symmetry for the entire tableau is assumed.

The quartic fit A₂ is even: in the [two three-point interpolation identities](../sdirk-eight-depth-nine-equal-lost-eight-candidates/README.md) the odd part of P−BD vanishes at λ=1, independently of the odd slope and of its possible loss. Equivalently the unique degree-≤2 polynomial A₂ fitted on each side agrees with its reflection. For V the even part divided by z is H=e₀+e₂t²+f₀z, up to a harmless overall sign. It vanishes at these six distinct pairs because z≠0 and each reflected pair also solves V.

If f₀=0 and H≠0, at most two different clocks could solve H, hence at most four pairs through U. If f₀≠0, H=0 describes a graph z=q(t) of degree at most two. Its six distinct graph pairs have six distinct clocks. The polynomial U(t,q(t)) of degree ≤4 would vanish identically. Then V(t,q(t)), of degree ≤5, would also vanish identically. This would give the common nonconstant graph factor z−q(t) of U,V, contrary to their proved coprimality. Thus H=0 identically, and V is **odd in t** on the whole plane, not just on the early sample. This proof also covers a reducible quartic.

At t=0 the quadratic U(0,z) has nonzero leading and constant terms. Each of its roots forms a point on U and V because V(0,z)=0. A repeated root would have U_z(0,z)=0, and evenness of U also gives U_t(0,z)=0, contradicting the nonzero physical Jacobian at this common point. The two roots are therefore distinct and nonzero; both are actual stages because the entire intersection is exhausted. Exactly **two physical stages** have c=1/2, and their actual z's differ. None can be among the six initial/terminal stages: a midpoint at one such position and its corresponding reverse partner would have identical t=0 and identical z, contrary to distinct pairs.

## Actual clock symmetry does not require a 3-by-4 cofactor

Discard only the already excluded repeated D(g,u)=0 component. The equal-ratio remainder has total carrier factor of bidegree (28,24), possibly at further isolated cofactor losses. For the [three raw bilinears](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) in the two local height-3 **physical clocks** a,d, take twice the mixed K,T determinant coefficient minus the mixed B,T coefficient. Direct integer multiplication gives precisely
```
−1792 g² u³(u−1)²(u−2) D(g,u)·(a−d),
```
where D has the positive gcd normalization in `certify.py`. The genuine ratio avoids 0,1,2 by the [vertical exclusion](../sdirk-eight-depth-nine-no-vertical-ends/README.md); thus a=d. This conclusion did not use the Segre cofactor for 1 nor the earlier 2-by-2 unordered clock solve.

At these equal local clocks the bilinear scalar pairing and its reflection give B=Bᵀ, T=Tᵀ and K+Kᵀ=B: reflecting the middle clock multiplier c gives 1−c and interchanges the two local scalar polynomials. Put ρ=T₁₂/T₁₁=T₂₁/T₁₁; T₁₁≠0 by the [two live accelerators](../sdirk-eight-depth-nine-both-heads-live/README.md). The two [ordered scalar clock formulas](../sdirk-eight-depth-nine-first-ratios-algebraically-dependent/README.md) have individually nonzero physical slopes by the nonsingular two-site carrier. Adding them and using K₁₁=B₁₁/2 proves c₄+c₅=1 in forward labels 0,…,9. Their local height-4 accelerator ratios are the **same** ρ in both orientations. More explicitly, at its own fifth stage in either reading (c_local−a)H₄=ρ(NH)₄, from the single central edge. No middle clock separation enters. Consequently the four not-already-examined clocks form the two physical reflection pairs {a,1−a} and {c₄,1−c₄}. Exactly one of these pairs must be the two midpoints.

## A cubic nodal obstruction pays both possible midpoint placements

In each local direction now set X=c_local/g, n=N_local/g, with the signed strict matrix normalized only by each live coordinate's own b. Put z=2δ_local/g² (thus the actual original z also on the reverse by λ=1), β=1+2u−u², k=4u−β(2−u) and s=3u−2. Let T₀(X)=t₀+t₁X+t₂X² interpolate z through the local first three sites X=1,1+u,1+2u. The [original fourth-stage primitive](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md#the-paid-early-cubic-for-either-actual-fourth-clock) defines
```
D₁(X)=(X−1)/β−t₁/2−t₂[1+X+(X−1)/β]/3,
N₁(X)=JT₀(X)−T₀(X),    (Jf)(X)=∫₀ˣ f.
```
The actual accelerator after removing its common g² factor is H=k(T₀(X)−z). Indeed H=2s(X−1−u)(X−1)−2k n²1, while 2n²1=z−1−2(X−1)+(X−1)². The same true graded laws that yield A₁z=[1+(X−1)/β]z and the primitive for A₁X², where A₁=I+n, now give **at every stage**
```
nH=k[N₁(X)−zD₁(X)].
```
These are actual column identities on both sides; on the signed side they are the linear normalized signed laws, not a new signed square rule.

The cubic T₀D₁−N₁ has the three occupied first roots. It has *no others*: its leading coefficient is 2u³t₂/(3βk), where t₂=(u−2)(u−1)²/k is nonzero. This follows either by comparing the X³ coefficient or from the complete cleared identity in `certify.py`: writing T̄=h_dT₀, V=6βh_dD₁, U₁=6βh_dN₁, h_d=2u²k, one has
```
T̄V−h_dU₁=16u⁷(u−1)²(u−2)(X−1)(X−1−u)(X−1−2u).
```
Here g,u,β,k,u−1,u−2 are all nonzero on the actual chart. The presence of the full factorized equality is important; the argument does not treat a pole of D₁ as a regular fourth reading.

* If both midpoints are the two local fourth stages, each true preceding H is zero. At the common X=1/(2g) their distinct z both solve nH=0, so D₁=N₁=0 there. Then T₀D₁−N₁ vanishes, placing the midpoint at a forbidden one of the first three clocks.
* If the midpoints are the two local fifth stages, put A=a/g and X=1/(2g). Here X≠A: otherwise four stages would have that clock. The two distinct z at X obey the same (X−A)(T₀−z)=ρ(N₁−zD₁), by the genuine equal local ρ. Subtracting the two equations gives X−A=ρD₁, hence ρ≠0, *before* using it. The constant coefficients then give (X−A)T₀=ρN₁ and again T₀D₁−N₁=0. The same forbidden first-three conclusion follows.

This resolves the entire unit positive sign, including potentially singular center and fourth-row interpolation matrices. It makes no claim about the other sign or nonunit scales.

`python3 -Bu certify.py` checks the antisymmetric coefficient, the accelerated defect identity and the full original cubic in integer polynomial rings (python-flint 0.9.0). Separately `python3 -Bu direct.py` reconstructs the three-site interpolants at 22 integer ratios, integrates rational polynomials directly and evaluates the literal reflected rooted matrices at 198 nontrivial clock probes. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [public stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineEqualScaleOne.lean) and its consumer. Its cleared cubic grid has 20 by 5 exact integer sites, more than the separate degrees (at most 16 and 3) on either side. The complete intersection and physical-stage implications are source arguments.
