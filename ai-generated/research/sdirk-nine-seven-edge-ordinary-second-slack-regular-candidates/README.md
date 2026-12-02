# The regular second-slack sector has at most 18 real initial clock triples

Assume ordinary order ≥9, a nonzero common diagonal g, at most thirteen stages, exact active depth seven, and ordinary cubic pure rank two. In the [slack profile](../sdirk-nine-seven-edge-slack-and-support/README.md) assume ℓ=2, equivalently k′=5. By the [rank-two initial-height argument](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md), k≥3. Work in the same unit-diagonal ordinary coordinates h=c/g−1, N=A/g−I and d=(A/g)(c/g)−(c/g)²/2. Put T=1/g=7q+2; q lies in the original irreducible degree-eight field D of the cited packet.

Both first-height stages now lie on longest paths; let u,v be their shifts. They are distinct, nonzero and u+v=2. Write m=uv, β=1+m. The unique on-longest second and third have shifts t=2q and 3q. The other second-height vertex has shift z≠2q,3q (the two inequalities come from its respective height pairs in the opposite directions).

**If β≠0**, the off-second z satisfies one cubic over ℚ(q). Its primitive absolute norm is irreducible of degree 24 over ℚ; the original m is uniquely rational in q,z. Over the reals, exactly 20 algebraic embeddings of this cover have real z, and only 18 have the necessary m<1 for two distinct real first shifts. Thus there are at most eighteen possible real triples (g,z,uv) across this regular sector, or at most two chronological assignments of first-donor shifts per triple. The count is not of full tableaux and does not assert that any candidate extends to one. The eight counts in increasing q are 3,1,1,3,2,2,3,3. The case β=0, other slack starts and higher dependency depths are not covered. No width interval changes.

## Original two-site calibration

For any second-height row with shift h, set Y=(Nh)ᵢ (the h in Nh denotes the whole vector). The two first donors imply Y≠0 by the Vandermonde argument, and the two true cubic identities yield
```
[(5+m)h−4(1+m)]Y=2h(h²−2h+m),     dᵢ=p(h)+Y,   p(x)=(1+2x−x²)/2.
```
Since β≠0, d,Hd,H²d,N²d are a basis of the four-dimensional pure space (H=diag(h)), and the genuine ordinary square d² belongs there by pairing with the complete signed grade-four flag. The source and both first donors have d=p(h)≠0; d²−p(H)d vanishes there. At each second row this difference is dᵢY and N²d=Y/2. Thus both second defects are equal to a common δ. This proof depends on the true *ordinary* rooted square; it does not require that individual b are nonzero.

For the on-second set L=(5+m)t−4(1+m): if L vanished the undivided first equation would force m=2t−t² since t=2q≠0. Substituting that m into L yields an original polynomial coprime to D, so **the pole does not occur**. Then δ=p(t)+2t(t²−2t+m)/L. In particular t²−2t+m≠0 by Y≠0. Write e₀=L, e₁=(1+m)L, e₂=(1+2t−t²)L+4t(t²−2t+m); these are 2L times the true defects at the source, first pair, second pair respectively. Substitute δ−p(z) for the other feed in the undivided cubic and clear 2L. Exact division by the genuine factors (z−t)(1+m) gives
```
F(q,m,z)=A(q,z)m+B(q,z),
A=4q²z−16q²+2qz²−20qz+48q−4z²+24z−16,
B=20q²z−16q²+10qz²−68qz+48q−4z²+24z−32 .
```
These divisions use the actual distinct second-height shifts and β≠0. The original z-resultant of A,B is coprime to D as a q-polynomial; hence they cannot both vanish, and any physical point has A≠0 and m=−B/A. Nothing divided by a first-donor discriminant is part of the symmetric moment fit below.

## All six weighted readings, including singular matrices

The row r=bᵀN⁴ has potential support only on the same six physical sites as in the [first-slack elimination](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md): source, both first donors, both second donors and the on-longest third. The first donor clocks are now *unordered separate* u and v, not prescribed by q. Replace their two unknown actual readings rᵤ,rᵥ by S₀,S₁, where Sⱼ=rᵤuʲ+rᵥvʲ; then Sⱼ₊₂=2Sⱼ₊₁−mSⱼ. This is the exact identity of the two original roots, even when reducing modulo primes where they are not both rational.

The seven unknowns are w=(r₀,S₀,S₁,rₜ,r_z,r₃,V), with V=r₃·2L d₃. Form the same five scalar moment equations j=0,…,4, with μⱼ=(1/T)∫₀ᵀ(J−I)⁴(x−1)ʲ dx. Form the three true pure moments for j=0,1,2 with defects scaled uniformly by 2L:
```
e₀r₀·0ʲ+e₁Sⱼ+e₂(rₜtʲ+r_z zʲ)+V(3q)ʲ=0 .
```
Finally the genuine squared defect requires
```
V²+r₃(e₀²r₀+e₁²S₀+e₂²(rₜ+r_z))=0 .
```
No stage, individual original weight, r₃, or determinant is inverted in this implication. For each omission of one of the eight linear rows, let w# denote the seven column-replacement determinants. At any actual solution w#=det(M)w, **even if det(M)=0**. Therefore the homogeneous square evaluated at w# must vanish and, if det(M)=0, all w# must vanish.

## Exact original-field eliminations, not residue counting

All coefficients below are constructed directly over ℚ[q]/D. The first seven raw rows (omit the last pure row) yield a nonzero square H(m,z) of bidegree (10,8). Clearing A¹⁰ in H(−B/A,z) gives degree exactly 26 in z. Removing common factors with the physical guards below, each by full original gcd and exact division with multiplicity, leaves degree nine. The guards are A, m≠0 (first taps), β≠0, t²−2t+m≠0 (on-second feed), L≠0, z≠t, z≠3q, m≠1 (first donors distinct), and δ−p(z)≠0 (off-second feed). These are actual field constraints, not inferences from modular factors.

Next take gcds with the corresponding homogeneous squares for all eight one-row omissions. Already omitting the first scalar equation gives degree five; the other seven do not lower it. The augmented ordinary linear determinant is retained as a check, not counted as a new restriction. In that degree-five residue, the original first seven rows lose determinant rank on a quadratic gcd. The actual column-replacement numerator for r₃ is **coprime** to this quadratic over ℚ(q), so every point of the quadratic is inconsistent, even with extra unknowns in an extension field. Only now is that full factor removed: the remaining z-polynomial is cubic. No root is classified feasible just because a squared projection vanishes. The q-resultant of this cubic with D has degree 24, exactly one irreducible factor of multiplicity one; it is the polynomial in `candidate-data.json`. The archive retains both the cubic with exact rational q-coefficients and the primitive absolute norm, as well as A,B.

Using rational Sturm chains, the independent real computation isolates all eight real q values and exactly twenty real norm roots in disjoint 72-bit dyadic intervals. A real z root must correspond to at least one q root by the norm resultant (D and the cubic's leading coefficient are coprime); all q roots are real. Direct rational interval evaluation of the actual cubic excludes every wrong association. For each uniquely associated box the sign of A(A+B) is certified, equal to the sign of 1−m since A²>0. Two are negative, eighteen positive. This establishes the stated upper bound; it is not a floating-point feasibility test.

## Replays

* `python3 -Bu certify.py` (python-flint 0.9) reconstructs the original quotient calculations, the degree guards, determinant strata and cubic/norm. It verifies the checked-in exact data byte-for-byte. The deterministic `--emit` recreates the same JSON. Roughly one second.
* `python3 -Bu real.py` uses only standard-library integer Sturm, rational dyadic bisection and bound arithmetic; it verifies all real counts, matchings and signs. `python3 -Bu direct.py` independently evaluates literal formal primitive integrals, symmetric two-donor reads, actual augmented ranks and undivided squares for all prime-field z at two completely split diagnostic places (1039,1163). It confirms three regular residue partners at each and finds two inconsistent singular systems, not two possible lifts. This latter census is a control only; characteristic-zero completeness comes from the original polynomial construction above.
* The [portable finite receipt](../../lean/RKCert/ReviewedNative/SDIRK9SecondSlackRealCandidates.lean) independently certifies all twenty rational-rectangle donor signs and two specialized cubic root sets. `python3 -Bu kernel.py` checks its generated source. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and a separate public importer. These arithmetic checks are not a native proof of the whole RK reduction.
