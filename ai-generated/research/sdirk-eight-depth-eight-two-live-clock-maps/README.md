# Both true long-clock maps are live, and one signed reading calibrates the ordinary single-source mass

Over a characteristic-zero field, consider a strict common nonzero diagonal g, ordinary order ≥8, width ≤10 and actual depth eight, with sole forward double height 1, 6 or 7. Use the genuine double-first orientation (ordinary for 1, signed for 6/7) and its complementary long cover. In **all three layouts** the true long singletons at labels 3 and 4 have nonzero raw clock slopes. The calibrated short grade-three column W has nonzero singleton height-4 entry. No supposition about sign, distinctness of all clocks or detection by individual b is needed. For the narrower original double-1 **ordinary nine-clean** case this yields a single original mass read without a rank-loss exception, even at coincident physical clocks. This is not an exclusion of depth eight or of a diagonal.

Use the [original long covariances, orientations, and home-row formulas](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md). The true short height-2 shift is gx, with height-3 shift 3gx/2. The long normalized first shift is v, and the long singleton clocks at labels 0–4 are y₀=g,y₁=g(1+v),y₂=g(1+2v),A,B. H is the true long grade-two accelerator. The short U=(C−g(1+x)I)N²z and T=N³z both start at short height ≥3; the actual calibrated W=L U−S T starts at short height ≥4, with L=8! H* N²T and S=8! H* N²U. These letters are as in the earlier packet; scalar L here can differ from its primitive long-factor normalization by a known nonzero constant. Let M be the strict operator in the long orientation (the transpose of the short one). Write r=W* M and R_H=8! rH, R_Q=8! r ∏_{j=0}²(Y−y_j I)z_long. These are physical paid scalar reads, not raw output weight comparisons.

## The full original determinant

Using the homogeneous true bilinears 3|5, 4|6 with the long sites 5,6 represented by (2−g(2+3x),2) and (1−g(1+x),1), let (A_n,A_d), (B_n,B_d) be each raw map (negative constant, linear slope) after removing exactly one common factor g. Map entries have x-degree at most one. The exact integer identities in g,v,x are
```
A_d=3 B_d,        R_H=g B_d,       g² divides R_Q,
Res_x^(1,1)(A_d,A_n) = 258048 g³ v³ (v−1)² (v−2) L_prim D9.
```
Here L_prim and D9 are exactly the integral polynomials in the public [factor file](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/factors.json); the resultant has bidegree (19,12). Every factor on its right is genuinely nonzero on a physical tableau: g is strict, v nonzero by the live first long hop, [both vertical shifts 1 and 2 are excluded](../sdirk-eight-depth-eight-long-vertical-ends-impossible/README.md), [the long norm is live](../sdirk-eight-depth-eight-double-first-live-long-norm/README.md), and the [entire D9 stratum is impossible](../sdirk-eight-depth-eight-long-d9-impossible/README.md). If A_d vanished at the actual finite x, the original bilinear equation A_d A=A_n would force A_n=0, which would annihilate the fixed-degree determinant even at a specialized degree drop. Thus A_d,B_d,R_H are nonzero throughout the actual chart: A=A_n/A_d and B=B_n/B_d. Also r is supported in long labels ≤3 and H starts at label ≥3. Their nonzero read forces both entries there nonzero, and r at long3 comes solely from W on long4 (short4) through the consecutive edge. This conclusion is not a claim that these values are units at any arbitrary residue place.

## A single genuine scalar determines the remaining mass in the clean-source layout

Now specialize to forward double 1, with original δ=(g²/2)e₀ and b₀=0, using short height order in ordinary coordinates. There are nine nonsource stages; E is the monic product over the six nonsource sites through short height 5, and K₃ over the other three (short heights 6,7,8). D=E K₃ is the complete nonsource polynomial with all multiplicities. For the ordinary quadrature there is one scalar λ such that
```
A_q(t)=∑_i b_i D(t)/(t−c_i) = W_D(t)+λ,
W_D(t)=∫₀¹ [D(t)−D(z)]/(t−z) dz.
```
The difference is constant by the actual moments of degrees 0,…,7. For each nonsource label i, A_q(c_i)=b_i D′(c_i) **also on a repeated clock**, when both sides are zero. This statement uses individual weights, not their artificial identification.

Take i=short height 5=long3, with c_i=1−A. Let M₀ be the scalar action of H* on the product of (C−c_j I)1 over the **other five** of the early six. This costs grade 2+5=7. H* is supported through short height 5 and its source entry vanishes by pairing the true pure grade-two δ; so M₀=H_i E′(c_i), even when an early clock collides. The row r is supported only through long3; the three-factor long polynomial vanishes on the three earlier long sites, whose ordinary clocks are the roots of K₃. Its value at i has sign − in the reflected coordinates. Consequently
```
R_H = 8! r_i H_i,     R_Q = −8! r_i b_i K₃(c_i).
```
Multiplying and using D′(c_i)=E′(c_i)K₃(c_i) gives
```
R_H [W_D(c_i)+λ] + R_Q M₀ = 0.
```
No division by E′(c_i), K₃(c_i), b_i, H_i or a clock gap was used. The true nonzero R_H proved above uniquely calibrates λ in the original field. At repeated clocks this does not individually recover the split weights.

For denominator-aware use, write D_h=A_d B_d D and λ_h=A_d B_d λ. With D₇ the monic product of the seven sites except the two at 1−A,1−B, define W_drop=∫D₇(t)[B_d(t−1)+B_n]dt and M_B=B_d M₀. The latter is the integral of the reflected quadratic H profile times the original two-donor monic, the short height-2 and height-3 clock factors, and the cleared B factor. At i, W_Dh(c_i)=A_d W_drop because D_h contains the designated factor A_d(t−c_i). The previous identities then give the **polynomial representative**
```
λ_h = −A_d W_drop − 3 (R_Q/g) M_B.
```
There is no remaining physical denominator in g here, since g² divides R_Q as an original polynomial. This identity does not imply the physical slopes remain nonzero after reducing elsewhere.

## Independent replay

Run `python3 -Bu certify.py`, `python3 -Bu direct.py`, `python3 -Bu kernel.py` with python-flint 0.9.0; each takes under a second here. The first computes the entire integer determinant and the raw map/read identities. The second builds all true scalar masks as literal rooted factorial words at 22 separate nonzero g and 13 v values, each with two x probes: this covers original input/slope degrees and the determinant bound (21,12). It independently checks the actual nine-site mass identity against physically reconstructed data on all six D42(3,v) factors modulo 1009. At these specific places the full-degree short cubic and linear short gcd yield the unique x; R_H and both raw slopes are separately verified units on each degree 1,2,2,3,3,7 factor. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [stock Init source](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightLiveLongClockMaps.lean) and its public consumer. Its six Bézout units address those specific physical reductions; the source proof is not a native end-to-end order theorem.
