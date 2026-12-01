# Two entire long prefix measures from one live read

For a characteristic-zero, lower triangular tableau of ordinary order ≥8, common nonzero diagonal g, width ≤10 and exact active depth eight, assume the sole true forward doubled height is 1, 6 or 7. Both opposite-end scalar rows supported on six and seven long sites have their one missing ordinary numerator coefficient **uniquely calibrated in the original field**, including every clock collision and a zero individual original weight or prefactor. This is a linear conclusion, not any new square or complete tableau exclusion. For forward 1 the long operator is the unnormalized signed reverse; for forward 6/7 it is ordinary. The [genuine orientations](../sdirk-eight-depth-eight-double-first-nonzero-second/README.md) need not be isomorphic to true reversed height labels at every stage.

Let M,Y,z be the strict long operator, long clock and long start (ones or actual original weights). Write h=(Y−gI)/g, n=M/g; then nz=hz, the ordinary row sum or the true signed D₁ law. The first long clocks are y₀=g,y₁=g(1+v),y₂=g(1+2v),r=A,s=B,t=1−g(1+3x/2),l=1−g(1+x). Here v≠0 and x is the true short second shift. Put k(X)=∏₀²(X−yᵢ), η=1+2v−v², κ=4v−η(2−v), and normalize the true long quadratic defect by g²/2, calling its vector d. Its direct formula is d=(1+2h−h²)z+2n²z; in the signed orientation it is a vector, not an entrywise quotient by z.

## Global vector identity on both orientations

The [true grade-two delayed input](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md) is H=2(3v−2)(Y−y₁I)Mz−2κM²z. It starts at long height 3. Define the integral quadratic
```
f(X)=κ[g²+2g(X−g)−(X−g)²]+2(3v−2)(X−g)(X−y₁).
```
Substitution of Mz=(Y−gI)z gives exactly **f(Y)z−H=κg² d** at all physical stages, including a zero weight. At the first three sites f takes values g² times κ,κη,κ(1+4v−4v²)+4v²(3v−2). Neither κ nor η has been divided out here.

Let W be the [true short grade-three column delayed to short height 4](../sdirk-eight-depth-eight-long-ordinary-finite-diagonals/README.md), and write R=8! W* M. Its support ends at long height 3, so R_H=RH is a single-coordinate product R_r H_r. The ordinary scaled kernels Q₀=R k(Y)z and R_H are exactly the earlier [two-map reads](../sdirk-eight-depth-eight-two-live-clock-maps/README.md); in particular Q₀=R_r z_r k(r), R_H=gB_d≠0, A_d=3B_d, and g² divides Q₀ in the original integer polynomial ring. Only R_H is a required physical pivot.

For j=6,7 put p_j=8! (N³ z_short)*, 8! (N² z_short)*, respectively, and μ_j(P)=p_j P(Y)z. Here N is the true opposite short strict operator. Both rows have support through long labels j−1: their strict height advances start them at short height ≥3 and ≥2. Their known scalar moments stop at polynomial degrees j−2 (grade 3+4 or 2+5). Define q=A_d, a=A_n, b=3B_n, so r=a/q and s=b/q with q≠0. Use the monic physical j-site product D_j with all multiplicities; D_h=q²D_j. Its actual ordinary scalar numerator is A_j(X)=∑_i p_j(i)z_i D_h(X)/(X−y_i). Let A_j⁰ be its polynomial part obtained using only μ_j(1),…,μ_j(X^(j−2)) in the Laurent series of A_j/D_h. Thus A_j−A_j⁰ is the single constant m_j=q²μ_j(X^(j−1)); the notation for this moment does not presume ordinary order independently pays it.

Let V_j=∏(X−y_i) over additional late labels i=5,…,j−1; put P_h=(qX−b)V_j. Then D_h=k(X)(qX−a)P_h and, for the actual designated r, A_j(r)=p_j(r)z_r q k(r)P_h(r). This equality also holds at repeats, when the relevant polynomial product vanishes. Since κg²d is zero-profile, p_j P_h(Y)d=0 (grades 3+2+2, or 2+2+3). H is zero at the first three, and P_h kills every other late label. Hence μ_j(fP_h)=p_j(r)H_r P_h(r). Multiplying rather than dividing these equalities gives
```
R_H A_j(r) = q Q₀ μ_j(fP_h).
```
This is not a comparison of raw weights through a clock coincidence. Horner division by the *designated* factor qX−a yields A_j⁰(r)=q μ_j(kP_h−qX^(j−1)); the displayed difference has degree ≤j−2. Consequently the actual missing homogeneous coefficient has the polynomial representative
```
m_j=3(Q₀/g) μ_j(fP_h)−q μ_j(kP_h−qX^(j−1)).
```
There is no physical clock-gap, weight, deficit, or map denominator in this final polynomial. In particular it remains valid if the other late clocks hit r, if k(r)=0, or if z_r=0. Its tridegrees in (g,v,x) are (28,14,3),(28,14,4) for j=6,7, with 1552 and 1925 nonzero rational monomials.

With Python-FLINT 0.9.0 run `python3 -Bu prefix.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py`. The second computation builds all paid reads from literal rooted words on all six public D42(3,v) factors modulo 1009. As a separate derivation there, it reconstructs the first five-site measure, then solves the two free masses from the equality of paired defect numerators on the five common sites; every coefficient and each nonzero numerical calibration slope is checked. Those optional numerical pivots are *not* assumptions in the original theorem. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` checks the [portable twelve residue products](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightLongPrefixMasses.lean) and public consumer, not a native formalization of the physical support.
