# Double height 4 at depth eight: two live quadratic ends, noncancelling central paths, and nonvertical ratios

Over any characteristic-zero field suppose an ordinary order-at-least-eight lower triangular tableau has a common nonzero diagonal g, at most ten stages, exact active depth eight and true forward double height **4**. Both [two-ended accelerated quadratics](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) are nonzero at their own third singleton, neither initial shift ratio is 1 or 2, and the two-edge read between the heads is nonzero. In particular the actual eight-hop scalar does not cancel at this placement. This does not exclude the central layout or alter the real stage interval **10–11**.

Label the fixed forward levels 0,…,8 and use their complements in the other orientation. Forward N=A−gI, C=diag(A1), initial z=1 and terminal r=bᵀ. Reverse these are Nᵀ, I−C, the unnormalized original b, and 1ᵀ. Every active eight-edge path traverses all nine labels; the endpoints and the edges between successive singleton levels are individually live. For either ratio s set k=4s−(1+2s−s²)(2−s) and
```
H_s=2(3s−2)(C−g(1+s)I)N z−2k N²z,
φ_s(y)=(s−1)²(s−2)y²−2gs(2s−1)(s−2)y+2g²s²(s−1).
```
The H's start at fixed label ≥3 in their own directions. The continuous input profile is φ_s, with opposite profile φ_s(1−y) in a two-ended read. Let W(w)=8! H_vᵀ w H_u, writing operator slots in input-to-output order; C below uses the input orientation's clock. These scalar values are determined by ordinary order up to three slots; W(NNN)=0 because the two heads are supported in forward labels ≥3 and ≤5. For the one-sided five-slot experiment put J_s(w)=8! r w H_s; all such word readings are similarly paid through grade 2+5=7.

## Both heads survive the third singleton

If H_s vanished at label 3, it would start at ≥4. In five slots beginning there, mark selected singleton labels 5,6,7 at slots 1,2,3 by C−c_j I and use N elsewhere. Each such word ends at ≥9 and hence is zero, including no marks. Set L(g,s)=J_s(NNNNN), D₁=J_s(INNNN), and let U_i denote J_s with C in position i and all other slots strict. For (i,j)=(1,2) and (2,3) let J_ΔΔ denote double substitutions in those slots. The one-mark and two-mark zeros give
```
L=0,    K_ij=D₁² J_CC − D₁(U_i J_IC + U_j J_CI) + U_i U_j J_II=0.
```
This homogeneous consequence holds even if D₁=0. In ℤ[g,s], L and both K have bidegrees (7,3), (17,9), (17,9). The two full s-resultants have g-degree 90 and complete rational gcd g¹⁸, up to a nonzero rational scalar. A genuine finite s annihilates both resultants even if their specialized leading coefficients or the whole specialized inputs vanish: the padded Sylvester matrices kill the nonzero homogeneous monomial vector at (s,1). Since g≠0, neither actual H can vanish at its third singleton.

## The two central paths cannot cancel

Write v₃=(H_u)₃, w₅=(H_v)₅ in forward labels and
```
S=Σ_{i at label 4} N_{5i} N_{i3},       D=W(INN)=8! w₅ S v₃ .
```
Only the physical two-hop paths from 3 through 4 to 5 can contribute, including the possibility of zero individual taps. The preceding argument gives w₅v₃≠0. If D vanished, S would vanish. The two one-sided five-hop reads L(g,u) and L(g,v) would then both be zero: each is the product of S, its third-head value, three singleton consecutive taps, its terminal coordinate and 8!. No relationship between raw forward and signed weights is assumed.

Let M=W(NNN), E=W(INN). In the original ℤ[g,u,v] construct, for each F=M,E,
```
I_F(g,u)=Res_v(F(g,u,v),L(g,v)),       T_F(g)=Res_u(L(g,u),I_F(g,u)).
```
The inner elimination is at full v-degree 3 against 3; its actual (g,u)-bidegrees are (34,6),(31,9). The outer eliminations use the actual polynomials, and yield degrees 138,150 in g. The strict original gcd is g²⁴ up to a nonzero rational scalar. A physical pair causing cancellation would annihilate the two inner and then outer padded resultants by the finite-root argument above, contradicting strictness. Thus S and D are both nonzero. Since the top singleton has a nonzero original terminal weight and the other consecutive singleton taps are nonzero, the true bᵀN⁸1 is nonzero. No order-nine scalar reading was prescribed. For later work both genuine singleton clocks c₃=W(CNN)/D and c₅=W(NNC)/D now have an earned nonzero slope throughout this chart. In particular neither det B nor either individual central edge is asserted nonzero by this proof.

## Exclude ratio 1 or 2 at either end

Call the proposed vertical ratio v and use the opposite ratio u on the input side of W. Put q=2g,τ=2 for v=1 and q=g,τ=1 for v=2. In the v orientation (y−q)φ_v=τ(J−gI)φ_v, where J integrates from zero. Hence (C−qI)H_v−τNH_v is a physical zero-profile feature of grade three vanishing at the first two coordinates. Those coordinates detect the whole 2-dimensional zero-profile space by the [forward](../sdirk-eight-saturated-first-two-heights/README.md) or [signed](../sdirk-eight-saturated-signed-reverse-heights/README.md) pivot. This proves the actual vector equality, with no division by a signed b. Its third coordinate and the already live third head imply that the third physical clock is q, one of the three earlier clocks g,g(1+v),g(1+2v). This is an original-field collision, not a repeated residue.

The row obtained from two strict steps on the opposite H_u is supported on v-labels ≤3. All four of those clocks are roots of the same cubic P(y)=(y−g)(y−g(1+v))(y−g(1+2v)). Its true reading against P(C)z must vanish; call this scalar Z. Its exact integral is 8! times the pairing of P(y) with the reflected (J−gI)²φ_u. The grade is 4+3=7.

One more independent polynomial comes from the [one-sided rank-one cuts](../sdirk-eight-depth-eight-double-three-five-finite-diagonals/README.md). In the u orientation consider the singleton marks a,c,d at labels 3,6,7, with true clocks a, c=1−g(1+2v), d=1−g(1+v). Mark a at slot 0 on the forward input, c,d at slots 2,3 counting from the same input on the terminal side. The two sides meet at the true singleton label 5 after two input slots. Thus the raw covariance a|cd vanishes: the left partial columns are supported ≥5 even if the first mark is used, and the terminal partial rows are supported ≤5 even if both later marks are used. Use the true homogeneous pair (W(CNN),D)=D(a,1) in its first mark. Denote the resulting scalar by Q. Multiplication by D need not be cancelled. Both possible orientations satisfy these same literal rank and support conditions.

For v=1,2 the bidegrees in (g,u) are respectively (6,3)/(7,3) for M, (17,9)/(18,9) for Q, and (7,3) for Z on both faces. A true finite u forces both original u-resultants of (M,Q) and (M,Z) to vanish. They have g-degrees 84,34 and 93,34. Their complete respective rational gcds are g⁷ and g¹⁰ up to nonzero rational constants. Strict g≠0 excludes all four vertical faces without any division by an original weight, a central eigenvalue difference or an output-side norm.

## Independent replays

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu kernel.py` and separately `python3 -Bu direct.py`. The first computes all eight univariate integer resultants and rational gcds from the original raw marked and unmarked word polynomials. The literal route rebuilds the scalar words from rooted factorials; substitutes 115,190,106,118 consecutive original integer diagonals on the four cases; checks all eliminated degrees; and recovers both full coefficient strings each time. For the nested norms the inner ratios are independently interpolated from ten values (degree ≤9). The g-degree bounds 114,189,105,117 follow by iterating the Sylvester determinant bound: for the nested case the inner g-degree is ≤3·7+3·7=42, so the outer degree is ≤9·7+3·42=189. No physical solution is claimed to reduce to any of these values. Each checked primitive pair divided by its proved g-power retains full degree and is coprime modulo 1013; `kernel.py` compares these directly to the [public stock module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightMiddleGuards.lean). Run `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` to compile it and a separate public consumer. The stock identities check arithmetic, not a native HasOrder graph theorem.
