# With a third singleton and zero ordinary parameter, both fourth stages are clean

Let a strict SDIRK tableau over a characteristic-zero field have ordinary order at least nine, width at most thirteen and exact active depth seven. Suppose the ordinary cubic pure space has dimension two, its interior singleton is at incoming height three, and the first-pair parameter is β=0. **Both actual stages of incoming height four have zero ordinary quadratic defect.** This includes the case where a clean fourth has shifted clock zero. The only remaining possible non-source dirty stage is one of the two fifths. Nothing here rules out that case or the all-clean-after-source case; the real 13–14 question is unchanged.

Write N=A/γ−I, h=N1, Fⱼ=Nʲ1, Rⱼ=bᵀNʲ, d=(I+N)(1+h)−(1+h)²/2 and B=diag(b). Write Lⱼ(X) for the scalar model of Fⱼ, μⱼ the shifted scalar functional of Rⱼ, and λ=μ₇(1)≠0. In particular 2L₂=X²−2X−1, 6L₃=X³−6X²+3X+4. The [height profile](../sdirk-nine-width-thirteen-seven-edge-profile/README.md) gives 1/γ=7q+2 and c=3q at the singleton. Put I=7q when it denotes the reflected-shift sum. The [first-slack exclusion](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md) and [slack bound](../sdirk-nine-seven-edge-slack-and-support/README.md) leave ℓ=2 or 3. The former was already [proved directly for a dirty fourth](../sdirk-nine-seven-edge-second-slack-third-dirty-fourth-excluded/README.md). We prove the new all-on case ℓ=3, k′=4. The [third-singleton rank theorem](../sdirk-nine-seven-edge-third-singleton-opposite-rank/README.md) gives t′=2 and dim K₅=7. All weights below are individual readings unless explicitly summed.

## 1. Pin down the dirty support and the signed parameter

The first shifts u,v are the roots of X²−2X−1; d is 1/2 at the source and zero at both firsts. The two second shifts x,y are distinct. Both actual F₂ readings there are nonzero by the [two-donor argument](../sdirk-nine-seven-edge-double-second-to-third-feeds/README.md). β=0 says Hd=0, where H=diag(h). The genuine ordinary square d² lies in K₄, since it annihilates the full signed degree-four flag by rooted order, and K₄ is that annihilator. A basis of K₄ is d,Nd,HNd,N²d: on the source and firsts the first three have nonzero determinant uv(v−u)/8; the fourth vanishes there and equals F₂/2 at either second. At least one of these two clocks is nonzero, hence clean. On that second and the initial three pivots d²−d/2 vanishes; thus d²=d/2 everywhere. At any dirty row h=0, d=1/2 and F₂=d+L₂(0)=0. Therefore neither second can be dirty. Both differ from both first clocks, since their nonzero F₂ now equals L₂(h). The singleton and sink are clean since their shifts are 3q,7q≠0.

All dirty rows are individually silent: Bd lies in the one-dimensional annihilator of E₆, spanned by the signed commutator R′b; at the live sink its Bd entry is zero but its normalized R′b entry is −b_sink≠0. This is the [weight-independent argument](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md). Both sixths have reverse height one and live individual weights by signed D(1), so are clean. Only the source, one fourth, and one fifth can be dirty, at most one in each positive height because paired shifts differ. By the [all-on two-donor corollary](../sdirk-nine-seven-edge-double-second-to-third-feeds/README.md) both fourth R₃ entries are individually nonzero and both fourth F₄ entries are nonzero, each receiving the sole third. Each fifth R₂ is individually nonzero by the signed two-donor argument at reverse height two.

Suppose a fourth is dirty; denote its other fourth shift by a. R₃d=0 then gives R₃,source=−R₃,dirty≠0. R₃(d⊙F₃)=0 gives F₃,dirty=0, since F₃,source=0 and R₃ cannot see a fifth. The signed identities at an individually silent row of reflected shift l=I−h give
$$
 0=[(4+\beta')l-4\beta']R_{2,i}-3\beta'R_{3,i}.
$$
Indeed d′=R₂−L₂(l)b, l d′=β′Md′ and 4Md′=3(R₃−L₃(l)b)−(l−4)d′, with M=Nᵀ. These are the true signed rank-two word identities, not signed pointwise squares. If a fifth were also dirty, its reflected shift l=I, zero weight, R₂≠0 and R₃=0 would force (4−I)β′=4I, so β′≠0. The same equation at the silent source contradicts its nonzero R₃. Hence only the fourth and source are dirty. R₂(d⊙F₄)=0 now gives R₂,dirty=0 since F₄,dirty≠0; R₂d=0 gives R₂,source=0. The displayed signed equation at the source forces β′=0.

For G=F₃−L₃(h), the ordinary rooted pairing gives BG∈K′₃: K₅ has dimension seven, E₅ has dimension eleven (four independent scalar probes modulo K₅ and K′₃ of dimension two annihilates it), and every pure cubic times E₅ is paid. The signed basis is d′,Md′ by the [actual two-pivot transport](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md). At the source b=d′=0 but 4Md′=3R₃≠0, so BG is a multiple of d′ alone. Further l d′=0 since β′=0. At any h≠I, therefore, bG=0 and R₂=L₂(I−h)b. In particular **a nonzero R₂ there requires G=0**, even though weights on the other rows can vanish.

## 2. At least two of x,y,c must have a nonzero R₂ reading

The first R₂ entries vanish: I≠u,v and L₃(u)=−2u/3, L₃(v)=−2v/3 are nonzero, whereas F₃ is zero there. At a second, nonzero R₂ requires membership in the roots of the monic quartic M₄(X)=(X−I)·6L₃(X). At c a nonzero R₂ requires F₃,c=L₃(c), since c≠I.

In the paid R₃F₃ moments only c and a can contribute. Thus the polynomial weighted by F₃ that vanishes at c,a gives
$$
 a=\frac{\mu_3(X(X-c)L_3)}{\mu_3((X-c)L_3)} .
$$
The original denominator and a−c are units in K=ℚ(q). If at most one of the three actual readings at x,y,c is nonzero, choose its shift h* if it exists (otherwise choose c). It belongs to the roots of M₄ or equals c. All possible nonzero R₂ entries now lie at a,h* and the two fifths. Therefore the matrix with entries μ₂((X−a)(X−h*)Xⁱ⁺ʲ) for i,j=0,1,2 has rank at most two: after the two factors, only two genuine individual readings can survive. This is valid even when clocks coincide. Its determinant H(h*) must vanish, but H(c)≠0 and gcd(H,M₄)=1 in K[X]. The checker computes these from the original normalized moments; this part agrees with the earlier fixed-second packet but does not assume that a second equals 2q.

## 3. A new relation rules out both ways two anchors could survive

Put U(X)=(X²−2X−1)(X−x)(X−y) and V=μ₃(XL₃)−aμ₃(L₃). Since only c and a contribute to R₃F₃, V=(c−a)R₃,c F₃,c. The true R₄ source entry is zero by R₄d=0, since every other row in its support is clean. Hence μ₄(U)=R₄,c U(c) and R₄,c F₃,c=λ. On R₃ the two clock-zero readings cancel exactly on the scalar (X−a)U; first, second and fourth partner terms vanish. Consequently μ₃((X−a)U)=(c−a)R₃,c U(c). Multiplying these two scalar formulas by the appropriate F₃,c readings yields the undivided calibration
$$
 C(x,y)\coloneqq \lambda\mu_3((X-a)U)-V\mu_4(U)=0 .
$$
Only the already-live F₃,c is cancelled. In particular this holds at c=x or y, where U(c)=0 and need not be inverted; it holds also when a equals an early clock. When the c reading of R₂ is nonzero the additional genuine relation is
$$
 P(x,y)\coloneqq\lambda U(c)-L_3(c)\mu_4(U)=0 .
$$

Both equations are separately affine in each of x,y, with coefficients in K, including when a leading slope vanishes. Set C=A(x)+B(x)y and P=D(x)+E(x)y. There are exactly two possibilities from Step 2, up to swapping x,y:

* If both seconds have nonzero R₂ then M₄(x)=M₄(y)=0. Writing M₄(Y)=ΣmⱼYʲ, the polynomial J(x)=Σmⱼ(−A(x))ʲB(x)⁴⁻ʲ then vanishes. This uses −A=By, not division by B. If A=B=0, the vanishing is still necessary; if B=0≠A, the original equation already fails. The original computation finds deg J=4 and gcd(M₄,J)=1.
* If one second and c have nonzero R₂ then M₄(x)=0 and C=P=0, so Z(x)=A(x)E(x)−B(x)D(x)=0. This is necessary with either or both leading coefficients zero. The original computation finds deg Z=2 and gcd(M₄,Z)=1.

Both alternatives are impossible over every extension of the characteristic-zero diagonal field, without case-dependent divisions or assuming a second differs from c. This proves the fourth cannot be dirty. No result about a dirty fifth when the fourths are clean has been used.

## Verification

`python3 -Bu certify.py` computes all three original polynomial gcds over K and the exact unit guards (python-flint 0.9). `python3 -Bu direct.py` independently integrates the shifted primitive using Python integers and two different completely split places, (193,143) and (263,108). It directly augments eleven individual R₃/R₄ readings by the original moments: all sixteen ordered exceptional second pairs fail, as do the four singleton-active companions at either place. It includes separately synthesized collision-safe identity controls with c=x or y; they are not asserted to be tableaux. `python3 -Bu kernel.py` regenerates the six finite Bézout and two endpoint receipts at 191 and 233. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the portable module and its public importer. The physical implication and original-field identities above are written/exact-arithmetic proofs, not a complete native HasOrder theorem.
