# Third singleton: all three late two-row carriers have full rank, and a dirty fourth is impossible

Consider a characteristic-zero ordinary order-nine strict SDIRK tableau with at most thirteen stages, exact active depth seven, ordinary cubic pure rank two, ℓ=2, k=3, and zero ordinary first-pair parameter β. The [rank and dispatch predecessors](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md) give signed cubic rank two and K₅ dimension seven on this surviving chart. Then both fourth stages have zero ordinary quadratic defect d; in particular the simultaneous dirty-fourth/dirty-fifth case is impossible. This is not an exclusion of the clean-fourth geometry, a ban on a **clean** clock of shift zero, or a new stage bound. The structural tap statements below do not require the dirty hypothesis.

Use genuine N=A/g−Id, h=N1, H=diag(h), Rⱼ=bᵀNʲ, Fⱼ=Nʲ1, M=Nᵀ, H′=I−H, I=7q=1/g−2 (a scalar when subtracting from a shift). On this profile the head is source, the first pair u,v=1±√2, the second pair t=2q,z with z off-longest, and the third singleton c=3q. The [ordinary head proof](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) gives u,v,t,z,c distinct, (R₄)_z,(R₄)_c,F₃,c all nonzero, and a source-corrected formula F₃,c=U(c)/sc with U=(X²−2X−1)(X−t)(X−z), sc=μ₄(U)/λ, λ=μ₇(1)≠0. The off-second z cannot feed c, as that would put z on a seven-edge path. The fourth, fifth and sixth levels are all actual two-stage distinct-shift pairs; original output weights need not all be live.

## Exact immediate fourth, fifth, and sixth carriers

For m=4 the [reflected one-mark identity](../sdirk-nine-seven-edge-one-mark-visibility/README.md) at i=m−1 holds since the true reversed slack bounds are ℓ′=7−k=4, k′=5. For m=2 the true signed cubic identity and D(1) give the same formula. For m=3 there is a separate rank justification; it is not an application of ℓ′≤3. The three reversed sink/height-one rows have distinct clocks and nonzero individual b: the sink is live, and the two height-one D(1) reads have a single live strict successor with a nonzero edge. Their reversed shifts differ and neither is zero. On these three rows b,H′b,H′²b are independent and M²b vanishes. At least one reverse-height-two row has nonzero M²b: in the seven-hop split R₂F₅=λ≠0 only a vertex of r=2,f=5 can contribute. These four chosen rows form a predecessor-closed set in the reversed graph, so the triangular Volterra commutator sends the detected four-dimensional E′₂ isomorphically to K′₄ there. This uses the [published bilateral ranks](../sdirk-nine-width-thirteen-bilateral-pure-ranks/README.md), no signed pointwise square. The pure [M,[M,H′]]Mb vanishes on all four indicated rows by its three strict hops; its formal profile is zero because the scalar [J,X]=−J² commutes with J. Hence it vanishes everywhere. Together with the signed D(1) and cubic 2M(H′²b)=M³b+H′M²b, this gives 3M H′M²b=M⁴b+2H′M³b.

In ordinary row orientation these three actual identities read
```
m·(R_{m−1}H)N = I R_m + (m−1)R_m H − R_{m+1},     m=4,3,2.
```
At m=4 apply the two row tests R₃N=R₄ and this marked identity on columns z,c. Only the two genuine fourth-stage rows r,s can contribute: no later row reaches a live output with three remaining edges, and among earlier rows the only potential strict entry into z is c→z in reversed matrix notation N[c,z], which is zero. There is no earlier contributor to c. Also R₅,z=R₅,c=0. If w_r,w_s denote their actual R₃ readings, then
```
[ w_r      w_s    ] [N[r,z] N[r,c]] = [R₄,z           R₄,c         ]
[ r w_r    s w_s  ] [N[s,z] N[s,c]]   [(I+3z)R₄,z/4  (I+3c)R₄,c/4] .
```
Its right determinant is 3(c−z)R₄,z R₄,c/4≠0. Therefore **both individual w and the literal 2×2 tap determinant are nonzero**, not merely a pooled longest-path sum. Both N[r,c],N[s,c] are nonzero because c is the sole preceding height-three row, hence both F₄ readings are nonzero. The c-column weighted mean is (I+3c)/4=4q: two distinct shifts with two nonzero individual contributions to that mean cannot include 4q. The symbol 4q is therefore a **nominal** fourth clock only in this placement.

The same literal 2×2 multiplication on columns r,s for m=3, with only the two fifth rows contributing and R₄,r=R₄,s=0, has right determinant 2(s−r)w_r w_s/3≠0. Thus R₂ is nonzero at both fifths and their two-by-two taps into r,s are nonsingular. For m=2 the same calculation on the two fifth columns has determinant equal to half their shift gap times their two nonzero R₂ readings. The sixth pair's R₁ readings and its tap determinant into the fifths are nonzero too. These rank arguments neither divide by a provisional row weight nor assume that every allowed individual tap is nonzero.

## Dirty placements and the signed scale

On this zero-β chart the [physical clean-support and squared-defect arguments](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) give Hd=0, Bd=0 and d²=d/2 with B=diag(b). The only possible dirty rows besides the original source are at heights four and five, at most one per pair and each at h=0 with d=1/2. Assume there is a dirty fourth at h=0; denote its **other** fourth shift by a. The true test R₃d=0 and the just-paid fourth readings give (R₃)_source=−(R₃)_dirty≠0; any extra fifth is beyond R₃. Likewise R₃(d⊙F₃)=0 gives F₃,dirty=0, since F₃,source=0.

If a fifth were also dirty, it is a silent reverse-height-two stage at h′=I. Recall the original [signed two-donor Vandermonde](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md#optional-real-tail-guard): its true Y=(M H′b)ᵢ≠0, d′ᵢ=Y and (Md′)ᵢ=(1−I/4)Y. Thus (4−I)β′=4I, β′≠0 (q≠0). But the [signed undivided cubic](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it) at the silent original source reads
```
0=((4+β′)I−4β′)(R₂)_source−3β′(R₃)_source .
```
Its first coefficient vanishes under this fifth condition, contradicting the source R₃. Thus no simultaneous pair exists.

Only the source and the fourth could now be dirty. The ordinary grade-eight product R₂(d⊙F₄)=0 has only the fourth contribution (F₄,source=0), and F₄,dirty≠0, so its original R₂ reading is zero. Then R₂d=0 gives (R₂)_source=0. The preceding undivided source cubic implies **β′=0**. Put G=F₃−L₃(h). The saturated [ordinary-to-signed cubic transport](../sdirk-nine-seven-edge-second-slack-sixth-singleton-excluded/transport.md) supplies BG=αd′+ηMd′ with d′=M²b−L₂(H′)b. At the source b=d′=0 while 4(Md′)_source=3(R₃)_source≠0 by the parameter-free signed cubic in the same predecessor. Thus η=0. Since H′d′=β′Md′=0, whenever hᵢ≠I and Gᵢ≠0 we have **bᵢ=(R₂)ᵢ=0**: first d′ᵢ=0, then bᵢ Gᵢ=0, then (R₂)ᵢ=L₂(I−hᵢ)bᵢ+d′ᵢ=0.

## Original two-anchor contradiction

On the two first donors G=−L₃(h) and L₃(h)≡−2h/3 mod h²−2h−1; I is not one of those roots. At t the original L₃(t) and I−t are also nonzero. Those three R₂ readings are therefore zero. At z the reading is zero unless z=I or L₃(z)=0. At c it is zero unless the actual F₃,c=L₃(c), equivalently
```
A(z)=(c²−2c−1)(c−t)(c−z)λ−μ₄(U)L₃(c)=0 .
```
The original linear A has A(I)≠0 and gcd(A,L₃)=1 in ℚ(q)[X]. Consequently **at most one of z,c can have a nonzero R₂ reading**. Here and below getting a unit at one scalar field place is not being used to exclude an arbitrary original clock: the complete polynomial gcd is checked in the original field.

The actual F₃ support in R₃, since the fourth at h=0 has F₃=0, is contained in c and its fourth partner a. Hence
```
0=μ₃((X−c)(X−a)L₃),    a=μ₃(X(X−c)L₃)/μ₃((X−c)L₃) .
```
The slope is an original unit; this interpolation assumes neither that a,c are distinct nor that either F₃ reading is nonzero. All possible R₂ readings now lie on the two fifth rows plus the fourth partner a and at most one earlier anchor h*. If z is not exceptional use h*=c; if z=I or L₃(z)=0 use h*=z (then c is silent for R₂). The original source, dirty fourth, and first two donors and t have all been accounted for individually. After multiplying by (X−a)(X−h*), only the two fifth rows can contribute. Their 3×3 Hankel matrix on the three scalar features 1,X,X² is a sum of at most two weighted rank-one matrices, even at arbitrary repeated clocks or zero weights. Its determinant must vanish:
```
H(h*)=det[ μ₂((X−a)(X−h*) X^(i+j)) ]_{i,j=0,1,2}=0 .
```
The largest grade is 2+2+4=8; no unpaid ninth-grade product is used. But the original cubic H has H(c)≠0, H(I)≠0 and gcd(H,L₃)=1. Thus no actual fourth can be dirty. Every unexamined fifth weight and clock was retained until the rank-two final bound; no division by any of them occurs.

## Exact arithmetic and controls

`python3 -Bu certify.py` (python-flint 0.9) works first in the irreducible degree-eight field ℚ[q]/D₈, computing the original anchor/units, both polynomials and both characteristic-zero gcds. As independent reduced data, at 191:q138 the slope/partner are 113/120, A=[126,34], H=[2,17,2,28] and A(I),H(c),H(I)=(118,51,72). At 233:q35 these are 144/43, A=[64,64], H=[167,67,51,38], and (133,74,118). All listed polynomials use ascending coefficients. `python3 -Bu direct.py` (stdlib) integrates literal primitives at both places, interpolates from independent weighted 3×3 determinants and checks two-polynomial Euclid, together with 54 two-tap carrier fixtures. Those fixtures control the algebraic identity, not order-nine existence. `python3 -Bu kernel.py` and `stock.py LEAN EMPTY_DIR` verify [ten finite Bézout/endpoint receipts](../../lean/RKCert/ReviewedNative/SDIRK9ThirdDirtyFourth.lean) with separate public import; the graph, actual rank and physical comparison are written proofs.
