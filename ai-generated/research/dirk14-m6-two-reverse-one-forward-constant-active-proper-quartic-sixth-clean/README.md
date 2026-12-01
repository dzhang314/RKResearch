# Original real DIRK14 M6: no sixth clean in the active proper quartic

**Exact scoped result.** For the original real ordinary lower triangular width-19 order-14 tableau with full E11, actual M6 double gain E7→E8, (k,z)=(2,1), nonzero numerical q pools, f5=3, constant forward factor, nonzero q coefficient of bw and active proper θ with fixed quartic Q, the first regular proper clean a cannot be sixth among the actual nonzero scalar forward sites. An earlier numeric-zero active head is allowed except where a prior independently proved gap is explicitly used. Together with the [preceding fifth-clean exclusion](../dirk14-m6-two-reverse-one-forward-constant-active-proper-quartic-fifth-clean/README.md) this requires at least five distinct earlier nonzero regular head labels, as well as the abnormal θ site. This does not exclude seventh or later timings or change the real interval.

The [actual proper-quartic geometry](../dirk14-m6-two-reverse-one-forward-constant-active-proper-multiclean-quartic-maximal/README.md) proves that θ is before the first physical proper clean a and all earlier unmasked raw θ rows have the same single nonzero amplitude, different from their formal Q(θ). Off θ all earlier actual heads have w=Q(c). Use Q=D/[(x−a)(x−θ)] after gauge. Keep the actual cubic-mask compensation and causal copying of earlier equal profiles through the tested rows, as in the [explicit forward gate](../dirk14-m6-two-reverse-one-forward-constant-active-proper-quartic-fourth-clean/README.md). No later anomaly or new whole E8/F8 model enters.

## 1. The true clean row isolates four regular taps

Assume the clean is sixth. Then there are exactly five earlier distinct nonzero scalar head profiles, one at θ and four regular at x₁,…,x₄. Their actual compensated taps into this first physical clean are α_j for the four regular, and δ is its diagonal. Here a repeated label of an earlier **head** can still be the physical clean, with its distinct zero-w profile. For any f of degree at most four use the true scalar input x(x−θ)f of degree at most six. For any l of degree at most one use the true pure input C(C−θ)w l(c) in F6 from wP₃. Both kill the entire earlier anomalous block at θ and all earlier raw zero-clock rows, regardless of their weights or amplitudes. They also vanish on the masked scalar/head profiles after compensation. Their advanced pure errors vanish at the clean by original F7. Thus

    Σ_j α_j x_j(x_j−θ) f(x_j)
       = J[x(x−θ) f](a)−δ a(a−θ) f(a),

    Σ_j α_j x_j(x_j−θ) Q(x_j) l(x_j)=0.

Write K₄ for the monic hull of these four regular labels. Vandermonde gives the exact pure signed row shape
α_j x_j(x_j−θ) Q(x_j)=B₁(x_j)/K₄′(x_j) for deg B₁≤1. This uses no sign of any individual tap. Put P_a=(x−θ)Q=D/(x−a) and T_a=J[xP_a]. Using f=Q and l=1 fixes δ a(a−θ)=T_a(a)/Q(a); all factors in the literal denominator are nonzero. Define

    L(f)=J[x(x−θ) f](a)−T_a(a) f(a)/Q(a).

It kills Q. Its weights on the four simple fixed roots b of Q (for all deg f≤4) are ℓ_b=d_b/Q′(b), with the exact fixed polynomial primitive values

    d_b=J[xP_a/(x−b)](a)−T_a(a)/(a−b).

The replay verifies every required d_b is nonzero, and constructs the fixed polynomial U of degree at most three satisfying U(b)=−1/d_b. The true scalar row expresses L also on the four regular head labels with weights B₁/(Q K₄′). Leading simple interpolation on the disjoint eight roots of K₄Q for the polynomial B₁ f, whose degree is at most five, gives

    K₄(b)=U(b)B₁(b)   for all four fixed b,
    K₄=c Q+U(A+B x)    identically.

Only the genuine scalar/pure grade-six rows at the clean have been used. In particular, for **any three of its four earlier regular labels**, the three columns Q,U,xU have zero determinant. This condition does not require ruling out an active numeric zero anywhere.

## 2. Later θ: the fixed determinant at the actual first three heads

If θ is fourth or fifth, the actual first three nonzero heads u,v,z are all regular. Their exact ratio equations are F₁=F₂=0 from §3 of the fifth-clean packet (with r=v/u and z=g u/H). The three-column determinant just proved vanishes on these literal u,v,z. Multiply its third row by H⁴ to obtain a polynomial E(r,u). Its r degree is at most twelve (the second and third row bounds are four and eight), and its u degree is at most nine: in the monomial expansion any duplicate monomial degree in the three columns gives zero determinant, and three distinct powers can be at most 4,3,2. These are valid maximal padded bounds without assuming exact degree at each specialization.

The supplied [later-θ arithmetic](late_theta.py) forms the padded Res_u(F₁,E) of degree bound 4·12+9·5=93 in r. It independently computes that same polynomial from direct padded (4,9) determinant evaluations by Newton interpolation and compares every coefficient and an extra sample. For R₀, it uses exactly the proven integer-guard removal for Res_u(F₁,F₂) in the fifth-clean packet; no new root factors of r are removed. The residual R₀ has its full degree sixteen and leading unit in all thirty ordered (a,θ) choices at each of the four split primes. Every fixed coefficient of U is integral there: all d_b, a−b, leading 429 and the fixed interpolation differences are units. At every such choice Res_u(F₁,E) is coprime to R₀. A true characteristic-zero profile would force both original resultants to vanish at r; its r is integral after monic normalization of R₀, so its reduction would contradict that coprimality. No unknown u is reduced, and degree drops of E are accounted for by the padded calculation.

## 3. Earlier θ: the fixed quadratic tap contact and the true fourth-head contact

If θ is among u,v,z, the same true first-three ratio gates have the exact profitable degree-(7,7,8) residuals G_i⁰ proved in §2 of the fifth-clean paper, removing only its explicit forbidden real guard factors. The first three clocks and their literal head values (including irregular w_θ) are given by the formulas in that section. Let r₁,r₂ denote the two regular labels among those three, to distinguish them from the clock ratio r. The fourth nonzero scalar head t is regular in the present case. For the fixed clean-tap condition the determinant with columns Q,U,xU on rows r₁,r₂,t therefore vanishes. As a polynomial in t this has degree at most four and is divisible by the exact monic (t−r₁)(t−r₂), since a repeated row is zero. After those true factors are removed define the resulting polynomial V(t), degree at most two. The actual fourth clock is distinct, so it kills V.

Independently, no active numeric-zero head occurs before t, by the original third-to-fourth gap proved precisely when θ is among the first three. Let W₃ be the anchored degree-at-most-three scalar interpolant of the three actual head values, and K₃ the monic hull of those clocks. The following is a polynomial in t and x:

    B(t;x) = t K₃(t) W₃(x) + (Q(t)−W₃(t)) x K₃(x).

At the genuine fourth t, its scalar profile (divided by the guarded literal t K₃(t)) agrees with actual w through the entire prefix of the first four heads, including all repeated first-profile coordinates, masked copies and zero-clock clean rows. This is the actual causal test bank, not a calculation at arbitrary stage rows. The true advance of w and scalar primitive error of this degree-four input are both in wP₁. Hence the three columns w,cw,J B(t;·) have dependent rows on any of the first three choices of two earlier heads together with this fourth. Each of these three determinants is a polynomial in t of degree at most nine: J B has degree at most five in x, the coefficients of B have t degree at most four, and the last-row w and t w degrees are four and five. Furthermore all three determinants have the exact factor (t−r₁)(t−r₂), because at either of these regular repeated clocks t K₃(t)=0 and Q(t)−W₃(t)=0, which makes the entire polynomial B vanish. Divide them monically to obtain C_j(t) of degree at most seven (j runs through the three unordered first-three index pairs). They all vanish at the true fourth t. No factor for the anomalous θ is removed: Q(θ) and its actual w need not agree.

The supplied [earlier-θ arithmetic](early_theta.py) checks both split primes 202751 and 202987, all thirty ordered (a,θ) and all three earlier placements. Each actual r is covered because the exact residual G_i⁰ of the pinned packet attains its full degree 7,7 or 8 with leading unit. The replay reconstructs every factorization in the residue field and works in every residue factor field with the total degrees including multiplicity. Its earlier clock inverses and actual anchored first-three interpolation pivots survive in all components; d_b and the fixed interpolation differences are invertible. Thus the actual V and C_j, including the exact monic divisions, have integral coefficients at every corresponding extended place. V has its full degree two with unit leading in every component (no padded infinity candidate), so any actual t killing V is integral over the same local place. The polynomials V and the three C_j have common gcd one in each component. Independently, the multiplication images of the C_j span the entire two-dimensional quotient by V, as checked by an exact rank-two minor. Thus no actual real fourth t can satisfy both the clean-tap residue test and the earlier genuine head contact. No assertion that any modular pair lifts to actual ordered clocks is needed.

This exhausts sixth-clean placements. Seventh and later ones, and the other active-square and nonzero-pool branches, remain open.

~~~sh
bash replay.sh          # python-flint; independent padded and quotient arithmetic
sha256sum -c SHA256SUMS
~~~

No Lean theorem or new unrestricted stage bound is claimed.
