# Original real DIRK14 M6 (1,1), two shared roots: weighted sixth forbids a proper repeat seventh

**Exact scope.** Take an original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, in the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation, assume AAR followed by three further weighted regulars, so the first six heads are weighted. Its seventh actual head cannot be a second amplitude at either earlier proper mark. The separate [zero-sixth/proper-seventh exit](../dirk14-m6-one-one-node-local-constant-two-shared-aar-zero-sixth-proper-seventh-exclusion/README.md) does not imply this case. Neither proof excludes a regular seventh, later continuations, or the whole chart.

## 1. True chronology, one saturated opposite hull, and the grade-six match rule

Use the [actual raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md). The two banks are opposite on the same fifteen retained actual head representatives, raw 3 through 17 with the unique duplicate keeping its earlier-forward representative. Use x in the AAR bank and y=1−x in the other. Write a,b for the first two distinct marks, z for the actual rational regular third, and m,n,v for the other three weighted regulars among the first six. At each weighted row let ρ=R/β for the genuine normalized low head. In inverse coordinates the pre-shear β is the signed ordinary class sum of that actual class, not either fixed Lobatto mass or an assumption on individual raw signs. Same-clock shear against a previous actual weighted representative leaves that representative unchanged and makes a genuine second amplitude pure (β=0, R≠0). We do not divide at that seventh.

Assume the next seventh is the actual second amplitude at r∈{a,b}, and call the other mark s. There are precisely four regulars before it and eleven in total. The opposite bank therefore has exactly seven regulars before its first amplitude at r, independently of the other mark's placement. If B is the hull of the four earlier actual regulars in x and H₇ the hull of the other seven, the simple numerical actual head hull is K=J B H₇ with J=(x−a)(x−b). This holds even if a signed numerical pool at a marked label vanishes; none of a,b,z is fictitiously added or deleted. Write D=J D₀=429 J Λ where Λ is the monic missing quartic, and P=J P₀ with true affine pole θ. The [grade-six formal-cardinal theorem](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) gives the nonzero opposite advance P₀ I_r−D₀ U₄=H₇ L, where L is nonzero affine-or-constant and I_r(x)=∫₀^(1−x) Q_(1−r)(y)dy is the true reflected fixed cardinal primitive. All C_d=1/[β_d D′(d)] and I_r(d) at missing d refer to the fixed rule, not actual ordinary weights. The menu's genuine difference numerator −Γ P₀² gives B(d)H₇(d)=Γ P₀(d)² C_d on those four labels. Thus B(d) is proportional to C_d(d−θ)L(d)/I_r(d). All these divided quantities are nonzero at missing d; the fixed cross-cardinal guard is also independently checked. It remains legal that θ=r or θ=s.

Let H_d be the degree-three cardinal on the four missing labels, and set

    B_i(t;θ)=(t−z) Σ_d H_d(t) C_d(d−θ)d^i / [(d−z) I_r(d)],   i=0,1.

Because the real B has the actual root z and degree four, these equations say that it is proportional to L₀ B₀+L₁ B₁, where L=L₀+L₁t. From now on B denotes any such nonzero scaled hull, so B/(t−z) is proportional to the actual monic cubic of m,n,v.

We use the following genuine stage operation. If Q is a polynomial of degree≤3, the original low head input R Q is in projected F6 or M6. Its advance is in R·P4. A scalar input βp of degree≤6 also advances to βIp plus R·P4. This is the true original F6→F7, or the signed Fubini/d-only M6→M7⁰ payment; the [Gram flags](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) and the original Fubini derivation of the formal-cardinal theorem supply these caps. The actual causal same-clock shear commutes with C and respects them. Therefore, if an anchored polynomial p with p(0)=0 matches ρ_i Q(t_i) on the six actual weighted sites, then βp−R Q vanishes through that chronological prefix, and Ip(t_i)/ρ_i agrees on all six with one polynomial of degree at most four. If also Q(r)=0, then the input still vanishes through the pure seventh and this error polynomial is zero at r. Since r is also a genuine earlier weighted clock, Ip(r)=0. Existence and exact degree of the fitting p use exactly the initialized zero and six distinct nonzero weighted sites. No grade-seven input or grade-eight error is needed.

## 2. One independent same-clock test reduces the off-pole hull to one parameter

Write φ=I[t(t−a)(t−b)] and K₀=φ(z)(z−θ)/Λ(z)≠0. The actual AAR primitive and true regular calibration give ρ=φ at a,b,z, and ρ(t)=K₀ Λ(t)/(t−θ) at each genuine weighted regular, by the [true rational fourth proof](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md). Put

    D_s(θ)=φ(s)(s−θ)−K₀ Λ(s),
    J₁(F)=∫₀ʳ t(t−r)F(t) dt.

For Q=(t−r)t(t−θ), its actual match p=t(t−r)S₀ has deg S₀≤4. At the four earlier regulars S₀ matches K₀Λ, while at the other measured mark s it is φ(s)(s−θ). Thus S₀=K₀Λ+[D_s/B(s)]B. The true pure-seventh consequence Ip(r)=0 becomes K₀ B(s) J₁(Λ)+D_s J₁(B)=0.

The following fixed Fubini identity is important for not double-counting this payment. If P_d is the forward degree-six cardinal at a fixed proper d, then for every proper d

    β_d I_r(d)=β_r ∫₀ʳ P_d(t) dt.

Indeed integrate P_d(x) ∫ₓ¹ Q_(1−r)(1−t)dt and interchange integrals. Both polynomial product degrees are at most thirteen. In the exact fixed Lobatto rule P_d is supported at d and possibly the endpoint 1, where I_r vanishes; on the other side the reflected cardinal is supported at r and possibly 0, where the other primitive vanishes. This proves the displayed identity without using individual stage weights. Interpolating the degree-six scalar t(t−r)B on the anchor and six fixed proper nodes, and subtracting the contribution at s with the same value from Λ, gives for a hull with B(d)=C_d(d−θ)L(d)/I_r(d)

    J₁(B)−B(s)J₁(Λ)/Λ(s)
      = (1/β_r) Σ_d [d(d−θ)L(d)/((d−s)D₀′(d))]
      = − (s−θ)s L(s) / [β_r D₀(s)].

The last equality uses zero leading Lagrange sum for d L(d) of degree≤2 on four missing nodes and its Lagrange evaluation at s. Also D₀(s)=429 Λ(s). Hence the pure-seventh equation for B=L₀B₀+L₁B₁ reduces exactly to

    (s−θ)(L₀ G₀(θ)+L₁ G₁(θ))=0,
    G_i(θ)=φ(s) J₁(B_i)+K₀ s^(i+1)/(429 β_r).

Each G_i is affine in θ. The fixed determinant of their two coefficient rows is nonzero on all physical label assignments. If θ≠s the actual direction (L₀,L₁) is therefore proportional to (G₁,−G₀). Take B=G₁B₀−G₀B₁, whose coefficients are at most quadratic in θ. At θ=s this simplification is **not** made: keep the full projective L direction. Other same-clock tests are not asserted independent of the displayed one.

## 3. The independent six-weighted-point quartic fit and actual fourth

Apply the grade-six match rule to Q=t(t−θ), using only the six previous weighted positions, not the pure seventh. For a,b define D_j=φ(j)(j−θ)−K₀ Λ(j). The matching polynomial can be multiplied by the nonzero actual B(a)B(b). In this scale it is

    p_raw(t)=t [K₀ Λ(t) B(a)B(b)+B(t) A₁(t)],

where A₁ is affine with A₁(a)=D_a B(b) and A₁(b)=D_b B(a). This matches all six real amplitudes with the same scale: the other four are genuine regulars, and no regular profile is evaluated at either pole mark. Let C₂ interpolate I p_raw/φ at the three actual sites a,b,z and h₃=(t−a)(t−b)(t−z). The true error quartic through all six values is then C₂+h₃(U₀+U₁t) for two scalars. At the other three genuine weighted clocks m,n,v it gives

    F(t)+c₀ M(t)+c₁ t M(t)=0,
    F=K₀Λ C₂−(t−θ) I p_raw,      M=Λ h₃,

where the nonzero K₀ is absorbed into the coefficients. Each of the three clock polynomials has degree≤8. Let B₃=B/(t−z); the three actual weighted clocks are all of its roots. Thus the determinant G_fit of the coefficient triples of their pseudo-remainders modulo B₃ is zero. Each pseudo-remainder is its ordinary degree≤2 remainder scaled by the sixth power of the cubic lead, using the polynomial recurrence over the formal parameter. The independence here comes from the genuine **six weighted** reads, not from treating two dependent same-clock proper reads as separate.

The actual weighted fourth m also pays the original rational E4 after clearing its nonzero pole denominator. In the scale U=K₀Λ, V=t−θ its exact earlier squared factor is (t−z)², leaving clock cofactor f₄ of degree≤8. Therefore G₄=Res_(3,8)(B₃,f₄) must vanish. This argument does not need any descent or exact chronology ordering for the roots of B₃ other than recognizing m as the actual fourth.

## 4. Exact guarded divisor off the other marked pole, and separate projective infinity at it

In θ≠s the degree of the two parameter gates is bounded by 22 and 42. For G₄ the padded determinant has eight B₃ columns and three f₄ columns, each with parameter degree≤2. In G_fit the coefficients of p_raw, C₂ and I p_raw have pole degree≤5, so F has pole degree≤6 while M,tM have degree zero. Six pseudo-remainder steps, each adding at most two, give bound (6+12)+12+12=42.

The exact common divisor removed from these poles is Λ(θ) D_s(θ)², for the following characteristic-zero reasons.

* At θ=d for a missing d, B₃(d;d)=0. Both K₀Λ(d) and d−θ vanish so f₄(d;d)=F(d;d)=0. M and tM also vanish there. The padded determinant and the three remainder columns therefore vanish at that parameter in the requisite senses; pseudo-division is a polynomial identity even at a falling clock degree. This pays Λ(θ) exactly.
* For D_s, the fixed Fubini identity of §2 rewrites G_i as

      G_i=c B_i(s)−s^(i+1)D_s/[429 β_r Λ(s)]

  with c=φ(s)J₁(Λ)/Λ(s). Thus B(s)=G₁B₀(s)−G₀B₁(s) is divisible by D_s. The fixed affine D_s has full lead and its unique root θ₀ is distinct from the missing d and from s,z. These, and the simple clock root s of B₃(t;θ₀), are checked with unit denominators at both primes. D_s=0 is genuinely forbidden: at a non-pole marked s the actual amplitude differs from the regular ratio, and at θ=s the displayed D_s is nonzero. Equivalently B(s)=0 is impossible for the actual four-regular hull.
* Every coefficient of p_raw has a factor D_s: B(a)B(b) includes B(s), and the two marked values of A₁ both contain it or D_s itself. Thus the G_fit first remainder column has this factor. After removing it, C₂ still fits the scaled primitive at s. At θ=θ₀ the identity K₀Λ(s)=φ(s)(s−θ₀) then makes the scaled F vanish at t=s, while M and tM vanish at s from h₃. The pseudo-remainders all vanish at this common clock root of B₃, so the scaled determinant vanishes at θ₀. This earns the second D_s in G_fit.
* At (t,θ)=(s,θ₀), both multipliers and both brackets in the cleared E4 vanish by p₄(s)=0 and the genuine earlier φ/ℓ identities, using K₀Λ(s)=φ(s)(s−θ₀). Hence the cleared E4 is in the square of the ideal (t−s,D_s), and so is its exact quotient f₄ since s≠z. The verified simple clock root of B₃ provides a solution t=s+O(D_s) to B₃=0 over the coefficient ring modulo D_s²: use t=s−B₃(s)/(∂B₃/∂t)(s), with derivative a unit there. Then f₄ also vanishes at this t modulo D_s². In the padded Sylvester determinant the evaluation vector has first entry one, so a common root in this ring forces determinant zero there by the adjugate identity. This pays D_s² for G₄ without inferring the multiplicity from modulation or assuming that unseen clocks are integral.

At θ=s keep B=L₀B₀+L₁B₁. If L₁≠0 set λ=L₀/L₁ (now a distinct parameter, with θ fixed); both gates are polynomials of degree at most 8 and 20 in λ. Indeed B coefficients are affine, f₄ is constant in λ, p_raw and F have degree≤2, and the pseudo-remainders add six per column. If L₁=0, that is the actual constant-L infinity point, not a dropped branch. The highest homogeneous degree-eight coefficient of G₄ is exactly the padded true fourth determinant at B₀/(t−z), and the replay independently verifies it nonzero. No pole division at s was used in this branch.

## 5. Complete exact replay

Each of 202751 and 202987 splits the fixed proper D roots simply and reconstructs all six. It checks all 30 ordered marks and both choices of target r. All fixed quotients and calibration units are verified. In the 60 off-pole fibres per prime the degree-(22,42) polynomials have their full leads, and removal of the **exact** Λ D_s² yields full degree (16,36) with constant gcd. In each of the 60 active-pole fibres per prime the degree-(8,20) polynomials are full and coprime, with its verified constant-L leading condition. Direct replay checks the padded scalar determinants independently of gcd, regular clock resultants by multiplication matrices at parameter samples, and pseudo-remainders against ordinary remainders whenever the clock lead survives (the actual f₄ computation uses padding also at degree-drop samples). The original Fubini factor (s−θ) in §2 is checked coefficientwise in each complete fibre.

All coefficients here lie in the fixed characteristic-zero splitting field, with unit denominators at a place over either prime. Any actual real common parameter would make the exact padded parameter determinant zero, even before an actual unknown parameter or clock is reduced; the computed nonzero residue contradicts this. Exact forbidden factors and full declared leads prevent any infinity case or modular-only deletion. The truly active θ=s has its own full replay. This proves only the weighted-sixth/proper-seventh exit; a regular seventh or different early chronology remains open.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint. No native Lean theorem or unrestricted stage claim is asserted.
