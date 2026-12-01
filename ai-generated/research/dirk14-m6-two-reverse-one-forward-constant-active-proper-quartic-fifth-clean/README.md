# Original real DIRK14 M6: no fifth proper clean in the active proper quartic

**Exact scoped result.** In the original real ordinary lower triangular width-19 order-14 tableau with full E11, original M6 double gain E7→E8, (k,z)=(2,1), nonzero numerical q pools, f5=3, constant forward factor, nonzero q coefficient of bw, and an active proper second reverse clock θ with fixed quartic Q, the first regular proper clean a cannot be fifth among the actual nonzero forward scalar sites. Combined with the [exclusion through fourth](../dirk14-m6-two-reverse-one-forward-constant-active-proper-quartic-fourth-clean/README.md), the first five such sites are heads, including at most one irregular θ; at least four distinct nonzero regular heads precede the first clean. Profiles at the same numerical clock (a head and a clean) are still distinct sites. Sixth and later timings and the overall width-19 bound remain open.

Use the [literal quartic premature-source geometry](../dirk14-m6-two-reverse-one-forward-constant-active-proper-multiclean-quartic-maximal/README.md), §2. It earns that θ occurs strictly before the first regular proper clean a, and through that prefix every unmasked θ row has the same actual nonzero amplitude different from Q(θ). All other earlier heads have their regular Q values. Here a,θ are distinct fixed proper roots of D and we gauge Q=D/[(x−a)(x−θ)]. Use the same actual causal h-mask and earliest equal-profile compensation and the true grades of the cited fourth-clean paper. No later θ profile or actual individual ordinary b sign is prescribed.

## 1. A true forced fourth clock from the scalar clean row

Suppose a is fifth. Write u,v,z,t for the actual first four nonzero head labels in chronological order, and p₄=x(x−u)(x−v)(x−z). All four are distinct (copies of an earlier profile use the earliest representative; only one amplitude at θ occurs before this clean). Set p₅=(x−t)p₄. Its compensated scalar input and its x multiple vanish through the earlier prefix, including any numeric-zero heads, mask and same-clock copies. At the clean, the scalar primitive errors of degrees five and six are paid by F6 and F7 and vanish. Eliminating its single diagonal without dividing by p₅(a) yields

    M₁ − t M₀ = 0,
    M₀=J[(x−a)p₄](a),      M₁=J[x(x−a)p₄](a).

This exact equation is valid even if the clean repeats a previous headed clock. All possibilities are separated by the physical index of the irregular θ: it is among u,v,z, or it is t itself.

The [actual low first-three gate](../dirk14-m6-two-reverse-one-forward-constant-first-three-finite/README.md), as applied on this bank in §§1–2 of the preceding fourth-clean paper, writes r=v/u, H=1+r²−4r, g=−r(1+r), z=g u/H, and

    A=r³(2−r),   W=3g⁴−4(1+r)g³H+6r g²H²,
    w(v)/w(u)=A/(2r−1),     w(z)/w(u)=W/[(2r−1)H⁴].

The actual guard alternatives exclude r=0,1,−1,1/2,2 and all zeros of H. All genuine head amplitudes in this prefix are nonzero. There is no fourth-head rank required to obtain these first-three formulas.

## 2. Earlier θ: one true fourth-head interpolation, no collapse of its amplitude

Suppose θ is one of the first three, case i=1,2,3. The corresponding exact first-three contact G_i(r)=0 is §2 of the fourth-clean paper, with d_i=H,rH,g respectively and the three clocks θ(H,rH,g)/d_i. Its genuine ratio equations use both regular and anomalous **actual** amplitudes. The contact B_i of that paper is precisely the nonzero-factor equivalent of M₀=0 on these same fibres (whether or not the clean would have been fourth). Its arithmetic proves M₀≠0 on every admissible first-three fibre. Thus t=M₁/M₀ is a genuine forced root. Since θ is earlier, this fourth head is regular and has w(t)=Q(t). Recover the actual anomalous amplitude from its ratio to either regular head:

* θ=u: w(u)=Q(v)(2r−1)/A;
* θ=v: w(v)=Q(u)A/(2r−1);
* θ=z: w(z)=Q(u)W/[(2r−1)H⁴].

The third-to-fourth zero-gap exclusion in the preceding paper applies exactly here, so there is no raw active zero strictly before t. Let U be the unique degree-at-most-four scalar interpolant anchored at zero, matching **all four actual head values**, including the recovered irregular value. Its projected input agrees with the true w through the fourth head, not just at the four representative coordinates: repeated profiles copy the earlier same value, later θ amplitudes are absent, and all raw zero and mask profiles contribute zero. Causality therefore gives equality of actual advances. The true projected w advance is in wP₁, as is the scalar degree-four primitive error of U. The three columns w,xw,JU consequently have rank at most two at the four literal head rows. All four signed three-by-three minors vanish, a new independent test at the forced t.

The [earlier-θ exact replay](early_theta.py) first divides each G_i over the integral multivariate polynomial ring (using symbolic synthetic Q) by precisely:

    i=1: r³(r−2)²(r−1)H⁴;
    i=2: r³(r−1)(2r−1)²H⁴;
    i=3: r³(r−1)(r+1).

All these factors are forbidden at the actual r, and zero exact remainder is checked before any prime reduction. The residual degrees are at most 7,7,8 and attain those maxima at every one of 30 ordered fixed choices at each of 202751 and 202987. Therefore an actual r is integral at an extended place after normalizing to a monic residual. At both successful split primes the replay takes the **entire residual quotient**, not one root or one factor. It checks invertibility of the initial d_i, ratio denominators, forced-t primitive denominator and **each actual anchored interpolation pivot** x_j ∏_{k≠j}(x_j−x_k) by explicit multiplication. The smaller split primes are unnecessary here; no degree or denominator guard is inferred from them. All thirty choices pass every needed guard at each of the two tested primes, so no residual root is dropped because of a numerical pivot collision. No individual head tap or Q(t) is divided by.

The four minors generate the unit ideal in this finite quotient for all ninety (a,θ,i) cases per prime. This is checked both by Euclidean gcd with the residual polynomial and by an independent expanded multiplication-image rank in the entire degree-seven or degree-eight quotient. Thus an actual integral r could not kill all four after reduction, with no assumption that the quotient is a field. This closes the first three physical θ placements.

## 3. θ fourth: a different true scalar resultant, with no forced-t division

Now t=θ. The first three head profiles are regular. In the notation of §1, the two genuine amplitude-ratio conditions therefore have polynomial forms

    F₁(r,u)=Σ Q_j u^j [(2r−1)r^j−A],
    F₂(r,u)=Σ Q_j u^j [(2r−1)g^j H^(4−j)−W],

where Q_j are the actual fixed Q coefficients. Both must vanish. Here we *do not* divide the clean equation by M₀, and a numeric-zero head before or after t does not affect its scalar anchored input. The scalar M₁−θ M₀=0, after multiplication by −420H/a³, gives

    F₃(r,u)=(10a⁴−14θa³)H
           +(−14a³+21θa²)u[(1+r)H+g]
           +(21a²−35θa)u²(−6r²)
           +(−35a+70θ)u³ r g.

Indeed H times the elementary symmetric coefficients of u,v,z are respectively u[(1+r)H+g], −6r²u², r g u³. Direct integration gives −60M₀/a³=2a³−3a² S₁+5a S₂−10S₃ and −420M₁/a⁴=10a³−14a² S₁+21a S₂−35S₃, where S_j are those symmetric coefficients. This verifies the physical scalar relation without making the unknown θ amplitude regular.

Let R=Res_u(F₁,F₂) with padded u degrees 4,4 and S=Res_u(F₁,F₃) with padded degrees 4,3. The r degree bounds are 56 and 27 from the coefficient degrees 5,9,3. A genuine common u forces both original determinants to vanish even with a degree drop at r. The [fourth-θ exact replay](late_theta.py) first substitutes **symbolic integer synthetic division** of D by x−a and then x−θ (which equals actual Q at the fixed roots), computes R in the integral multivariate ring, and verifies its exact zero-remainder division by

    r¹²(r−1)¹⁴(2r−1)⁸(r−2)⁴(r+1)².

These factors have only forbidden actual roots. The residual R₀ has maximum degree 16. At each of four split primes every ordered (a,θ) gives its full degree 16 and gcd(R₀,S)=1. The code constructs the modular multivariate resultants and independently reconstitutes their **entire coefficient vectors** from direct padded Sylvester determinants at scalar r by standard-library Newton interpolation, with an additional unused sample check. Every specialization of a,θ is integral with simple reduced D roots and only the listed exact factors removed. An actual r would be integral at an extended place by the leading unit of R₀, kill both reduced polynomials and contradict their unit gcd. No u is reduced and no lift from a modular candidate is presumed.

These four placements exhaust the original fifth clean. All six or later nonzero scalar-site positions, with the earlier proper-quartic upper count of seven regular heads, remain undecided here.

~~~sh
bash replay.sh          # python-flint plus the independent integer checks
sha256sum -c SHA256SUMS
~~~

No Lean theorem or new unrestricted stage bound is claimed.
