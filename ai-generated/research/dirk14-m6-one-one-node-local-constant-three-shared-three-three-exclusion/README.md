# Original real DIRK14 M6 (1,1): no three-plus-three exterior regular heads in the three-shared case

**Exact scoped theorem.** Take an original real ordinary lower triangular, width-19, order-14 RK tableau with full E11, the M6 double gain, node-local constant-forward (1,1), no proper clean, and all three proper common roots doubled, in the precise [cleanless menu](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md) case j=3. The actual retained forward and inverse chronologies cannot each have exactly three regular heads before their first anomalous amplitude. This proof uses both fourth contacts but only **one true fifth contact**, in the actual forward bank. It is not an exclusion of all three-shared tableaux, other M6 cells, or the real width-19 endpoint.

## 1. One actual retained chronology; the exhaustive fifth sites

Use the true forward mask projection and actual reverse duplicate projection of the [two-sided low chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The [raw boundary theorem](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) locates the literal origin, mask debut, late duplicate and terminal at raw rows 1, 2, 18 and 19. Retain the earlier-forward representative of the duplicate. Lifting by copying its value to row 18 and projecting by retaining the earlier row gives a lower triangular matrix on the actual class space V. It agrees with the original advance on E6→E7, since both lie in V. Its transpose in reverse order is the true duplicate compensation. The head rows are physical classes represented by raw 3 through 17. Neither the forward mask projection nor the causal scalar shear changes the physical order of different classes. The genuine nonmask head amplitudes are retained. In the reverse bank one uses their nonzero ordinary class sums, not nonzeroness of their individual raw ordinary weights.

Write D for the fixed Lobatto sextic. The six simple proper fixed roots split into three missing ones, with monic hull W, and three genuinely doubled anomalous labels, with monic hull J. Then D=429 JW, the regular amplitude w₀ is a nonzero multiple of W, and the nine regular head labels are distinct and occupied by one genuine amplitude each. At each anomalous label there are exactly two actual distinct amplitudes, both nonzero and neither equal to w₀. Copies of the single duplicate class do not count as two distinct amplitudes.

The formal clean lifts of the menu have nonzero support at both actual amplitude classes of each anomalous label. Their support intervals still overlap pairwise **in the retained chronology**. In fact if the interval at ρ preceded that at σ, the retained triangular advance of the genuine lift at σ would vanish on the two supports at ρ. The class-summed ordinary pairing must instead be β_ρ times the nonzero fixed primitive of the Lobatto cardinal at σ, evaluated at ρ. This is the paid E6→E7 test in the menu, and the literal terminal component of the lift adds no earlier support. It applies after copying the duplicate because both input and advance are in V. Thus the last of the three first appearances precedes the earliest of the three second appearances. In particular, the fifth head after three regular and one anomalous cannot be the other amplitude at that same first anomalous clock.

In 3+3 the three initial heads at each end are actual distinct nonzero scalar debuts by the two-sided chronology, possibly with arbitrary real clocks. The fourth is the first marked anomaly, at a new proper clock; there is no earlier scalar-zero head between the third and fourth, either by the exact-three count or by the guarded first-three affine error. The fifth actual forward head therefore has one of the following forms.

1. A regular numerical zero. Its scalar-source coordinate after the causal shear against the literal clean origin is zero, while its head coordinate is nonzero.
2. A weighted regular head at a new nonzero interior clock (including numeric one if allowed physically).
3. A different anomalous label. If its label equals the opposing marked fourth, its amplitude is that fourth's **other actual amplitude**: the opposing fourth is the last anomaly in original forward order. Otherwise its true two possible amplitudes come from the local pair at that other label.

There is no headless proper clean. The removed mask, duplicate and terminal are not extra fifth candidates. No weighted condition is inferred for a pure numerical-zero fifth.

## 2. Both fourth contacts, and the paid fifth formula

Work in the compensated bank's variable x (or y=1−c in the inverse bank); use T_bank for the actual triangular advance, β for the scalar source, R for its true low head, C for clock multiplication, and I for the polynomial primitive from zero. The actual error for scalar input β p is in R·P1 for degree at most four, and R·P3 for degree at most five. Also T_bank R is in R·P1. These are the true projected F5/F6 or M5/M6 strips, respectively, not a numerical replacement of a grade-eight or grade-nine band. The reflected scalar source and compensation are those of the pinned low chronology and 5-prefix proofs; true L is a nonzero constant.

In an orientation let (a,b,z) be the first three regular clocks and set

    p3=x(x−a)(x−b),    φ=I p3,    p4=(x−z)p3,    h3=p4/x.

Normalize R so its first-three ratios equal φ. Let ℓ be the true affine interpolant of I(x p3)/φ at these clocks, and let T(x)=φ(a)w₀(x)/w₀(a) in the bank. Thus T=φ at the three regular positions. All first-three hypotheses and the forbidden-divided degree-ten ratio residual are paid by the [5-prefix theorem](../dirk14-m6-one-one-node-local-constant-three-shared-five-exclusion/README.md), §1 and its complete first-three arithmetic. The nonzero R/β value at the actual fourth, at fixed mark m in this bank, is v=T(m)U, with U the actual dimensionless physical amplitude divided by w₀. The true fourth equation, as in [4+3](../dirk14-m6-one-one-node-local-constant-three-shared-four-three-exclusion/README.md), is

    p4(m)[Iφ(m)−v(m−ℓ(m))]
      +(v−φ(m))[Ip4(m)−v(ℓ(m)−z)] = 0.

Use the actual mark in each bank separately. The true fourth contact is of degree at most two in its amplitude ratio. It says the following affine V0 gives the ratios I W4/(R/β) at the actual first four:

    k=(v−φ(m))/p4(m),   W4=φ+k p4,   V0=x−ℓ+k(ℓ−z).

For the earlier three this follows from Iφ=xφ−I(xp3) and Ip4=(x−z)φ−Iφ; the fourth equation gives the remaining read. The first four actual ratios R/β are W4 evaluated at their clocks.

Now set p5=(x−m)p4. Let V1 be the unique degree-at-most-three interpolant of Ip5/(R/β) on the **four actual** preceding rows. Since the input β p5 vanishes through them, the true grade-five error in T_bank(β p5) is exactly −R V1. If a pure row at clock zero is chronologically next, β p5 still vanishes through it and β=0, R≠0, so **V1(0)=0**. This handles a pure regular without dividing by its scalar source.

For a genuine new nonzero weighted fifth at clock t with ratio u=R_t/β_t, the prefix of R equals that of β(W4+e p5) with e=[u−W4(t)]/p5(t). This holds at the initialized zero-clock row by anchoring and all four preceding heads; p5(t) is nonzero. By actual causality their advances agree there. Subtract the genuine degree-five error from the true affine advance of R: the ratio I(W4+e p5)/(R/β) fits a cubic on these five actual rows, and on the first four this fit is V0+e V1. At the fifth this requires

    E5(t,u)=p5(t)[I W4(t)−u V0(t)]
              +[u−W4(t)][Ip5(t)−u V1(t)] = 0.

At a regular fifth u=T(t). Then E5(x,T(x)) has degree at most ten (V0 is affine and V1 is cubic). It has the exact factor h3²: each of the two multipliers and each of their two brackets vanishes at the three earlier regular sites. The resulting cofactor has degree at most four, with a degree drop allowed. At the new actual clock t the cofactor vanishes. At a new marked fifth substitute u=T(t) times its actual dimensionless amplitude; this gives a polynomial of degree at most two in that ratio. There is no claim that its degree is exactly two.

## 3. Actual missing masses and the invertible affine two-mark fit

Let B be the monic combined hull of the six exterior regular clocks in the forward variable, using minus the reflected monic cubic from the inverse bank. It does not contain any of the six fixed roots; those are missing or anomalous. Let H3 be the actual monic interior regular cubic (not the lowercase first-three h3). The twelve-site simple head hull is K=J B H3. The actual ordinary-minus-fixed rule has constant nonzero numerator −Γ on K times the missing hull. At each missing root d this gives

    H3(d)=Γ C_d/B(d),          C_s=1/[β_s D′(s)] on the fixed roots s.

Thus H3/Γ = Q2 + θ W, with Q2 of degree at most two interpolating C_d/B(d) at the three missing labels, and θ=1/Γ. This is an exact affine pencil. Its cubic term is not assumed fixed before using the amplitude fits.

The original signed local identities are those of 4+3 §3. Briefly, actual numeric q has numerator η nonzero, and the numeric qw masses are w₀ times the q masses. From qL(1,c)∈M5, w²∈E8, and the known q scalar moments through degree ten, the actual pooled q(w−w₀)² has zero zeroth and first moments. It lives on the three truly doubled labels with all nonzero second-deviation masses, and equals ζ/J′ there with ζ nonzero. Hence at a mark s with the two actual dimensionless amplitudes u_s,v_s,

    (u_s−1)(v_s−1)=(A_s+θ F_s) u_s v_s,
    H = M_s u_s v_s  (the same nonzero H at all three marks),
    A_s=B(s) Q2(s)/C_s,    F_s=B(s) W(s)/C_s,
    M_s=W(s)²/C_s.

The first is the ordinary two-atom identity with τ_s=β_s D′(s) B(s) H3(s)/Γ; the common product is the true second-deviation equation after taking out one nonzero common factor from β_s w₀(s)³ J′(s). In particular F_s and M_s are nonzero. Notice that H is a common amplitude product scale and H3 is a hull; neither denotes a physical rank-one mask. Write S=θ H.

Let a0,b0 be the forward clock labels of the observed forward and inverse fourths, with their dimensionless amplitudes U,V. For **the same label**, these are the two actual retained amplitudes, and

    H=M_a0 U V,
    S=[(1−A_a0)H−M_a0(U+V−1)]/F_a0.

For **different labels**, eliminating each unobserved mate using the common product gives the two original linear equations in (H,S):

    [(1−A_a0)U−1] H − F_a0 U S = M_a0 U(U−1),
    [(1−A_b0)V−1] H − F_b0 V S = M_b0 V(V−1).

There is no division by U−1 or V−1. The determinant is verified to be a unit in every joint fourth-amplitude residue branch, not assumed nonzero from the formal equations. The arithmetic obtains H,S by this two-by-two solve. In either case the polynomial H Q2+S W is the actual interior hull up to a nonzero scalar. Its cubic coefficient S is checked as a unit.

If an anomalous fifth is at the different reverse observed label b0, its actual ratio is H/(M_b0 V), with all those denominators units. If it is at an unobserved label s, its actual ratio satisfies the true monic pair polynomial

    Y²−[1+((1−A_s)H−F_s S)/M_s]Y+H/M_s = 0.

This uses product **and** sum of the two genuine local amplitudes with signs preserved in their derivation. It includes each of that label's two solutions; only the same forward marked label is excluded chronologically by §1.

## 4. Complete joint finite replay and exact characteristic-zero lift

The arithmetic uses primes 202751 and 202987 independently. For each the fixed sextic is simple and completely split, with 429 and all integral denominators units. The enumeration starts with every 3-of-6 missing set and recomputes the pinned exact degree-39 padded first-three resultants, their universally forbidden factors and the residual degree ten. The fixed bivariate formulas, exact bound and integral factor rather than merely modular factor are established in the pinned 5-prefix proof. Each first ratio has a verified unit lead; its actual first clock has a unit leading cubic and a unique linear common gcd after reduction. Every denominator of those low profiles is checked. At the two marked fourths all nonzero-site multipliers are verified and the two quadratic leading coefficients are units. For each pair of irreducible ratio factors all relative embeddings are enumerated in one finite field of degree twice the least common multiple of the factor degrees. Both marked quadratics split there (their coefficients are in the subfield generated by the two ratios), and the code checks full factor reconstruction including multiplicity rather than trusting a root selection. The maximum ambient degree is 80.

Per prime the replay verifies 2,000 paired early profile branches counted with multiplicities, with 24,000 same-label and 48,000 different-label marked-amplitude branches. On each amplitude branch U,V, H, S, the needed fixed evaluations, and the actual different-label determinant are nonzero. It separately rejects 72,000 possible pure numerical-zero fifths, 72,000 regular sites by the cofactor/interior-hull gcd, 48,000 opposite observed mates by scalar evaluation, and 96,000 other marks by the actual quadratic comparison. Optional `direct` computes the independent two- and three-dimensional multiplication determinants by companion Horner, as well as a second divided-difference interpolation of V1. It does not use polynomial remainder for the determinant computation. Meet or degree drops in the fifth polynomial do not suppress a branch: its gcd is taken against a full degree-three hull or a monic pair polynomial.

For the lift choose a place over either checked prime in the fixed splitting field and extend it along the actual first-three and fourth algebraic coefficients. The leading units put those ratios, earlier clocks and both marked amplitudes in the valuation ring. The exhaustive reconstruction in a common residue field includes their joint reductions, regardless of relative conjugate phase. The coefficients of Q2 and the linear fit for H,S have only the verified unit denominators at that choice. In the same-label case the explicit formulas give the same integrality. The putative pure test or known mate test would have zero residue, which they do not. The actual regular interior clock is integral by the unit leading S of H Q2+S W; its genuine first-three cofactor relation and hull equation would produce a common root, contrary to the exact residue gcd. Similarly an unknown marked fifth is integral by the true monic pair polynomial, again contradicting the checked gcd. These statements do not presume that unknown individual raw weights or all unseen stage clocks have reductions.

Together with the exact [five-prefix](../dirk14-m6-one-one-node-local-constant-three-shared-five-exclusion/README.md), [4+4](../dirk14-m6-one-one-node-local-constant-three-shared-four-four-exclusion/README.md), and [4+3](../dirk14-m6-one-one-node-local-constant-three-shared-four-three-exclusion/README.md) results, the only way to have six exterior regular labels is now 4+2 or 2+4. Those cases, smaller exterior counts, other shared-root counts, nonshared constant or affine profiles, and nonlocal reverse axes are not settled here.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint only. There is no new Lean statement or changed unrestricted real lower bound.
