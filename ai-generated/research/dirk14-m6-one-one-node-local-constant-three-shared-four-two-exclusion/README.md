# Original real DIRK14 M6 (1,1): no four-plus-two exterior regular heads in the three-shared case

**Exact scoped theorem.** In the original real ordinary lower triangular width-19 order-14 tableau with full E11 and the M6 double gain, in the node-local constant-forward (1,1) [cleanless three-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), one actual retained orientation cannot have four regular heads before the first anomaly while the other has two. This covers both assignments to the actual forward and inverse banks. The proof uses the paid fifth on the four-regular side and the paid marked third and next actual fourth on the two-regular side. It leaves smaller exterior counts and does not change the unrestricted width bound.

## 1. Chronology in the two actual banks

Use the [raw boundary](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md), [two-sided chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) and [3+3](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) §1. The same true retained timeline means raw rows 3 through 17 represent the fifteen actual head classes. The literal clean origin, mask, late duplicate, and terminal are the remaining four raw rows. Retain the earlier-forward member of the one duplicate class. The forward and inverse low-bank computations use the true causal mask and duplicate projections and the scalar shear, with the stated true low flags. In particular the inverse bank uses the nonzero actual ordinary **class sums**, even when a raw weight is zero.

The menu's three localized formal clean lifts have pairwise overlapping intervals in this **retained** timeline, because the advance of the later lift would otherwise pair to zero with the two earlier supports, in contradiction to the exact nonzero fixed cardinal primitive. The retained class triangle agrees with the actual E6→E7 advance, and summing the duplicate does not remove either physically distinct anomalous amplitude. Thus all three first appearances precede all three second appearances. After the first anomaly in either orientation the next head cannot be its mate at the same label.

Choose x as the variable of the bank with four initial regulars, and y=1−x as the other bank variable. This is a choice between the two actual banks, not a claim that the reverse tableau equals the forward tableau. Both share the paid low primitive rules, while the class pairing and actual numerical polynomial moments may be expressed in either scalar variable. The fixed D obeys D(1−x)=D(x), and the fixed ordinary rule reflects to itself. All three anomalous labels are fixed proper clocks in either variable. The two exterior collections of regular labels are physically disjoint. Their total is six, leaving exactly three interior regular labels.

The bank with four regulars has nonzero first-three distinct scalar debuts by [two-sided chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md), and its fourth cannot be a pure numeric zero by the first-three affine guard in [4+4](../dirk14-m6-one-one-node-local-constant-three-shared-four-four-exclusion/README.md). Its fifth is the first genuine anomaly at the new proper clock a₀ in x. The other bank's first two head classes are distinct weighted regulars; its third is the first genuine anomaly at y=z=1−b₀. This is still the first three distinct nonzero weighted clock sequence by the same true lower chronology. Its next actual fourth can be:
* a pure numerical-zero regular, after shear against the clean inverse origin;
* a nonzero scalar regular at an interior clock (numeric one is not excluded);
* a new anomalous label. If its x label equals a₀≠b₀, it is the **other** amplitude of the opposing marked fifth, since that observed class is at the opposite end of the anomaly interval. Otherwise its undetermined amplitude belongs to the actual pair at that label.

There is no separate proper clean, unaccounted physical mask, or duplicate between these heads. In particular one never treats a sheared numerical-zero head as weighted.

## 2. The two-regular marked-third sextic and true fourth

In the two-regular bank variable y, call the first two clocks a,b and put p₃=y(y−a)(y−b), φ=I p₃, with I the integral from zero. The [true first-three theorem](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) applies when the third is anomalous: it pays the zero third diagonal by the genuine degree-three commutator, not by equality of its amplitude to the regular one. Normalize the genuine head R so that R/β=φ at all three clocks a,b,z, where β is the correct scalar source. The true affine ℓ interpolates I(y p₃)/φ on those three. For F=(2b−a)(2a−b), the first two ratios give ℓ(0)=ab(a+b)/(5F) and slope −6(a−b)²/(5F). Expanding the modeled primitives gives the exact factorization

    I(y p₃)−ℓ φ = − y²(y−a)(y−b) [y(a²+b²−4ab)+ab(a+b)]/(10 F).

The true third primitive says this vanishes at z; as a,b,z are distinct and nonzero and F≠0, it pays z(a²+b²−4ab)+ab(a+b)=0 without treating the third as regular. All three φ values are nonzero.

Set r=b/a, h=1+r²−4r, g=−r(r+1). Here r, h, g, r−1, 2r−1 and r−2 are nonzero: the three weighted clocks are distinct and nonzero, the first two φ values are nonzero, and the cubic relation cannot have h=0 (which would imply r=−1, at which h=6). Thus a=z h/g. Write W(y)=Σ w_j y^j for the monic cubic of the missing fixed roots in this bank. Since the first two are regular, their true first ratio gives

    (2r−1) W(ra) − r³(2−r) W(a) = 0.

Substitute a=z h/g and multiply by g³. Its jth term contains the coefficient multiplier

    h^j g^(3−j) [(2r−1)r^j−r³(2−r)].

For j=0,1,2,3 the bracket is respectively (r−1)³(r+1), r(r−1)(r²−r+1), r²(r−1)(r+1), and 3r³(r−1). Cancelling the exact nonzero r³(r−1) gives the necessary sextic

    S_z(r)=−w₀(r−1)²(r+1)^4
           +w₁ z h (r+1)²(r²−r+1)
           −w₂ z² h²(r+1)²
           +3 z³ h³ = 0.

This division is over the original coefficient field. The script checks each of the four integer identities separately, as well as the fixed specialization of each sextic. Here w₀ in the coefficient list means W(0), not the actual regular amplitude function. The degree is at most six, and each specialization has a unit leading coefficient at each checked prime. It is not presumed that three regulars obey the other bank's different degree-ten residual in this chart.

Let T(y)=φ(a)W(y)/W(a). The known dimensionless actual marked-third ratio relative to the regular amplitude at that clock is exactly V=φ(z)/T(z). The original degree-four error of the anchored p₄=(y−z)p₃ is R times an affine polynomial, and through the preceding weighted heads the polynomial is z−ℓ using Ip₄=(y−z)φ−Iφ. For a pure numeric-zero fourth, the input β p₄ vanishes through it, β is zero there while R is nonzero, and the resulting necessity is ℓ(0)=z. But

    ℓ(0)=ab(a+b)/[5(2b−a)(2a−b)].

Using the true z relation and nonzero guards, equality would force 3r²−7r+3=0. No checked sextic has such a root in common, and the direct affine nonzero is also checked on every early profile. This rules out the pure branch without dividing by its zero scalar coordinate.

For a new nonzero weighted fourth at t with actual ratio u=R_t/β_t, use the genuine comparison T_bank R∈R P1 with the degree-four scalar errors on its prefix. The anchored profile φ+[(u−φ(t))/p₄(t)]p₄ matches the true R/β on all four, hence the true contact is

    E4(t,u)=p₄(t)[Iφ(t)−u(t−ℓ(t))]
                  +[u−φ(t)][Ip₄(t)−u(ℓ(t)−z)] = 0.

This is the usual fourth contact but with mixed first three. At a regular fourth u=T(t). The leading degree-nine terms p₄ Iφ and −φ Ip₄ cancel, so E4(y,T(y)) has degree at most eight. Each of the two multipliers and each of the two brackets vanishes at a,b (T=φ there). Thus ([(y−a)(y−b)]^2) divides it; we divide by **only this factor**, not the square of the three-clock hull. The resulting cofactor has degree at most four and vanishes at the new actual regular t. At an anomalous fourth its actual ratio is T(t) times the corresponding dimensionless amplitude and the contact is quadratic or lower in that amplitude.

## 3. The four-regular bank pays its marked fifth independently

Its initial three regular profiles are the guarded degree-ten r branches of the [5-prefix](../dirk14-m6-one-one-node-local-constant-three-shared-five-exclusion/README.md) replay, and its actual fourth regular head is a root of the genuine quadratic E4/h₃² in [4+4](../dirk14-m6-one-one-node-local-constant-three-shared-four-four-exclusion/README.md), since all its first three are regular. Reuse the same anchored p₃,φ,p₄,T,ℓ definitions in x. For its actual fourth regular clock m define

    k=(T(m)−φ(m))/p₄(m),    W4=φ+k p₄,    V0=x−ℓ+k(ℓ−z₃),    p₅=(x−m)p₄,

where z₃ is the third regular clock of this bank. The earlier fourth contact makes V0 agree with I W4/T on all four actual preceding regular sites. Let V1 be the actual cubic interpolant of Ip₅/T on those four. The true fifth-order scalar error strip is R P3; this is the actual projected F6 or M6 strip, not a rank or refund above it. By causality, matching the genuine R with the anchored polynomial W4+[u−W4(a₀)]p₅/p₅(a₀) through the actual fifth gives

    p₅(a₀)[I W4(a₀)−u V0(a₀)]
      +[u−W4(a₀)][Ip₅(a₀)−u V1(a₀)] = 0,    u=T(a₀) U.

Thus the four-side first anomalous ratio U satisfies a true quadratic, independently of the measured V on the two side. No read on a claimed sixth row is used.

## 4. The actual amplitude fit determines the interior cubic

Use the original signed equations of [4+3](../dirk14-m6-one-one-node-local-constant-three-shared-four-three-exclusion/README.md) §3 and [3+3](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) §3. In x, let W be the monic missing cubic, J the monic anomalous cubic, and B the combined monic exterior regular hull. Here B=H4(x) h2(1−x), with H4 the four-side regular hull in x and h2 the two-side regular hull in y. All B values at the six fixed roots are nonzero. If T3 is the actual interior regular cubic, the actual numerical head hull is K=J B T3. The ordinary-minus-Lobatto numerator −Γ gives the exact pencil T3/Γ=Q2+θ W, θ=1/Γ, where Q2 interpolates C_d/B(d) on the missing roots and C_s=1/[β_s D′(s)] on the fixed grid. Here β_s is the positive fixed mass, not a raw scalar source.

For each anomalous label s, its two real dimensionless amplitudes u_s,v_s obey

    (u_s−1)(v_s−1)=(A_s+θ F_s) u_s v_s,
    M_s u_s v_s=H,

where A_s=B(s)Q2(s)/C_s, F_s=B(s)W(s)/C_s, M_s=W(s)²/C_s. The common nonzero H is the signed second-deviation product from the actual qL(1,c) reads of w² in E8, not an extra stage weight. Put S=θ H. If a₀=b₀, the observed U,V are the two genuinely different amplitude classes at their common clock, so

    H=M_a₀ U V,       S=[(1−A_a₀)H−M_a₀(U+V−1)]/F_a₀.

If a₀≠b₀, solve the two true equations in H,S obtained from the actual mates:

    [(1−A_a₀)U−1] H − F_a₀ U S = M_a₀ U(U−1),
    [(1−A_b₀)V−1] H − F_b₀ V S = M_b₀ V(V−1).

There is no division by U−1 or V−1. The determinant is explicitly verified to be a unit at **every** paired residue branch; a singular fit is not silently discarded. The regular interior hull is H Q2+S W up to scale. Reflect this cubic to y for the genuine fourth of the two-side bank. The opposite observed mate of U has dimensionless amplitude H/(M_a₀ U), if applicable by the chronology in §1. An unobserved mark s instead has its own monic pair polynomial

    Y²−[1+((1−A_s)H−F_s S)/M_s]Y+H/M_s.

These are two different exact tests on actual signed amplitude classes; pooled labels have not been substituted for either physical amplitude.

## 5. Exact finite replay and conclusion

At each of 202751 and 202987 the replay checks all twenty missing sets, sixty marked-third sextics and their full degree/small guards, and complete low G,F resultants for the four side. Choose every pair of irreducible ratio factors and use a common field of degree **four times** the least common multiple of their degrees. This contains all relative embeddings of the two ratios, both roots of each regular-fourth quadratic, and both roots of each subsequent marked-fifth quadratic. The generators of their successive subfields start in degrees dividing the least common multiple; each quadratic's splitting costs at most a further factor of two. Complete monic factor and root reconstruction, with multiplicities, is checked. Maximum ambient degree is 120.

Per prime there are 7,200 paired early branches including the right marked-third label and the left regular-fourth root. Its marked fifth gives 14,400 same- and 28,800 different-label observed amplitude branches. All nonzero multipliers, both amplitude values, H,S and the different-label 2×2 determinants are units at every eligible residue. The true fourth on the two side rejects 43,200 pure placements by the affine guard, 43,200 new regulars by the cofactor versus reflected cubic, 28,800 opposing mates by direct substitution, and 57,600 other marked candidates by the quadratic comparison. Optional `direct` computes a divided-difference calibration check and independent two- and three-dimensional multiplication determinants by companion Horner. The fourth regular and marked polynomial cofactors are permitted to drop degree. Their comparison polynomial, the interior cubic or monic local two-amplitude polynomial, has unit leading.

The lift uses the fixed splitting field and a place over either checked prime. D/429 is monic and its exhaustive split roots are distinct modulo that prime. Both actual first ratios have unit leads in their exact necessary polynomials, the earlier clock recovered from the four-bank u equation has a unit cubic lead, and the two-side a=z h/g has unit denominator. The indicated actual fourth regular root and fifth amplitude are also integral by unit leads. Thus every actual joint reduction appears in the census, with any relative embedding. The subsequent affine fits, interpolations and 2×2 solves use only checked unit denominators; the real unobserved mate need not be taken before that solve. A real forbidden pure placement or mate would have the corresponding necessary scalar equality reduce to zero. A regular interior clock or a new marked amplitude is integral by its respective unit-leading hull/pair polynomial, and would produce a common residue root contrary to the checked gcd. This proves the characteristic-zero exclusion under the stated real physical assumptions, rather than assuming that finding no root in one unsplit prime field suffices.

Combining the [5-prefix](../dirk14-m6-one-one-node-local-constant-three-shared-five-exclusion/README.md), [4+4](../dirk14-m6-one-one-node-local-constant-three-shared-four-four-exclusion/README.md), [4+3](../dirk14-m6-one-one-node-local-constant-three-shared-four-three-exclusion/README.md), [3+3](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md), and this 4+2/2+4 exclusion, **at most five** regular labels lie in the two exterior portions: **at least four of nine actual regular labels lie inside the retained physical anomaly interval** in this specific chart. It does not exclude other values of the shared-root count, the remaining smaller exterior counts, or any nonlocal or nonconstant-forward cell.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint only. No new Lean statement or unrestricted stage conclusion is claimed.
