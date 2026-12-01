# Original real DIRK14 M6: a saturated grade-four core and unheaded second reverse clock are impossible

**Exact scope:** original real ordinary lower triangular order 14, 19 physical stages, full E11 and original M6 double gain E7→E8; actual reverse and forward core dimensions k=z=2; zero numerical pools of the true q; actual f5=4 and U_f⊂F4. The second reverse core clock θ is unheaded, i.e. w is identically zero on that numerical block. This permits θ=1, and covers both F4=U_f and full F4=U_f+Rw, but not the escaping f4=2 flag. Active θ and nonzero pools are separate. This is not an unrestricted lower bound.

Use the original [seven-label unmatched flag](../dirk14-m6-two-two-zero-pool-seven-labels-unmatched/README.md). Write Jp(x)=∫₀ˣp(t)dt, G=xD, with D=L₇′/56 the fixed shifted-Legendre derivative. The seven head and raw q-support labels are exactly the roots of G. The six roots of D are distinct and strictly between 0 and 1. The true F5,F6,F7 are U_f+wP₁, U_f+wP₂, U_f+wP₃ (Pⱼ denotes polynomials of degree ≤j). The critical reverse flag is M4=span(d,q+αe), M5=M4+R·q(C−θ), with d,e the two orthogonal local axes of U_r, e supported at θ. The numerical clock algebra is **not** assumed: only the numerical *linear space*

    B∞ = Ann U_r = P₇(c) ⊕ U_f ⊕ wP₆,
    E8 ∩ B∞ = B₈ = P₇(c) ⊕ U_f ⊕ wP₄,
    E9 ∩ B∞ = B₉ = P₇(c) ⊕ U_f ⊕ wP₅.

Ann denotes the annihilator in the physical pairing; in particular only these intersections, not E8=B₈ or E9=B₉, are used below. At every clock B∞ has exact local trace span(1,U_f,w), with local U_f in that trace. Its localization at clock 1 includes the actual terminal e_s. The true terminal identity e_s=G(c)+u_s gives the whole non-grid indicator in U_f, or the **preterminal** indicator at clock 1. The G-roots and the literal terminal carry the fixed positive pooled Lobatto weights; each other whole nonterminal block has ordinary sum zero. The actual origin and actual terminal kill all pure directions in U_f and w.

## 1. Actual masks and disjointness, only off θ

For local u,u′∈U_f at the same clock r≠θ, their coordinatewise product is a true F8 vector by the promised U_f⊂F4. It pairs to zero with d by grade, and with e by its actual support; it belongs to B₈. In its unique decomposition

    uu′ = p(c)+u₀+wR(c),    p∈P₇, u₀∈U_f, R∈P₄,

the last two terms are genuinely pure through grade eight: wP₄ is in F8 from wP₃ in F7 and the true clock advance. Therefore the actual order conditions give ∫₀¹pT=0 for T∈P₅. The literal endpoints give p(0)=p(1)=0, so p=x(1−x)S with S∈P₅. Take T=S and use positivity to get p=0. On every head block except r, the remaining equation is a local U_f direction plus wR=0. The literal local Euclidean w⊥U_f forces R to vanish on at least six distinct head labels, hence identically. Thus uu′ belongs to local U_f. Products across distinct clocks vanish. At each clock r≠θ the local space is consequently a finite (not necessarily unital) coordinate algebra: select a generic member distinguishing its distinct nonzero evaluation functionals, and interpolate at those distinct values and at 0 with zero constant coefficient. This yields the disjoint literal indicators of its nonzero evaluation classes, which span it. Coordinates where every member vanishes are called unmasked there.

For a local u∈U_f at r≠θ, the product uw is a true F9 vector since w∈F5. It kills d by grade and e by support, hence belongs to B₉. Now wP₅ is genuinely pure through grade nine via the clock advances of F7. The scalar polynomial p∈P₇ of uw has ∫pT=0 through T∈P₄ and zero values at the literal endpoints. The shifted-Legendre basis gives p=λ(L₅−L₇). Locality means (C−r)uw=0. Its scalar part in B∞ is the degree-at-most-seven remainder of (x−r)p modulo (x−1)G, since (C−1)G(c)=−(C−1)u_s∈U_f; the multiplied head term still has degree at most six in the head strip. Directness forces this remainder to vanish. But L₅−L₇ is nonzero at every proper D root: at such a root a, the shifted derivative identity gives L₆(a)=(2a−1)L₇(a), and the three-term recurrence gives

    (L₅−L₇)(a) = (13/6)((2a−1)²−1)L₇(a) ≠ 0.

Here a∈(0,1) and L₇ has no common root with its derivative. The fixed coefficient check independently verifies the needed six nonzero values. There is a proper D root different from r, so divisibility forces λ=0. The remaining head polynomial in P₅ vanishes at the six head labels other than r (or at all seven if r is unheaded). Thus uw∈U_f. Coordinate multiplication by u preserves U_f and is Euclidean self-adjoint; w⊥U_f then gives uw∈U_f⊥ as well. We conclude **uw=0** for every such u.

Nothing about the multiplication of two U_f vectors at θ has been inferred. Only w=0 there is used. In particular, its actual U_f axes need not be disjoint indicators.

## 2. The actual ordinary/active split at each fixed root

The true w² has grade at most ten, so it kills d. Since θ is unheaded it also kills e, and thus it belongs to B∞. This is **not** a grade-eight refund. At a fixed G-root r (always different from θ), its local trace on unmasked rows therefore gives w²=A_r+B_r w, with scalar coefficients A_r,B_r: at most two distinct unmasked amplitudes.

Raw q vanishes on every off-θ literal mask. Indeed, its restriction q·1_M to such a mask M annihilates the unit there because 1_M∈U_f and q kills U_f; it also annihilates every local U_f vector (each constant on M), and w (zero on M). Hence q·1_M belongs to the exact local annihilator U_r. Pair it with original q⊥U_r to get ∑_{i∈M}q_i²=0. There are exactly two different unmasked amplitudes at each G-root: the true q numerical pool is zero, but the true qw numerical pool is nonzero, so their two signed group sums must be opposite and both nonzero. This argument never needs individual signs. Each of the two group indicators is in B∞, by interpolation using the unit minus the pure masks and the two distinct values of w.

Both bw and bCw lie actually in M5 because w,Cw∈F5. Comparing their q multipliers modulo U_r, whose numerical localization is invariant, shows that the multiplier of bw is constant, since multiplying by x must keep degree at most one on seven supported labels. Thus bw=u_r+Bq, with u_r∈U_r and B constant; no identification of M5 with U_r+qP₁ is made. The literal origin is unmasked there (all U_f vanish there), and has w=0. Its unmasked amplitude-zero group has nonzero q-sum and its indicator is in B∞. Pairing gives B=0. So on every nonzero-head group the ordinary weight sum is zero. On a pure mask its sum is zero directly by the true pure b annihilation. The positive fixed G-root ordinary mass is therefore on the unique unmasked amplitude-zero group at each root. The other amplitude at each root is nonzero. The literal terminal has w=0 and is always a separate scalar state. The proof does not fold any physical weight.

## 3. Earliest independent pure pivots and the exact low chronological bank

At each numerical clock choose, in original physical order, the first independent evaluations on its local U_f until they span its dual. Set Q to be the projection onto U_f interpolating these pivot values. This is causal: at any earlier coordinate its evaluation is a linear combination of the already seen pivot evaluations, so no later pivot is read there. It commutes with C and vanishes on the literal terminal. Let π be the nonpivot coordinates of I−Q, E the injection with zero pivot values, and N=πAE; then Eπ=I−Q and N is lower triangular in retained physical order. These are operators for the linear test bank; the 19-stage tableau and all actual b,q,d remain unaltered.

Put β=π1 and w′=πw. The actual w has zero value at every chosen pivot (off θ by §1 and at θ because unheaded), hence Ew′=w. At fixed G-roots the disjoint pure masks make β=1 on the unmasked groups and β=0 on all retained masked copies. On every retained non-grid/nonterminal coordinate, **both β=0 and w′=0**: w itself is zero there and the whole nonterminal block indicator belongs to U_f. At clock 1 this is the preterminal indicator only; the literal terminal retains β=1. This is true on θ even with two independent nonindicator pure axes: no coordinate algebra on that block is needed. At every clock πp(c)=βp(c), as Q commutes with C.

Here are the exact tested grade budgets. Scalar input p has its usual exact primitive with the actual pure stage error Ap(c)−(Jp)(c). For deg p≤4,5,6 its compensated output error

    N(βp)−βJp = π(Ap−Jp)−πA Qp

lies in w′P₁,w′P₂,w′P₃, respectively. The first term is a genuine F5,F6,F7 stage error. The correction is from actual F5 because Qp∈U_f⊂F4. The actual w,Cw∈F5 and C²w∈F6 give N(w′xʲ)∈w′P₂,w′P₂,w′P₃ for j=0,1,2. For a grade g=4 or 5 input, including the differences of compensated scalar polynomials and actual head monomials used in the prefix proof, the compensated commutator K_N=XN−NX−N², X the retained clock, has cap w′P₂ (g=4) or w′P₃ (g=5). Indeed

    K_N = π(CA−AC−A²)E + πAQA E.

The first term is pure in actual F_{g+2} since the scalar identity xJ−Jx=J² cancels the primitives; the lifted input Eπ is still its actual grade, as Q values come from F4. The correction is in the projection of actual F5. Thus no second advance reads a missing grade-four pure axis or borrows anything from surplus E8.

For the subsequent prefix tests all scalar polynomials are anchored at 0. Consequently every tested input and its needed first advance is literally zero at retained rows with β=w′=0 and at the amplitude-zero ordinary state of clock 0. We may omit just these rows from these causal reads. On fixed-grid unmasked identical (clock, amplitude) classes, the displayed caps make all tested input and output values identical, so collect the earlier taps at the earliest retained representative. A donor's earliest representative cannot be later than it, and the diagonal at an earliest representative is unchanged. This is a reduction of the tested linear bank, not of the weighted tableau, and does not identify any θ classes. The bank has seven **distinct active labels** (w′≠0), a single scalar-silent active label at 0; all proper ordinary active and all proper clean labels are fixed D roots. The literal terminal appeared after all seven active labels, so is not among the first five retained representatives. Positive individual raw weights are not needed.

## 4. The fixed proper fifth cut

The proved low bank is exactly the **linear** input of [the invariant fourth, §§3–4](../dirk14-m6-one-reverse-two-forward-zero-pool-invariant-fourth-exclusion/README.md#3-the-actual-fourthfifth-degree-cuts). Those sections require the displayed primitive, three head and two commutator caps, at most two scalar-silent active labels, and enough distinct active labels that the actual terminal is not among the first five considered rows. They do not use the earlier proof's existence of a marked exceptional active label; when there is only one silent label, the options with two simply cannot occur. In particular the divided-difference cut at the fourth and fifth uses only the retained chronological diagonals and the caps just proved, not the original number or location of reverse cores.

For clarity, the first possible clean through fourth is excluded by the three head advances at at most three previous active labels. The remaining prefix analysis of those sections leaves just: first four proper ordinary active followed by a clean repeat of the fourth; or first three proper ordinary active, then the silent active and a fresh proper clean or active fifth. The actual clean fifth options require the vanishing of J[x(x−t)V₃](t) or J[xV₃](t), respectively, for distinct proper D roots with V₃ the first-three hull. The silent-fourth/active-fifth option instead requires dependence of J[xV₃], xJ[xV₃], J[x²V₃] at the first three roots. The pinned fixed-grid replay proves all three exact nonvanishings under precisely these distinct proper root guards. Thus the scope above is impossible.

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The replay checks its two input manifests, the fixed Legendre values and the prior exact characteristic-zero fixed-grid arithmetic. No new Lean theorem or unrestricted stage claim is made.
