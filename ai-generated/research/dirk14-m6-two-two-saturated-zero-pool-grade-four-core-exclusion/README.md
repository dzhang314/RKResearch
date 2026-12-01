# Original real DIRK14 M6: no saturated fifth containing the whole forward core at grade four

**Exact scope:** ordinary real DIRK order 14, width 19, full E11, the original E7→E8 double gain M6, actual k=z=2, all numerical q pools zero, f5=4, and **U_f⊂F4**. This excludes both F4=U_f and full F4=U_f+Rw, regardless of whether the second reverse core clock θ is a head label, and whether θ is an endpoint. The saturated escaping f4=2 chart and nonzero-pool charts are separate. No unrestricted stage bound is asserted.

Use the [original seven-label/unmatched theorem](../dirk14-m6-two-two-zero-pool-seven-labels-unmatched/README.md), §§1–3. It binds the true F5,F6,F7=U_f+wP₁,U_f+wP₂,U_f+wP₃ (Pⱼ means degree ≤j), actual d,e spanning U_r with e clock-local at θ, the literal endpoints, and

    B∞ = Ann U_r = P₇(c) ⊕ U_f ⊕ wP₆,
    E8 ∩ B∞ = B₈ = P₇(c) ⊕ U_f ⊕ wP₄,
    E9 ∩ B∞ = B₉ = P₇(c) ⊕ U_f ⊕ wP₅.

Thus B∞ is a **clock-invariant linear space** with local traces span(1,U_f,w), not assumed to be a coordinate algebra at θ. Write G=xD with D=L₇′/56 (shifted Legendre); its roots are 0 and six distinct roots of D in (0,1). The seven actual head labels are precisely these fixed G-roots. On every G-root the actual pooled ordinary b separates the local unit from the local span of U_f,w. Outside this fixed grid, the whole physical block indicator belongs to U_f. At 1 this applies to the **preterminal** physical block only; the marked literal terminal is separate, last, e_s=G(c)+u_s. All pure U_f and w values vanish at the literal endpoints.

## 1. Only the off-θ masks need to be actual indicators

For local u,u′∈U_f at r≠θ, their coordinatewise product lies in true F8 by U_f⊂F4. It kills d by true grade and e by support, hence belongs to B₈. In its decomposition p(c)+u₀+wR with p∈P₇, the latter two terms are actual F8 because wP₄ is paid by F7 and its clock advance. The genuine order conditions give ∫₀¹pT=0 for T∈P₅; the two literal endpoints give p=x(1−x)S with deg S≤5. Take T=S to get p=0. The remaining head multiplier R vanishes at the six or more other head labels by local Euclidean w⊥U_f. Thus the product belongs to local U_f. Products at distinct labels vanish. The resulting finite coordinate algebra **at r≠θ** is spanned by disjoint indicator masks, as follows by choosing a generic vector distinguishing the distinct nonzero coordinate evaluations, then polynomial interpolation at those values and 0 with zero constant term.

For local u at r≠θ, uw∈F9 and again kills d,e by grade and support. Its B₉ decomposition has a scalar p∈P₇ with zero literal endpoint values, orthogonal to P₄ since the other terms have true grade ≤9. Thus p=λ(L₅−L₇). Multiplying by (c−r) is literally zero and its scalar part in B∞ is the remainder of (x−r)p modulo (x−1)G: indeed (C−1)G(c)=−(C−1)u_s∈U_f, and the head term after multiplication still has degree ≤6. The remainder is zero by directness. At each proper D root a, the shifted derivative and three-term identities give

    (L₅−L₇)(a) = (13/6)((2a−1)²−1)L₇(a) ≠ 0,

using L₆(a)=(2a−1)L₇(a) and the simplicity of L₇. There is a proper D root different from r, so λ=0. (The exact coefficient replay also tests this nonvanishing.) Then the head multiplier of degree ≤5 vanishes at the six or more remaining labels. Therefore uw∈U_f. Since coordinate multiplication by u is symmetric and preserves U_f by the preceding calculation, uw is also perpendicular to U_f; it is zero. In particular at an off-θ head label, every supported pure mask has w=0.

This proof does not use w², a signed-class split, or any inference about multiplication on the exceptional block θ itself.

## 2. Remove the true core with its earliest local pivots, paying the actual low grades

At each clock choose the earliest independent evaluations on local U_f and let Q project into U_f by matching the values at those pivots. This is causal: each evaluation belongs to the span of the pivot evaluations already seen at that coordinate. It commutes with C. Let π take the nonpivot coordinates of I−Q, and E insert zero values at removed pivots. Then Eπ=I−Q and πE=I. In original retained chronology N=πAE is lower triangular, with clock X. Put β=π1 and w′=πw; thus πp(c)=βp(x). The raw lift of w′ is w−Qw, not assumed equal to w at θ. At a G-root the two retained local profiles β,w′ are independent: a dependent pair would make the same linear combination of the original unit and w belong to the local U_f, contrary to ordinary b separating the unit and w orthogonal to U_f. At any retained non-grid/nonterminal block both profiles are zero, since the whole nonterminal unit belongs to U_f and w is absent. At 1, all preterminal coordinates are zero in both but the literal terminal has β=1, w′=0. At a head label r≠θ, the disjoint actual masks in §1 and w vanishing on them give β=1 on all nonmasked retained rows and β=w′=0 on all retained masked rows.

Here is the entire low error budget used after this projection. With Jp(x)=∫₀ˣp(t)dt, for scalar input deg p≤4,5,6 one has

    N(βp)−βJp = π(Ap−Jp)−πA Qp ∈ w′P₁,w′P₂,w′P₃,

respectively. The primitive errors have true F5,F6,F7 grade, and the compensation A Qp is genuinely F5, since Qp∈U_f⊂F4. Likewise

    N(w′), N(w′ x), N(w′ x²) ∈ w′P₂,w′P₂,w′P₃,

using w,Cw actually F5 and C²w F6, with all Q corrections in F5. On the compensated inputs of grades four or five used in the cut (anchored scalars, or their differences with w′ or w′(x−a) in grade five), the commutator K_N=XN−NX−N² has pure caps w′P₂ or w′P₃. Indeed

    K_N = π(CA−AC−A²)E + πAQA E.

The lifted inputs remain in the stated actual grades by U_f⊂F4. The true first term is pure in F6 or F7 by the cancellation xJ−Jx=J² on its scalar part. The correction is actual F5 after the final A. The proof uses only these real low grades, not F8 equality. In particular every tested input, every one-step result needed inside the commutator, and the displayed outputs all lie in the block-local span of β,w′.

## 3. A causal two-profile compression, including the exceptional θ

Let V be that numerical block-local span inside the retained space. At each label take the earliest independent evaluations on the corresponding V block. The list has exactly two evaluations at each G-root, just the literal terminal at 1, and none at any other clock. Let P take these pivot values and L lift by the uniquely matching vector in V. P L=I and L P is identity on V. Both maps are causal in physical chronology: the value on any coordinate is a linear combination of the already seen independent evaluations at that clock. They commute with the respective clock operators. The matrix T=P N L is lower triangular.

All the tests from §2 survive as **matrix identities on these particular inputs**, not a claimed change to the nonlinear RK tableau. For g∈V, T P g=P N g. For the commutator inputs, N g and Xg also belong to V, so T² P g=P N² g and T XPg=P NXg. This explicitly justifies the second advance; it is not an assumption of invariance of V for arbitrary inputs. The bounds descend with Pβ,Pw′ and the same polynomials.

For the two chosen sites of a G-root, write their scalar/head pairs as (b₁,h₁),(b₂,h₂), in physical order; their determinant is nonzero. Apply a real lower triangular change of basis supported on these two same-clock sites, acting by similarity on T and in the same manner on the profile columns. It commutes with the clock and preserves exact bounds and chronology. Its construction is:

* If h₁=0, b₁≠0 and h₂≠0. Scale the first pair to (1,0) and add a multiple of it to the second to make the second scalar coordinate 1. The first is clean and the second active.
* If h₁≠0, subtract h₂/h₁ times the first pair from the second. The latter is now scalar-nonzero and head-zero; normalize it to (1,0). Normalize the first scalar coordinate to 1 if b₁≠0; otherwise leave it 0. The first is active and the second clean.

All these row changes use an earlier coordinate only, even when labels interleave. On an off-θ head label the proofs of §1–2 ensure b₁≠0 whenever h₁≠0. So all proper active rows are ordinary (scalar coordinate 1), except possibly the single active site at θ with scalar coordinate 0. The only other site silent on anchored scalar input is the active numeric zero. Every proper clean is at a D-root, even the **transformed** clean at θ, whose primitive still evaluates at that fixed clock. Neither the original b nor q is transformed: this is a linear chronological test bank, not a physical stage deletion or assertion about individual weights. In particular no coordinate algebra or raw class collapse was needed at θ.

The clean site at zero has zero input and first advance for all the anchored tests, including the pure head cap there, so it may be omitted from those causal computations. Keep the active site at zero. There are seven distinct active labels before the literal terminal. At most two are silent on anchored scalar tests, and all proper ordinary and proper clean sites are fixed D roots. This supplies precisely the guard of the paid fourth/fifth test.

## 4. Exact proper fifth contradiction

The [invariant fourth source, §§3–4](../dirk14-m6-one-reverse-two-forward-zero-pool-invariant-fourth-exclusion/README.md#3-the-actual-fourthfifth-degree-cuts) uses exactly this linear input: lower triangular matrix, the three primitive caps, three head advances, two commutator caps, at most two scalar-silent active sites, and the literal terminal later than the first five retained rows. None of those sections' divided-difference equations uses the earlier proof's specific extra active label or weighted-class geometry. The preceding exact operators therefore pay every required low input and successive advance, including when the second reverse clock is active. All these tests do not address the unmatched E8 extra direction.

The first possible proper clean cannot occur through fourth by the three head advances on distinct earlier active labels. The remaining prefix options after the actual fourth/fifth cuts are exactly: four ordinary active then a clean repeat of the fourth; or three ordinary active, the sole prior silent active, and a fresh proper clean or active fifth. With V₃ the first-three proper hull and t a distinct proper root, the clean alternatives require J[x(x−t)V₃](t)=0 or J[xV₃](t)=0. The fresh active alternative requires dependence of J[xV₃], xJ[xV₃], J[x²V₃] at its first three proper roots. These are the fixed nonvanishings recomputed by the pinned exact replay, with no specialization of an unknown tableau coefficient. Thus all allowed options fail and the scoped original M6 cell is impossible.

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The replay checks the two public input manifests and the fixed exact arithmetic at four split primes; no Lean theorem or unrestricted bound is claimed.
