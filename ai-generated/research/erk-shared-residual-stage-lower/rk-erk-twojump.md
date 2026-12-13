# Two new defect dimensions from seven separated polynomial columns
*Written proof, 2026-12-13. The local lemma and applications were independently reviewed. Not formalized in Lean.*

## Local lemma

Let K be a field of characteristic zero or >12. A is strictly lower triangular, c=A1, C=diag(c), J the formal primitive based at zero. Suppose U⊂V are nested subspaces of the stage space satisfying
1. U and V vanish at stage one;
2. AU, CU⊂V; and (JP)(c)−A P(c)∈V for all P of degree ≤5;
3. P↦P(c) mod U is injective on polynomials of degree ≤6.

Then dim V−dim U≥2.

### Eliminate the earlier defects, keeping the SAME new direction for both operations

Choose pivot coordinates of U by scanning stages in order and keeping a coordinate if its restriction to U is independent of the previously kept ones. For any vector, subtract its unique U representative matching it on the pivots, then drop those pivots; call the resulting map π. Let ι insert zeros at pivots. Then ker π=U, πι=I, and every coordinate of π is the corresponding nonpivot coordinate minus a combination of earlier pivot coordinates. The first coordinate is retained, unchanged.

Write L(P)=πP(c), X the diagonal of retained abscissae, B=πAι strictly lower triangular. Write P(c)=ιL(P)+w, w∈U. Then for deg P≤5:
    L(xP)−XL(P)=πCw,
    L(JP)−BL(P)=π((JP)(c)−AP(c)+Aw).
Both right sides belong to πV. We do NOT assume that A or C acts on the quotient by U.

The rows of L have rank seven on degree ≤6. Scan them chronologically, keeping an independent basis and replacing any omitted predecessor on the right side of BL(P) by its earlier-row expression. This preserves strict triangularity, leaves X diagonal, and restricts both right sides by the same coordinate projection. From now on L has seven independent rows. Indices 1,…,7 refer to these chronological retained nonpivot rows, not the original physical stage numbers. For each retained i the corresponding row of X is still multiplication by its own physical abscissa x_i; only the strictly earlier terms of B required substitution. No two abscissae have been assumed distinct. Suppose dim V−dim U≤1. Then the restricted right sides lie in one line spanned by u (possibly both zero). The second component u₂ cannot vanish: otherwise L₂(xP)=x₂ L₂(P), so L₂ is a nonzero multiple of evaluation at x₂≠0 by independence from L₁=evaluation at 0. But L₂(Jx) is zero by the second equation and strict triangularity, impossible. Normalize u₂=1.

### The two recurrences

Write h_i(t)=Σ_{k=0}^6 L_i(x^k)t^k/k!, and h=h₂. These seven jets are independent, h₁=1. All equalities of jets are modulo t⁷; all equalities of derivatives are modulo t⁶. For i≥3 let M_i=h_i−u_i h, and U_i=u_i(x_i−x₂), with x_i the retained abscissa. Subtraction of u_i times row two gives
    M_i' = x_i M_i + U_i h                              (A)
    M_i ∈ K + t span(1,h,M₃,...,M_{i−1}).             (B)
For (B), multiply the primitive recurrence by t: t·J exp(tx)=exp(tx)−1 as a polynomial identity modulo t⁷.

Write M₃=r+a t+b t h. If b=0 then a≠0 by independence, and (A) makes h affine through degree 5 (U₃=0 is impossible by comparing coefficients). This is impossible by the low-degree induction below, which allows a free degree-6 coefficient. Thus b≠0. Set f=h+a/b, δ=a/b, c₀=x₃. Then M₃=r+b t f, and
    t f'=(λ+c₀t) f+μ,  λ=U₃/b−1,  μ=(c₀r−U₃δ)/b.       (C)
Thus (k−λ)f_k=c₀ f_{k−1} for 1≤k≤5, for coefficients f_k=[t^k]f.

**Degenerate cases.** If f₁=f₂=0, induction shows every jet h_i is affine through degree 2: given this for earlier rows, (B) implies [t³]M_i=0; comparison of [t²] in (A) then gives [t²]M_i=0 if x_i≠0, and [t] gives it if x_i=0. This contradicts spanning. Hence one of f₁,f₂ is nonzero. If c₀=0, (C) forces f through degree 5 to be a constant plus one monomial of degree 1 or 2. The degree-6 coefficient is free, not assumed zero. In either this case or the earlier b=0 case, h has no coefficients in degrees 3,4,5, so all jets have zero coefficients in degrees 4 and 5: inductively (B) makes degree 5 vanish, so (A) at degree 4 (or degree 3 if x_i=0) makes degree 4 vanish. Again impossible.

### Row four

Now c₀≠0; (C) implies f₂,f₃,f₄,f₅≠0. If
    P(t)+Q(t) f(t) = 0 mod t⁶, deg P≤1, deg Q≤2,
then comparison at k=2,3,4, divided by f_k, gives the polynomial
    Q₀+Q₁(k−λ)/c₀+Q₂(k−λ)(k−1−λ)/c₀²=0
at three distinct k. Thus Q=P=0. This does not require dividing by k−λ.

Write M₄=s+d t+e t f+g t² f. Substitution in (A) using (C) gives the identity P+Q f=0 with
    P=d+e μ−x₄s+U₄ δ +(g μ−x₄d)t,
    Q=(1+λ)e−U₄+((2+λ)g+(c₀−x₄)e)t+(c₀−x₄)g t².
All coefficients vanish. If g=0, independence requires d≠0, forcing x₄=0, then e=U₄=0, hence d=0. So g≠0, x₄=c₀, λ=−2 and d=g μ/c₀. Now f₀≠0, μ=2f₀, f_k=μ c₀^k/(k+2)! through degree 5. Thus
    t² f=μ (exp(c₀t)−1−c₀t)/c₀² mod t⁷.
The first four jets span precisely 1, f, t f, exp(c₀t).

### Row five

Rescale the variable to c₀t and f by μ to make c₀=μ=1. Equation (A) becomes M₅'=x M₅+U(f−δ) with rescaled constants, and (B) says
    M₅=s+d t+u t f+v exp(t)+w t exp(t).
(The t² f term has been absorbed.) Compare powers k=2,3,4,5 of (A) using (t f)'=1+(t−1)f. Multiply each coefficient by k!(k+1)(k+2):
    −(u+U)+u(1−x)(k+2)+[v(1−x)+w+w(1−x)k](k+1)(k+2)=0.
This cubic has four distinct roots. Evaluation at −2 and −1, then coefficient comparison, gives
    U=−u, u(1−x)=0, v(1−x)+w=0, w(1−x)=0.
If x≠1 this gives u=U=v=w=0 and (A) forces d=0. If x=1 it gives w=0 and (A) likewise forces d=0. Both contradict independence. This proves the lemma.

## Application to ordinary and weighted ERK

Base: ai-generated/lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md.
Use its definitions F_j of zero-polynomial pairs through grade j; each vanishes at the first stage. For weighted order r, shift m, (m+r)! nonzero in a field, q=floor(r/2). If r≥12 then q≥6. The section 'The two polynomial calculations behind the count' gives separation through q by the anchored moment matrix and F_j⊂F_{j+1}, AF_j+CF_j⊂F_{j+1}. For 5≤j<q, set U=F_j, V=F_{j+1}. The primitive deviations of polynomials of degree ≤5 belong to F₆⊂V by construction; degree ≤6 monomials are independent modulo F_q and hence F_j. The local lemma applies at every such j.
'Why a separated explicit stage algebra has dim F₅≥5' supplies f₅≥5, so f_q≥5+2(q−5)=2q−5.
'The reverse rows and the five-stage impossibility needed below', equation (1), gives
    s≥ceil(3r/2)−2+f_q−(q−1)≥ceil(3r/2)+q−6=2r−6.
[Arithmetic check: for odd r=2q+1, RHS=3q+2+q−6=4q−4=2r−6.]
For any nonzero commutative unital ring with ordinary rooted order p≥12 in denominator-cleared form, the tall-tree identity makes p! invertible, so any maximal-ideal quotient has characteristic 0 or >p. Specialize m=0,r=p there. There is no claim about free-module ranks over the ring.

p          12 13 14 15 16 17 18 19 20
new floor  18 20 22 24 26 28 30 32 34
HEAD ring  18 20 21 23 25 27 28 30 31
HEAD real  19 20 21 23 26 27 29 30 32
These are consequences of the written lemma, not a Lean result. The stronger asymmetric and reverse counts are developed in the companion notes. Established endpoints and special-case certificates are retained.

## Replacement width-18 coverage diagram over ℝ

Use the existing field stage floor s≥18 and restrict attention to hypothetical s=18. In namespace RKResearch.Certified.Graded.ERK12.WidthEighteen, module ERK12WidthEighteenSharpReal, source ai-generated/research/erk12-eighteen-native-real-sharp-complete/ERK12WidthEighteenSharpReal.lean:
    strict, HasOrder 12 → actual_real_width_eighteen_minimum_pure_ranks → (f5,f6)=(5,6)
    strict, HasOrder 12 → separation through 6 → local lemma → f6≥f5+2
These two lines are incompatible. The first is a native source endpoint with pinned Lean 4.36 receipts; the second is a written proof. This does not upgrade 19 over ℝ to a new numerical floor, nor does it transfer the real rank-seven exclusion to arbitrary fields.

Fallback, using only pre-existing results: module ERK12WidthEighteenMinimumComplement in ai-generated/research/erk12-eighteen-native-minimum-complement/ERK12WidthEighteenMinimumComplement.lean has actual_real_width_eighteen_remaining_branches_of_sharp with argument actual_real_sharp_width_eighteen_false strict ho (module above). This yields (5,6) and the four disjoint branches. The written field theorem ai-generated/research/erk-written-even-literal-all-fields/README.md rules out the literal e_t∈E₆ by f₆≥f₅+2 there, independent of all support assumptions. Equivalently, one may use the characteristic-zero only version in erk-written-even-literal-midpoint-rank-jump. The remaining inputs under rank (5,6) and last active stage t, each over ℝ with strictness and HasOrder 12, are:
  (i) firstSeed≠0;
  (ii) firstSeed=0, e_t∉E₆, H₅=H₆;
  (iii) firstSeed=0, e_t∉E₆, dim H₅<dim H₆, F₆⊆ghostSpace b.
Here H_j=F_j∩ghostSpace b. The growing-visible branch was already natively excluded. Prior written coverage lives in ai-generated/research/erk12-eighteen-real-coverage-join/PROOF.md. No prior snapshot should be rewritten.
