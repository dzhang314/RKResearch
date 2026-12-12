# DIRK14: early physical pair completions force the exact Lobatto parameter

## Statement

Consider a normalized real width-twenty DIRK14 tableau, with genuine ranks (e6,e7,e11,e12) = (12,15,19,20), the seven physical opposite-q pairs of the normalization, eight nonzero ordinary weights, and a weighted literal origin class. The eight weighted clocks are distinct and the literal first raw is ordinarily weighted, at clock zero. The ordinary weight of a class means its b weight; q is the adjoint generator specifying the seven pairs. A class has physically appeared in a prefix if either of its raws, or its unique exterior raw, is in that prefix. A pair is complete if both its raws are in the prefix. Count a completed pair regardless of whether it has an ordinary weight, including the origin pair if present. The seven pair clocks themselves are distinct.

For k in {4,5,6}, if a physical prefix has exactly k distinct nonzero ordinarily weighted classes that have appeared, then it has at most k−4 completed pairs. In particular, no pair is complete before the fifth proper weighted-class debut. Here “proper” means nonzero, not “in the open unit interval”. This addresses, among others, every first-weighted repeat with precisely four proper weighted classes through it, including completion of any earlier one, not just a repeat of the fourth. There is no hypothesis on the first three defect values, exterior ghost positions, which projected mask is invariant, number or placement of weighted exterior singletons, signs of weights, or literal terminal clock. This is not an unrestricted bound beyond 20–21.

**Proof idea.** Each completed pair imposes one zero on a quadratic.
If too many pairs have completed, the available traces are just large
enough to contain the scalar primitives constructed below. They must
then include the ordinary null vector. The primitive interpolating
that vector has a double zero at zero and is orthogonal to every
polynomial of degree at most five. This forces the Lobatto parameter,
already excluded in this chart.

## 1. The actual grade-eight trace and its physical prefix

Write c for the clocks, C for their diagonal matrix, and Jp(x) = integral from 0 to x of p(t) dt. The normalized mask theorem supplies a vector h in F6 with unequal values on the two raws of every pair, and the indicators of all unweighted physical classes collectively span K contained in F7. The latter includes every unweighted class because the literal first class is weighted. The ordinary weight count is eight and all eight weighted classes have distinct clocks. An unweighted class may still share a numerical clock with a weighted class; it is compensated only on its own indicator. A weighted origin pair with both raws in the prefix is not part of K; both its inputs vanish at x=0.

For f in the genuine F8, the seven q-weighted pair profiles of f annihilate the degree-at-most-three polynomials at the seven distinct pair clocks, since M5 = q P3(C) annihilates E8. This profile space has dimension three by Vandermonde. The three vectors h, Ch, C²h lie in F8 by the true clock-grade inclusion, and their profiles span it: each profile entry of h is nonzero, so the three polynomials 1,x,x² are independent on those seven labels. Thus f = S(C)h + f0, where S has degree at most two and f0 has equal values on the two raws of every physical pair. Both terms and f0 are in F8.

The value of every F8 vector at the literal first raw is zero, and its ordinary moments against degrees 0 through 5 vanish. Let R be the seven distinct nonzero ordinarily weighted clocks, B_s the one nonzero physical b weight at s, and W_m(x) = product over t in R of (x−t). Set

    v_0 = 0,     v_s = 1/[B_s W_m'(s)]  (s in R).

All these denominators are nonzero. Lagrange interpolation, by reading off the coefficient of x^6 of a polynomial of degree at most five, gives sum over s of B_s v_s s^j = 0 for 0 ≤ j ≤ 5. This nullspace is one-dimensional by the same Vandermonde rank count. Therefore the remainder f0 is λ v_s on the weighted raw of each class at s, and also on its unweighted helper if it is a pair, since f0 has equal values on both raws. On any entirely unweighted pair only equality of the two f0 values is needed. This derives the required trace directly on original raws, not an assertion about a pooled tableau or equality of whole grade spaces. No Christoffel–Darboux normalization is needed.

Fix a proposed prefix and let S0 be its set of k nonzero weighted-class clocks. Put P(x) = x times the product of (x−s) over s in S0. For every p = P V with deg V ≤ 6−k we have deg p ≤ 7. To compensate p(c), subtract Qp, the sum over all unweighted classes of their indicators multiplied by p at their own clock. Thus Qp belongs to K ⊂ F7. This is a full-class vector even when a class is only partially present in the prefix. The input p(c)−Qp vanishes at every actual row of the prefix, including any origin helper, weighted-class helper, later-created unweighted-class peer that is present, and any exterior ghost. Values outside the prefix do not affect its A-output because A is lower triangular, even with nonzero diagonal. The actual vector

    f = Jp(c) − A(p(c)−Qp)

lies in F8 by the true degree-seven primitive rule and AK ⊂ F8. At every row of the prefix f equals Jp at its actual clock. No coordinate compression is used.

If a pair of clock σ is complete, these two f values are equal, and the two f0 values are equal. Their difference is therefore (h_i−h_j)S(σ)=0. It forces S(σ)=0, equally for a weighted pair, a wholly unweighted pair, and an origin pair. This uses only physical membership and the paid h difference, not v at an unweighted clock.

## 2. A primitive interpolates the ordinary null vector

Select one actual row from each of the k nonzero weighted classes in the prefix. Evaluation of the primitives J(P V) on these rows is injective in V. Indeed a kernel primitive has degree at most eight, and it and its derivative vanish at each of k+1 different clocks (zero and all s in S0); 2(k+1)>8. The image dimension is 7−k.

If there are at least k−3 completed pairs, choose k−3 of their distinct clocks. The space of quadratic S that vanish at those clocks has dimension 6−k, before taking its possibly smaller trace multiplied by h. From §1 the primitive image lies in this trace plus the line spanned by v restricted to S0, so the containing space has dimension at most 7−k. The inclusion is equality of these finite-dimensional trace spaces, and this containing space includes v|S0 by definition. In particular there exists H = J(P V), with deg V ≤ 6−k, such that H(s)=v_s for all s in S0. It is nonzero since each v_s is nonzero. There is no division by any h entry or by a newly inferred determinant here.

## 3. The interpolating primitive forces θ = −1

Use shifted Legendre polynomials L_n with L_n(1)=1 and J_n(x)=(L_(n+1)(x)+L_n(x))/(2x). The seven-clock hull is (up to its fixed nonzero leading scalar) W_θ=J_7+θ J_6. Thus W_m is its monic normalization, and ∫_0^1 x W_m(x) U(x) dx=0 for deg U ≤ 5, also by the ordinary degree-thirteen quadrature.

Let T(x) be the product of (x−t) over the omitted clocks t in R minus S0, so deg T = 7−k and P T = x W_m. If T(1)=0 then W_θ(1)=1+θ=0, giving θ=−1 already. Otherwise for every U of degree at most k−2:

1. ∫_0^1 H(x) T(x) U(x) dx = 0. The product degree is at most 8+(7−k)+(k−2)=13, so use the original ordinary quadrature. The origin term is zero because H(0)=0; omitted terms are zero by T; selected values are v_s. The resulting sum is the ordinary null relation for v against T U of degree at most five.
2. ∫_0^1 H(x) [(x−1)T(x)U(x)]' dx = 0. The boundary terms vanish at x=0 by H(0)=0 and at x=1 by the displayed factor. Indeed H'=P V, so the remaining integrand is x W_m(x) (x−1)V(x)U(x), with multiplier degree at most 1+(6−k)+(k−2)=5.

Both test families have degree at most five. The first is exactly the kernel of evaluation at the 7−k omitted roots in the polynomials of degree at most five. At such a root t the second family takes values (t−1)T'(t)U(t), with nonzero multiplier by T(1)≠0 and distinctness. Since k−2 ≥ (7−k)−1 for k ≥ 4, U can prescribe all omitted values independently by interpolation. Hence the two families span all polynomials of degree at most five. In particular H is orthogonal to all those polynomials for usual integration on [0,1].

For an explicit comparison polynomial let H*(x)=∫_0^x t L_7'(t) dt. It has degree exactly eight, with nonzero leading coefficient from the leading term of L_7, and has a double zero at zero. H* is also orthogonal to polynomials of degree at most five: for such a test F, take its primitive Q with Q(1)=0. Two integrations by parts, with boundaries zero first from H*(0)=0 and Q(1)=0 and then from the x factor and Q(1)=0, give ∫ H* F=∫ L_7(x)(xQ(x))' dx=0. The final test has degree at most six. After matching the degree-eight coefficients of H and H*, their difference is x²R with deg R ≤5. Testing with R gives ∫ x²R(x)² dx=0, so R=0 over the reals. Since H≠0, H'=a x L_7'(x) for a nonzero real a. Equivalently directly integrate H against [(1−x)F]' and use uniqueness of the degree-six orthogonal polynomial for x(1−x) dx.

At any selected s≠0, H'(s)=0, hence L_7'(s)=0. The shifted Legendre derivative identity and three-term recurrence give L_6(s)=(2s−1)L_7(s)=L_8(s). Here L_7(s)≠0: otherwise L_6(s)=0 and the recurrence descends to L_0(s)=0, impossible. Thus J_6(s)=J_7(s)=L_7(s) and W_θ(s)=0 yields θ=−1. The independent exact-Lobatto theorem below excludes this parameter for precisely this literal-origin chart without any requirement on the literal terminal clock. This proves the claimed prefix restriction. For prefixes with fewer than four proper weighted classes, use the already verified grade-seven no-completion theorem of the rank-five mask; it is not a result of the new dimension argument.

## Consequences and strict scope

- Up to but not including the fifth distinct proper weighted debut: no completed dirty pair. Up to but not including the sixth: at most one. Up to but not including the seventh: at most two. At the kth debut the chosen proper class has only just first appeared, so it is not itself a completion.
- A first nonorigin physically weighted raw which completes any dirty pair must see at least five proper weighted classes by that raw. This includes the proposed repeated fourth configuration and is not limited to repeats of clock four. Completing the origin pair counts as well, whether or not the next weighted raw has appeared.
- The prerequisites are the normalized width-twenty ranks, eight distinct ordinary weights and literal weighted origin. The proof allows both m=1 and m=2, invariant or noninvariant available masks, and all legal ghost chronology. It does not decide late first-weighted raws, other scalar hulls, other rank windows or unweighted literal origin. The general real DIRK14 gap remains 20–21.
- The proof uses the real positive polynomial Gram only in §3 and the published real Lobatto exclusion. It assumes no sign of any RK weight nor that any selected or omitted clock lies in [0,1]. All integrations in §3 are over [0,1]; prefix primitive values are values of a polynomial at arbitrary real clocks. No finite-field tests, arithmetic sweeps, or new compiler runs are involved. The previous tentative γ screen is unnecessary.

## Immutable direct prerequisites (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization	976d19c7295509f0c0dd3a4c99bdac045d7e9674d1fa8fc3aae06d38f8eebf8e
dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix	ceb889494da6aefe56c68893e7f271ee5c7ee512cee38f5e1ef9b3973cb79d5b
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology	4e4385ad36a17f8b4ba37f692a160ae14456eeffa9e578bfa9bd5ef5c2f30a45
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-exact-lobatto	c5cd9c0463b1084218995949a6318be0c242eec5353436fed1cc47e557031016

Exact citation locations: max-escape §1 for M_j=q P_(j−2)(C) and original grades; mask prefix §§1,3 for h, K and actual scalar primitive advances; parametric chronology §§1,2 for eight weighted distinct clocks (via its named parent), literal weighted origin, hull and grade-eight ordinary moments; exact Lobatto theorem's opening for exclusion with no terminal clock assumption. The projected F8 parent (finite-parameter-spectrum, §1, manifest 07cf13efc0963fdc8cf955910e73f6cf4c657f2f686666dd33868282ac24d2e0) is corroboration; §1 above rederives the needed facts on both actual raws rather than using an extra dependency.
