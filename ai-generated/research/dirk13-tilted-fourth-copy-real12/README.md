# An actual real 17-stage DIRK of exact order 12 with thirteen live labels and a nonintegrated old weight

**This is an order-12 witness in a physically new DIRK13 testbed, not an improvement of either unrestricted stage bound.** All thirteen distinct scalar labels have nonzero weights: the old origin, the copies a,−5a/3, the deliberately *nonintegrated* old site s=−a, and all nine new sites. Its old weight at s is approximately 0.250084387170. The first genuine order-13 defect is the single tree `c⁶ A(c⁵)` under the output, not a failed modeling assumption.

## Actual source and scalar data

Take a=−3/8 and the [literal normalized eight-old DIRK/decoder](../dirk13-two-free-copy-eight-bank/README.md) at r=−5/3; scale its matrix by a, decoder row k by a^(−k). Let B=X(X−a)(X+5a/3), s=−a, B4=(X−s)B, F=B², sigma=F', ell=[X⁵]D. The old rows at 0,a,−5a/3 are genuine integrated copies. The old row at s is a genuine **value copy for every input**, but its physical row is

    A_old,s = J_s D + τ ell,     τ=(71/264) a^6 ≠ 0.

`geometry.py` checks both last identities on all eight columns, not just the rooted-tree sample. The scalar data use the reflected variable Y=L(1−X), L=20. In reverse order the nine new clocks are Y=0,1,−4/5,1/3,1/12,−37628/9585 followed by L times the **three increasing real roots** of the rational cubic T in `geometry.json`. In the coordinate v=Y/L the roots are isolated in (159/1000,160/1000), (856/1000,857/1000), (1098/1000,1099/1000); all are simple and avoid the six early and four old labels, by exact Sturm arithmetic. Put the original four old weights on the physical slots 0,5,7,6 respectively (zero-based). All weights are the ordinary cardinal integrals on these **thirteen** distinct scalar labels, exact through degree 12; every other old weight is zero.

For the monic full nodal hull Ω(v), let H_i=∫Ω(v)/(v−v_i)dv from 0 to 1. Write T=c_T times its monic version, and Q for the affine polynomial in the JSON. Define g_i=v_i Q(v_i)/(c_T H_i), including g_0=0. The five exact rational contacts in `geometry.py` recover the previous [seven-read causal reverse prefix](../dirk13-twelve-live-label-real12/README.md); they come from solving five linear equations in the four cubic coefficients and the constant term of a monic affine Q. With w the nine new weights and G=w g, `w_i=H_i/Ω'(v_i)` implies, on all eight proper clocks, `G_i B4(x_i) D8'(x_i)` is a nonzero scale times Q(v_i). Thus G annihilates B4 P5 (only P4 is needed for this order-12 proof). The use of a rational cubic rather than fitted floating-point nodes is essential to exactness.

## Actual tilted extension

On the nine new coordinates set

    (A z)_new = E J D z_old + V ell(z_old) + N (z_new−E D z_old),
    c0 = −F(s)/τ,     V=(N sigma−F)/c0.

Thus a real nonzero V is present and the extra old distortion must be paid. For degree-five pure integrand ηX⁵ from a size-six tree, the old decoder discrepancy is alpha sigma as in the source packet. Its primitive on the weighted sites is the exact monomial plus `[η+(c0−6)alpha] V`, extending V by τ at s and zero at the other old-weighted sites. This works at s as well because sigma(s)=0, F(s)=−c0τ, and the physical old row has the displayed tilt. Through size six all thirteen live stage input profiles are pure.

`actual-release.py` gives the full 17×17 lower triangular tableau by exact formulas at the bracketed roots. In reverse new chronology write Ahat=L diag(1/w) Nᵀ diag(w). Its seven prescribed reads are

    Ahat 1=Y, Ahat Y=Y²/2, Ahat Y²=Y³/3+g,
    Ahat Y³=Y⁴/4+g P1, Ahat g=g Q1, Ahat Y⁴=Y⁵/5+g P2, Ahat(Yg)=g Q2,

where each error polynomial of degree j is interpolated at the first j+1 proper reverse sites. The rational early compatibility of **all seven** reads is replayed symbolically; the degree-five monomial used to choose some early taps is not asserted as an eighth global adjoint. At reverse rows 6,7 take the first seven source columns and solve these seven reads. At row 8 (the last reverse row) use all nine taps: in addition to the seven, use the readings of Y⁵ and Y²g to enforce the two scalar equations

    sum_new w_i sigma_i [(Ahat Y⁵)_i−Y_i⁶/6]=0,
    sum_new w_i sigma_i [Ahat(Y²g)]_i=0.

Exactly one summand remains to be adjusted in each. The nine-feature matrix is nonsingular, and the last w_i sigma_i≠0, as verified with outward-rounded intervals. The physical first old column and every diagonal are included literally; the old second diagonal is a/8, so this is an ordinary DIRK, not ERK or strict SDIRK. The true last forward clock is exactly 1.

## Why all rooted conditions through twelve hold

Let P=τ B/B(s), v=V−P on new rows, with v=0 at all four old value copies. Then sigma is a multiple of B4 of quotient degree one and F+c0 P is a multiple of B4 of quotient degree two. The latter uses F(s)+c0τ=0. The seven reverse reads, G⊥B4 P4, the two extra scalar equations above and scalar integration by parts give

    sum_all b V X^k=0 (0≤k≤5),     G·[v X^k]=0 (0≤k≤2).

The old term in the first display is **b_s τ s^k**, not zero. For the first display compare `(Ahat Y^k)·w sigma` with `Y^(k+1)·w sigma/(k+1)`. Since every old sigma value is zero and only the old F(s) can be nonzero, integration by parts and c0=−F(s)/τ give precisely the stated full signed moments. k=5 is the final extra scalar equation. For the second display, compare Ahat(Y^k g) against sigma; its other term F+c0 P is already killed by G after multiplication by any Y^k, k≤2. k=2 is the other extra equation. The numeric replay checks the same identities independently on the assembled matrix.

For an elementary input phi denote its new residual by Z=phi_new−E D phi_old. The physical sizes 7,8,9 lie respectively in

    R7=B4 P2+span(v),
    R8=B4 P3+v P1+N R7,
    R9=B4 P4+v P2+span(1,X) N R7+N R8.

Here v P_j means the vectors v times degree≤j polynomials. At size seven nonunary products use only pure primitives, while unary size-six primitives carry the explicit single V above. Replacing V by P cancels the decoded residual at all four point copies, including the tilted physical primitive at s; the remaining degree≤6 polynomial is divisible by B4. At sizes eight and nine at most one child has size ≥6. Multiplication by the remaining low children gives scalar monomials. In a primitive of any input z, replacing V by P leaves precisely an ordinary polynomial remainder after subtracting the decoder; it vanishes at the four point copies by their true rows, so only v ell, N Z and the stated B4 terms remain. This proves the inclusions without assuming order twelve.

On a full physical output let L_j(z)=sum b(1−c)^j z. Signed IBP gives L_j(Az)−L_(j+1)(z)/(j+1)=D_j·Z, D_j=Nᵀ(w(1−x)^j)−w(1−x)^(j+1)/(j+1) for the relevant j≤5. This cancellation uses the full scalar V moments, hence includes b_s. D0=D1=0, D2 is proportional to G, D3 and NᵀG lie in G P1, while D4 and Nᵀ(YG) lie in G P2. Thus G kills R9, D3 kills R8 and D4 kills R7: apply those adjoints successively, using G⊥B4 P4 and Gv⊥P2. For inputs of size≤6 the corresponding weighted primitive equality follows from physical purity or the scalar V tests. Finally induct on rooted size for all weighted L_j with size+j≤12. Two children of size≥6 already require root size≥13, so every allowed tree is a pure product, a single size-six primitive times a scalar power (paid by V⊥P5), or a single larger primitive times a scalar power (reduce by the just-proved signed IBP). Ordinary integration by parts gives the exact continuous tree value. This proves every rooted equality independently of the enclosure check.

`rooted-replay.txt` records the independent outward-rounded replay of **all 7,813 trees through twelve and all 12,486 at thirteen**. Of the latter, 7,710 are definitely nonzero by sign. The first is `78 b·[c⁶ A(c⁵)]−1`, near +0.00017493912895591, so the order is exactly twelve. Intervals containing zero were not counted as formal equalities. Run `python3 -B geometry.py; python3 -B actual-release.py` with the sibling source packets, SymPy, and python-flint. No wider no-go is asserted by this literal.
