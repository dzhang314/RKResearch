# A homogeneous fourth proper reverse gate, valid even when its scalar mass is zero

Use normalized scalar/head data of the unrestricted [reverse flag](../dirk13-real-nonc2-reverse-singularity/README.md). In chronological order, the first regular proper samples after the true origin are 1,t,u with nonzero heads and are pairwise distinct and nonzero. As in the [fifth-site eliminant source](../dirk13-eight-plus-nine-ordered-obstruction/README.md), write S=Y(Y−1)(Y−t)(Y−u), and p for the cubic interpolating their heads and zero at the origin. Let a,d be the quadratic and cubic Newton coefficients:

    p=Y/6+aY(Y−1)+dY(Y−1)(Y−t).

Here d is a scalar slope, NOT the physical signed head vector. In the source notation A=1−6a+6dt, H=dt+d−a,
P=a²−2adt+4ad+d²t²−4d²t+d²−d, W_j=jP+dA; F is the cited cubic-time pivot. All references to a regular observation mean its physical scalar component is nonzero, with head divided by that individual scalar, not an aggregate output. Proportional and entirely zero observations can be folded at earlier identical labels as described in the signed source. This concerns actual reads vP,dQ, not arbitrary rooted stage folding.

## Repeated and low-degree prior cases

A first projective split at any prior REGULAR proper clock X among 1,t,u is impossible, independently of the slope charts. Subtracting a suitable multiple of the earlier representative gives a vertical pair (0,1) at X while that previous observation has nonzero scalar. For the two scalar inputs S,YS, every preceding row and the new vertical have zero input; therefore J_X S=J_X(YS)=0 by comparing the independent pair at X. If r,s are the other two proper clocks, (Y−r)(Y−s) is therefore monic orthogonal to P₁ for the real weight Y(X−Y) on the rescaled interval from 0 to X. Its unique value is Y²−XY+X²/5 by the two beta integrals. Now take the pair input (−(Y−X)p,Y−X) and its Y multiple. These also vanish everywhere on this prefix. Here a pair (M,Q) denotes the physical vM+dQ. Comparing both directions at X similarly gives J_X[(Y−X)p]=J_X[Y(Y−X)p]=0. Since p(0)=0, p/Y is a nonzero polynomial of degree ≤2 orthogonal to P₁ for the same Jacobi weight. It must be proportional to (Y−r)(Y−s). But the earlier heads at r,s were nonzero. The argument also covers negative X by substitution Y=Xv.

A first vertical at the numerical origin after precisely three regular proper sites satisfies the pure-polar equations K(0)=L₁(0)=0 of the [published three-prior terminal gate](../dirk13-eight-plus-nine-repeated-terminal/README.md): the own diagonal may pay N d; N(Yd) has zero own input, leaving the stated additional equation. The exact m=3 source calculation excludes the nonmonomial initialization using these *local read* premises alone. Alternatively if the earlier data are one of the three monomial initializations, the signed version of the source's propagation applies. Write δ=d_head−vY^j/6, j=1,2,3. The original polynomial read identities, initialized at the three nonzero regular sites, give Nδ=Yδ/(j+1), N(Yδ)=Y²δ/(j+2) on all rows. Thus a first departure cannot occur at a nonzero clock, including a pure vertical there. At a first zero-clock vertical the Y²δ input is zero on all earlier rows and itself. Its nonzero head supplies the fourth interpolation constraint at zero along with the three nonzero monomial sites for Q₂−T(Y^(j+2))/6. Hence N(Y²δ)=Y³δ/(j+3) globally. The last two equations propagate Yδ=0 through *all* further stages, including repeated zeros and zero-v rows. Then sum Yd_head contradicts its genuine polynomial annihilation and positive scalar moment sum vY^(j+1). The same argument applies when there are more preceding monomial sites; it uses no nonzero-v assumption at a later departure.

## The fresh fourth clock and the safe reciprocal chart

In the nonmonomial case suppose the fourth independent proper observation is at a fresh nonzero X, either regular or vertically normalized. Use the source polynomials (K,l,m,U₁,C₁) for the preceding 0,1,t,u. A regular fourth divided difference β would obey

    Kβ²+lβ+m=0,      U₁β=C₁.

A vertical instead directly gives K(X)=0, U₁(X)=0. Indeed apply N to vS, then eliminate the vertical own diagonal between the head reads m=0,1; the previous scalar interpolant is p and Yp mod S. Thus both kinds satisfy the source determinant K C₁²+l C₁U₁+m U₁²=0. The source square gives X=x4=−AH/(6P). Its dF=0 and P=0 nonzero-clock exceptions initialize the monomial profiles already treated. In the remaining chart d,F,P,A,H,W₄,J0≠0; put J0=1+6a(t−1).

On W₆≠0 the source gives C₁(x4)≠0, so define ε=U₁(x4)/C₁(x4): it is 1/β for a regular row, zero for a vertical. At W₆=0, U₁=C₁=0 at x4, l²=4Km, and the constant m is proven nonzero by the source value 72 j e²m=−5 B(k−1)². Define ε=−l/(2m) from the **reciprocal** quadratic mε²+lε+K=0. It agrees with 1/β for a regular row (which cannot have β=0). For a true vertical K=0 forces l=0 hence ε=0. In particular K=l=0,m≠0 is a possible double root at infinity and is not silently rejected.

Normalize the fourth observation to (v4,h4)=(ε,S(x4)+εp(x4)). This is valid at any actual regular fourth: it has nonzero head since its three zero nested reads otherwise isolate the three earlier nonzero proper taps and leave incompatible scalar Y,Y² at the origin and itself. At a vertical h4=S(x4)≠0. To compute T,Q after this observation, use incoming scalar cardinal l_i for the four previous clocks. Its diagonal and taps are

    e4=[h4(Q₀−T p)(x4)−ε Jp(x4)]/S(x4),
    a4_i=ε J l_i(x4)+h4 T l_i(x4)−ε e4 l_i(x4).

The first formula uses the actual head read N d. No quotient by ε, K or a zero scalar clock weight is used. In particular these formulas physically specialize at ε=0. They pay all earlier prescribed reads and determine T(Y⁵),Q₂ by dividing only by h4. homogeneous.py independently replays those literal reads and the following identities in both Q(t,a,d) and the special Q(t,k), k=a/d−t, d=5/[6(k²+3k+1)].

## Two physical null features and their clock multiples

The following two polynomial pairs vanish individually on all five preceding observed sites, including the normalized fourth independently of ε:

    f₁=(S+εp,−ε),       f₂=(−(Y−x4)p,Y−x4).

Their multiples Y f₁,Y f₂ are all among the actual paid features (scalar degree ≤5, head degree ≤2). For f=(M,Q) define

    R_f=Y JM−J(YM),    B_f=T(YM)−Y T M+U(YQ)−Y U Q,

where U(Y^j)=Q_j. As all preceding inputs vanish, the diagonal cancels between N(Yf) and YNf at a prospective (v,h), forcing v R_f=h B_f. The same equations hold at all earlier observations by their own causality. The determinant on these two signed observations has the verified exact identity

    30 W₄ W₅ (R₁B₂−R₂B₁)
      = −P² Y³(Y−1)(Y−t)(Y−u)(Y−x4)³.

This is polynomial after multiplication, so W₅ need not be assumed invertible; actual finite reads make it nonzero. The proof specializes via the finite normalized row above, not by assuming a limiting singular stage has its ordinary finite-slope dynamics.

No new numerical label can be admitted. At 1,t,u an independent second pair would force all four determinant entries to vanish there and hence a DOUBLE root, whereas the displayed roots are simple. At 0 both M polynomials vanish, so their R_f have zeros of order ≥3 (e.g. integrate each monomial). A vertical at 0 would force both B_f to vanish there, raising the determinant multiplicity to ≥4, whereas it is exactly 3. Hence the only remaining independent observation can be at x4.

If the fourth at x4 was vertical, the new independent scalar can be sheared to have zero head; if the fourth was scalar the new independent correction is vertical. In either order the two directions span a plane at x4. The pair (−(Y−x4)p,Y−x4) and its Y multiple vanish on both and on every preceding row; comparing the two outputs forces J_x4[(Y−x4)p]=J_x4[Y(Y−x4)p]=0. Therefore p/Y=d(Y²−x4Y+x4²/5). On comparing its coefficients one gets H=d x4 and A=6d x4²/5. Since x4=−AH/(6P), this requires **W₆=6P+dA=0**. The known finite-slope argument does NOT exclude the doubled plane on this locus. Its two actual chronological orders are treated separately in the [doubled-clock certificate](../dirk13-real-nonc2-double-fourth-polar/README.md). On every other chart no continuation can have the scalar labels required by order 13.

Run `python3 -B homogeneous.py` with the sibling ordered-obstruction source and python-flint. This is a scoped signed-read theorem, not a new unrestricted stage bound.
