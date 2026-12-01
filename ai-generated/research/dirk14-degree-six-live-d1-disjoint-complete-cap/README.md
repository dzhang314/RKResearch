# Complete separated live-D1 exclusion for the certified degree-six bank

In the exact [disjoint degree-six old/new fold](../dirk14-degree-six-single-branch-fold/README.md), keep ten old rows and ten actual new rows on ten distinct clocks, disjoint from the five old evaluation sites, and all ten individual new scalar weights nonzero. The old fold has the literal through-six decoder, its five distinct evaluation copies, actual size-seven residual $BP_1$, and the true rank-one top-coefficient correction. If its five old moment functionals on $P_6$ have the stated live pivot below, $e_2\ne0$, and the two old kernel polynomials are coprime, there is no real ordinary order-fourteen completion **with true $D_1\ne0$**. In particular these guards all hold for the [certified real moving old bank](../dirk14-degree-six-reversible-quadratic-old-root/README.md).

This combines exact scoped obstructions; it is not a width-20 bound for general real DIRK14. Repeated numerical new clocks (even with all physical weights live), any zero new weight, other decoder/old interfaces, and true $D_1=0$ are outside this result. The earlier [literal positive four-row prefix](../dirk14-degree-six-reversible-quadratic-four-rows/README.md) and its exact scalar/correction attachment remain valid as a partial construction, but no completion using this distinct live-$D_1$ frame exists.

## The actual marked heights cannot vanish

Assume ordinary order fourteen in this physical fold. The actual rooted shift and positivity argument of the degree-six fold give true $D_0=0$, $\dim W_8\le5$, and true cofactor
\[
    G=D_1,\qquad G_i=\frac{Q(X_i)}{B(X_i)L'(X_i)},\quad 0\ne Q\in P_2 ,
\]
where $L$ is the monic ten-new hull and $B$ is the five-old hull. The five true pads fill $W_8=GP_4$; actual $D_6,N^\top(X^4 G)$ belong to $W_7=(BP_1)^\perp$. The [true high and scalar degree derivation](../dirk14-moving-old-jacobi-disjoint-live-d1-cap/README.md) also gives all low scalar/marked laws used by the separate chronology leaves. There are at least eight numerical sites with live $g=G/w$ since $Q$ has degree at most two. This alone is not enough to apply the chronological lemmas, so zeros are handled below.

On $p\in P_6$ consider the five exact functionals $\int BpP_2,\ \int BJpP_1$. Their first-five-degree (zero through four) pivot is nonzero by hypothesis. Their kernel therefore has dimension two, with the unique basis $p_1,p_2$ normalized to free top pairs $(1,0),(0,1)$ in degrees five and six. The present guards are
\[
                  e_2=\int_0^1 BX^3p_1\ne0,\qquad
                  \gcd(p_1,p_2)=1 .
\]

On the ten actual new sites consider the relation space $p+gq=0$, $p\in P_6,q\in P_4$. Its dimension is at least two by the number of actual sites. Projection to $p$ is injective, since a degree-four polynomial cannot vanish on eight distinct live $g$ sites. Test the true relation against weighted $BP_2$; the cardinal numerator degree of the mark is at most $2+4+2=8$ and the original scalar degree at most thirteen. This gives $\int BpP_2=0$. Apply the actual reverse action to that relation and test against weighted $BP_1$. Its two possible highest contributions are exactly the two true $W_7$ high tests given above, and all lower mark ratios cancel by cardinal degree. The ordinary scalar degree $5+7+1=13$ gives $\int BJpP_1=0$. Thus the projected space is **all** of the two-dimensional old kernel. These are original input and output relations, not relations postulated from polynomial interpolation.

If a new physical site had $g_i=0$, every such relation would force its $p$ to vanish there, so $p_1,p_2$ would both vanish there. This contradicts their actual coprimality, regardless of whether the site at issue is zero, a cofactor root, or a special numerical stage. Therefore all true new $g_i$ are nonzero. No cofactor pole has been identified with a stage and then removed; all ten physical sites remain. The first reverse clock is nonzero because the actual self is its clock by $D_0=0$, and its $g$ is that same clock squared divided by two by true $D_1$.

## Exhaustive actual early chronology and application

Calibrate $V\in P_2$ on the actual first three heights and $W$ on their actual three clock labels. On their eligible donors the scalar input $V$ represents the mark $g$, giving $JV+VF=kW$ with $F=T(V)-R_0$ affine. There are three exhaustive cases:

- If $k=0$, the [monomial/rank proof](../dirk14-degree-six-live-d1-monomial-rank-cap/README.md) contradicts the true ten low input columns; its live-height and $e_2$ conditions were verified above.
- If $k\ne0$ and none of the first three clocks is zero, the [regular](../dirk14-degree-six-reversible-quadratic-regular-fifth-cap/README.md) and [polar/degree-loss](../dirk14-degree-six-reversible-quadratic-polar-fifth-cap/README.md) proofs prevent a fourth or fifth separated clock, retaining the original zero candidate equations. All five physical clocks would be distinct by hypothesis.
- If $k\ne0$ and origin is among the first three, the [early-origin proof](../dirk14-degree-six-reversible-quadratic-early-origin-cap/README.md) includes the separate $F=fX$ normalization and original polar mark, and again no separated fifth can follow.

These cases depend on genuine chronological rows, not on a shape of the remaining scalar hull, a sign of its weights, or a particular order of positive and negative clocks.

For the published exact old root the certified interval proof already supplies the full old moment pivot on degrees zero through four and strict $e_2\in(-1.47,-1.45)10^{-6}$. The new independent replay proves the extra coprimality: on the whole real old box, the guarded Euclidean remainders of $p_2,p_1$ have exact degrees $4,3,2,1,0$ with all leading coefficients nonzero. Thus their only possible polynomial common divisors are constants. The positive scalar and old-root equations are not contradicted; they had never supplied the missing fifth chronological row.

## Replay

With SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

This reruns the exact common old root, then certifies actual coprimality in its box. Each chronological constituent retains its own original proof and exact arithmetic replay.
