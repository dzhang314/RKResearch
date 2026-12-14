# The literal 70-stage ERK20 is rigid under fixed-feed changes

**Scope.** Work over an ordered field. In the published 70-stage tableau, keep the first 27 rows, the strict matrix acting within its last 43 stages, every output weight, and all physical clock values fixed. Then **no nonzero change to the remaining 43-by-27 feed block preserves order twenty**. This permits arbitrary feed rank and does not assume the replacement is another signed-reverse construction. It is not a 70-stage lower bound: changing the head, clocks, suffix matrix or weights is outside the result. The separate rank-one obstruction below uses no order on the field.

The [existing block replay](README.md) establishes order twenty for the literal. Run `python3 ai-generated/research/erk-signed-reverse/order-20-factorial-70/verify-fixed-feed.py` from the repository root to replay the exact rational data used here. It reads the literal Git blob of SHA-256 172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44, verifies the relevant ranks and signs, and writes nothing. All arithmetic assertions pass with the standard library.

## 1. Recover the only possible shape of a feed change

Write \(H\) for the fixed head matrix, \(T\) for the fixed suffix matrix, and \(B,\widehat B\) for the original and the proposed feed block. Put \(\Delta\coloneqq\widehat B-B\) and let \(C_H,C_S\) be the fixed diagonal clock matrices. In this proof a tree of size \(m\) has grade \(m-1\). Extension acts by \(A\) on its weight vector; rooted sum with the two-vertex tall tree multiplies by \(C\). Thus either operation costs one additional grade.

Two exact rank calculations are decisive:

* The spans of the genuine head weight vectors through grades 0–8 have dimensions \(1,2,4,6,9,11,15,22,27\). In particular grade eight already spans the whole head.
* The spans of \(\mathbf b_S^{\mathsf T}W(T,C_S)\) for lengths at most 0–10 have dimensions \(1,2,4,6,9,11,15,22,27,35,43\). Thus ten additional unary/clock operations detect any nonzero suffix column. To compute these spans, apply the two operators only to the new directions at each preceding step.

Consider any formal linear combination \(P\) of trees through grade nine with **zero head weight vector**. Let \(\boldsymbol\delta_P\) be the new suffix weight vector minus the old one. Each outer extension of a general linear combination changes this difference by
\[
 \boldsymbol\delta_{[P]}=T\boldsymbol\delta_P+\Delta\boldsymbol\Phi_P(H);
 \qquad
 \boldsymbol\delta_{P\#[\bullet]}=C_S\boldsymbol\delta_P.
\]
The head of \(P\) is zero and remains zero after either operation. Therefore after every word of length at most ten the difference is exactly \(W(T,C_S)\boldsymbol\delta_P\), with no extra forcing. These are genuine tree evaluations through grade \(9+10=19\); both tableaux pay them. The second rank calculation gives \(\boldsymbol\delta_P=0\).

Consequently differences through grade nine depend linearly on the head weight vector alone. The first rank calculation defines a unique matrix \(X\) from the head to the suffix, and gives \(\boldsymbol\delta_P=X\boldsymbol\Phi_P(H)\) on this whole grade-nine budget. Use the leaf, the paid output, and the one-step transitions on the full grade-eight head span to obtain
\begin{equation}
 X\mathbf1=0,\qquad
 \mathbf b_S^{\mathsf T}\!X=0,\qquad
 XC_H=C_SX,\qquad \Delta=XH-TX.
\end{equation}
In particular a row of \(X\) can read only head stages at its own clock. This conclusion does not assume a rank-one \(\Delta\) or separately silent head and suffix weights.

For comparison, there is a shorter rank-one argument over any characteristic-zero field. If \(\Delta=\mathbf k\boldsymbol\ell^{\mathsf T}\), choose a smallest head tree \(u\) with \(a=\boldsymbol\ell^{\mathsf T}\boldsymbol\Phi_u(H)\ne0\). Its size is at most nine. All smaller trees are unchanged, since every extension in their recursion feeds a smaller tree. Thus \([u]\) has change \(a\mathbf k\) in the suffix. After an outer word \(W\), the change is \(aW(T,C_S)\mathbf k\) plus a linear combination of \(W'(T,C_S)\mathbf k\) with \(|W'|<|W|\): each new \(A\) forcing is along \(\mathbf k\), and a \(C\) step adds none. The paid scalar outputs, inducting on word length, give \(\mathbf b_S^{\mathsf T}W\mathbf k=0\) through length \(20-(|u|+1)\ge10\). Thus \(\mathbf k=0\), a contradiction.

## 2. Extract elementary product constraints on the clock fibers

Use normalized weight vectors \(N_t=(t!/|t|)\boldsymbol\Phi_t\) for order \(t\). Their product under rooted sum is exact, as the forest factorials multiply. In the literal the suffix normalized vector agrees with the clock power through grade nine. The replay obtains this from the vanishing of the suffix primitive defect of grade \(j\) and the feed on the head defect space through grade \(j-1\), for \(j\le9\).

For each \(d\le9\), let \(G_d\) be the span of the normalized **head** defects through grade \(d\). A vector \(\mathbf g\in G_d\) is realized by a formal combination \(P\) of trees of grade at most \(d\), subtracting the corresponding bush tree for each reference clock power. Its old physical weight vector is \((\mathbf g,0)\), and its new vector is \((\mathbf g,X\mathbf g)\), by the factorization. Hence for any integer \(m\ge2\) and \(k\ge0\), the rooted sum of \(m\) copies of \(P\), followed by \(k\) leaf attachments, yields the true paid equation
\begin{equation}
 \mathbf b_S^{\mathsf T} C_S^k(X\mathbf g)^{\odot m}=0
 \qquad(md+k\le19).
\end{equation}
When \(2d\le9\), the factorization also identifies the *whole* difference on \(P\#P\) as \(X(\mathbf g^{\odot2})\). Thus \(X(\mathbf g^{\odot2})=(X\mathbf g)^{\odot2}\) in that range.

A clock with only one head stage cannot support a row of \(X\), since \(X\mathbf1=0\). A clock with just one suffix stage, whose weight is nonzero, cannot support it either, by \(\mathbf b_S^{\mathsf T}\!X=0\) and clock support. The only remaining clocks are \(-1/2,1/3,1/2,2/3,3/2\).

The restriction of \(G_3\) to the \(1/3\) fiber contains the coordinate vectors at head stages 2 and 4; for the \(1/2\) fiber it contains the stage-6 coordinate vector, and for \(2/3\) the stage-3 coordinate vector. Apply the grade-six square equality to each such restricted idempotent. Each corresponding entry of \(X\) is 0 or 1. On each of these three fibers no nonempty subset of the suffix weights sums to zero (checked exactly), so the zero weighted column sum forces all these entries to vanish.

## 3. Eliminate the remaining columns by paid squares and one cube

The suffix weights in each of \(-1/2,1/3,1/2,2/3\) consist of a single negative mass \(-M\) of greater magnitude than the sum \(P\) of its positive masses. On the hyperplane of zero weighted mean, the weighted square is strictly positive except at zero. Indeed the negative coordinate \(a\) satisfies \(Ma=\sum_i w_i u_i\), and
\[
 \sum_i w_i u_i^2-Ma^2\ \ge\ (1-P/M)\sum_i w_i u_i^2.
\]
This is the finite weighted Cauchy inequality, valid in any ordered field by expanding the sum of weighted squared pairwise differences.

For \(\mathbf g\in G_7\), the paid squares with \(k=0,\ldots,4\) separate the five active clocks by interpolation. The weighted mean of \(X\mathbf g\) is zero separately at each clock, by the per-column weight relation and its clock support. Thus \(X\mathbf g\) vanishes on the four negative-pooled fibers. On those fibers the remaining head-coordinate spaces visible through grade seven are:

| Clock | Head coordinates remaining after the idempotents | Coordinates spanned by the restricted \(G_7\) |
|---|---|---|
| \(-1/2\) | 15, 26 | 15 |
| \(1/3\) | 14, 19, 24 | 14 |
| \(1/2\) | 9, 18 | 9, 18 |
| \(2/3\) | 13, 20, 25 | 13 |

Here “spanned” means the full coordinate subspace on the listed indices. This removes the listed head coordinates and, by \(X\mathbf1=0\), kills the entire \(-1/2,1/2\) fibers.

Now take \(\mathbf g\in G_6\). It can be nonzero under \(X\) only in the \(3/2\) fiber. There the weights at suffix stages 34, 49, 56 are \((-M,1,1)\), with \(M=4255491054216560453/2127745531711800000\) strictly between 1 and 2. For the three components \(a,u,v\) of \(X\mathbf g\), mean, square and cube are all paid (the cube costs grade 18):
\[
 u+v=Ma,\qquad u^2+v^2=Ma^2,\qquad u^3+v^3=Ma^3.
\]
The first two give \(uv=(M^2-M)a^2/2\). Substitute into the cube to obtain \(M(M-1)(M-2)a^3=0\). Thus all three components vanish. The restriction of \(G_6\) to the two head coordinates 12 and 27 at \(3/2\) spans the stage-12 axis. This kills the whole fiber by \(X\mathbf1=0\).

The only remaining clocks are \(1/3\) (head 19, 24) and \(2/3\) (head 20, 25). For \(\mathbf g\in G_8\) its square and the once clock-shifted square are paid (grades 16 and 17). They separate the two clocks, both with negative-pooled weight, so \(XG_8=0\) there. The restricted \(G_8\) spans the axes at 19 and 20 respectively. The zero row sum kills the last column in each fiber, hence \(X=0\) and \(\Delta=0\).

A stage-saving quotient of this exact construction cannot use only a different feed with the existing clocks, suffix dynamics, head and weights, even with several simultaneous feed directions. It must loosen at least one of those invariants. The rank-only part and the ordered-field part are separate; no conclusion about general positive-characteristic rings or arbitrary non-orderable fields follows from the signed-square argument.
