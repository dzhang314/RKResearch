# An all-seen first score at physical 12 is impossible in the three-dirty chart

**Result.** Retain the real strict nineteen-stage, protected two/five
zero-marker, two-layer, rank-two \(L_3\),
[three-dirty chart](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-charge/README.md)
in its genuine positive normalization. If all four other fixed clean
head labels are seen before the first positive score, exactly one
of the three later dirty peers cannot precede that score.
In that chronology the score would be actual physical 12.
No other grade or stage budget is asserted.

Use genuine rooted grade (size minus one), reflected scalar \(Y\),
and \(J\) for its primitive from zero.
Let \(X\) be the reflected clock of the first positive scored
interior (the actual singleton with \(s_X=0,\ b_X>0\)).
Write \(\mathcal Y\) for the four other fixed positive interior
scores, all strictly later, each with nonzero actual \(b_y,s_y\).
Use \(b\) for the full original output row and \(s\) for the true
signed correction row. There are five original first dirty-block
representatives and four actual clean raw mates before the first
score, besides the origin and the sole earlier later-dirty peer.
The other two later dirty peers have zero ordinary weight and
\(s\ne0\), and their distinct clocks are outside \(\mathcal Y\).
Write \(D_2(Y)\) for the monic hull of those two labels. Define
\[
        V_y=-s_yD_2(y)/b_y,\qquad
        T(Y)=\prod_{y\in\mathcal Y}(Y-y).
\]
All \(V_y\) are nonzero.

## 1. Two actual supported weighted densities

For \(k=0,1\), take the full original row with correction
\(sY^kD_2(Y)\) and the density \(\rho_k\in YP_3\) prescribed by
\(\rho_k(y)=y^k V_y\) at the four scores.
It is supported through physical 12, by these interpolations,
the two omitted dirty roots, and the actual terminal \(Y=0,s=0\).
It is exact through grade seven since
\(\operatorname{Ann}E_7=sP_3(Y)\) and the density degree is
at most four.
By the [original weighted cut proof](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-weighted-cuts/README.md),
its actual advance is zero from row 12 onward and equals
\(b(J\rho_k)(Y)\) plus a correction from
\(\operatorname{Ann}E_6=sP_4(Y)\).
At the first score \(s_X=0\) this yields \(J\rho_k(X)=0\).
Both dirty clocks remain correction roots, so at the four
later scores
\[
                         J\rho_k(y)=V_y M_k(y)
                             \quad(M_k\in P_2,\ k=0,1).            \tag{1}
\]
The quotient degree is only two, since the actual correction
has degree at most four and the two distinct dirty factors.

Let \(L_y\in YP_3\) be the anchored cardinal on \(\mathcal Y\)
and \(\lambda_y=JL_y(X)\). Write \(T'(y)=\prod_{z\ne y}(y-z)\).
The two initial primitive zeros give
\(\sum_y\lambda_y V_y y^k=0\), \(k=0,1\).
Hence there is an affine polynomial \(L\) such that
\[
                             \lambda_y V_y=L(y)/T'(y).
\]
Indeed the two independent Vandermonde constraints on four
variables leave dimension two, spanned by evaluations of
\(P_1\) times the barycentric row.
The exact fixed replay checks that all \(\lambda_y\ne0\),
so \(L(y)\ne0\) at all four sites and \(L\) is not the zero
polynomial.

## 2. Two projective fixed quartics

Write \(L(Y)=\alpha+\beta Y\). Substituting the genuine
prescribed density values gives at each site, as a homogeneous
linear polynomial in \(\alpha,\beta\),
\[
 B_k(y)=\sum_{z\in\mathcal Y}JL_z(y)
                    \frac{z^k L(z)}{\lambda_z T'(z)}=J\rho_k(y).
\]
The necessary condition that \(B_k(y)/V_y\) interpolate in
degree two on the four sites is vanishing of its cubic
interpolation coefficient.
Using \(1/(V_yT'(y))=\lambda_y/L(y)\), and clearing
the genuine nonzero product of all \(L(y)\), this is
\[
       G_k(\alpha,\beta)
          =\sum_{y\in\mathcal Y}\lambda_y B_k(y)
                             \prod_{z\in\mathcal Y\setminus\{y\}}L(z)
          =0,\qquad k=0,1.                                    \tag{2}
\]
These are homogeneous binary quartics with coefficients in
the original fixed-clock field only.
At \(\alpha\ne0\), (2) would be a common root of
\(G_0(1,Z),G_1(1,Z)\). At \(\alpha=0\), both padded leading
coefficients would vanish. In either event the padded
degree-four Sylvester determinant would be zero.
This remains a valid necessary condition if the actual
polynomials have smaller degree.

The [exact replay](replay.js) checks this fixed determinant
for all five choices of \(X\) among the roots of
\(132Y^5-330Y^4+300Y^3-120Y^2+20Y-1\).
At 1373 and 653 these are five distinct nonzero, nonunit
split roots, with unit leading coefficient.
The products of the five padded determinants are
568 and 119, respectively.
The products of all twenty \(\lambda_y\) are 932 and 619.
The anchored interpolation denominators are products of
nonzero root differences and the nonzero nodes, and all
integration denominators are units.
The original integral fixed clocks reduce at a place over
either split prime to exactly these distinct roots, so every
possible original \(X\) is checked. A zero original
determinant would reduce to zero, whether or not the
projective pair \((\alpha,\beta)\) is integral.
No dirty clock or varying output score is reduced.

Run `node replay.js`. The proof uses original weighted rows
only; it does not assume ordinary order on any prefix.
