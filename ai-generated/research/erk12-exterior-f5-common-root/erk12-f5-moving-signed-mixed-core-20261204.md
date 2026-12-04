# Dense-three F5: a genuine signed mixed core on a moved inlet

The strict order-ten result still stands. This new real nineteen-stage tableau passes **all 1,205 original conditions through order ten, all 45 order-eleven roots with original child sizes five and five, and all nine original five-leaf-marked size-five weights**. The three signed mixed Gram entries and both independent single-error marks are simultaneously zero at a certified real root. It does **not** reach order eleven: the complete degree-eleven audit passes 935 of the 1,842 conditions. The first failure has four leaves and one size-six bush child, with normalized residual \(-0.00009653075641779699\); the largest failure is the eleven-vertex chain. No stage-count bound changes. The standalone replay is `erk12-f5-moving-signed-mixed-core-20261204.py`.

## First honest contact can move without enlarging the mixed error space

Continue to write \(T=1-X, K=T(T-1), Q=K^2\). The raw donor rule is the dense-three head integral plus the rows of \(B\) applied to the compensated profiles. If \(a\) is the reflected clock of the rough stage and \(b\) is the first subsequent honest clock, the latter has only that donor and \(B_{b,r}=-Q(b)/Q'(a)\). Denote the \(r\)-th coordinate vector by \(e_r\) and let
\[
             \alpha=(a-b)Q'(a)+Q(a).
\]
On the honest receivers impose \(B E Q'=-E Q\) as before, but replace exact honesty for \((TQ)'\) by
\[
             B\big(E(TQ)'-\alpha e_r\big)=-E(TQ).
\]
Here \(E\) evaluates on the base reflected clocks. This is feasible at the first honest stage for **any** \(b\) distinct from the excluded clocks with \(Q'(a)\ne0\). The primitive discrepancy on the honest stages is \(\alpha L\), where \(L=B e_r\) was already present and independently nonzero there. The old endpoint has zero discrepancy for \((TQ)'\) because its integral over \([0,1]\) is zero, and the two rough copies still agree. Thus moving \(b\) costs no third mixed error direction. The other actual degree-five mode remains \(U=B E K-JK\), with \(JK=-T^3/3+T^2/2-1/6\); at the old scored endpoint \(U=1/6\), \(L=0\).

The first actual solve gives \(\alpha\approx0.000790809879686972\), strictly nonzero. The terminal score is \(\lambda_w\approx-0.00639111515614301\), not a silent or removed stage. The signed rough copy pool remains zero. The thirteen scalar labels still integrate degrees zero through twelve exactly in this witness.

## Linear system and root existence

Use the same normalized row discrepancies as in the original F5 head, with \(W=\operatorname{diag}(\lambda)B\), and keep
\(D_0=-\nu,\ D_1=-a\nu,\ D_2=-(2av/3)\nu\), where \(v\) is the last nonterminal clock. The cofactor polynomial for \(\nu\) is now allowed degree four and the one for \(D_3\) degree five without spending any of the previously needed cancellations. The added terms vanish at their previously pinned late clocks. The actual \(\nu B=\eta(T-v)\nu\) and \(D_3\) identities are imposed, not inferred from a generic dense order.

The linear solve uses 71 named independent equations and seven unrestricted entries of \(W\), six fixed at zero for the present replay. In particular it imposes \(D_5(e_r)=D_5(EK)=0\). Exact honesty for \(Q'\) implies \(D_5(EQ')=0\); the \(\alpha L\) formulation gives the corresponding \((TQ)'\) cancellation from \(D_5(e_r)=0\). The variables in the remaining three polynomial/rational equations are the first-clock displacement, the last free weighted entry, and the reciprocal terminal score. Exact rational input choices, scaling and centers are included in the standalone replay. A fixed-derivative contraction in a box of radius \(10^{-80}\) gives the root; its derivative norm is below \(1.65\cdot10^{-32}\) and the center correction below \(2.08\cdot10^{-96}\). All denominators are guarded by interval pivots.

For clarity, the compact system need impose explicit \(Q'\) honesty only at the first seven honest receivers. The remaining five rows are uniquely recovered by \(1,T,T^2,T^3,\nu/\lambda\): their sums against each of these rows are zero using the pure-adjoint and \(N=\nu B\) identities and scalar integration by parts. For \((TQ)'-\alpha e_r\), the first honest row is automatic and explicit equations at the second through fourth honest rows suffice. The remaining eight are recovered by \(1,T,T^2,T^3,T^4,\nu/\lambda,T\nu/\lambda,D_3/\lambda\), using the already paid \(D_4,\nu TB,D_3 B\) equations on \(E H_5+\mathbb R e_r\), the recovered \(Q'\) honesty, and the scalar integrations. The replay independently guards both square recovery matrices and checks all actual stage equations.

## Why the original mixed conditions, not merely a surrogate, are exact

The short-source \(H_5=KP_2\) space and the full original size-five old/nominal rank are the same as in the rational F5 packet. Primitive errors of all actual size-five child sources lie in \(\operatorname{span}(L,U)\) on the scored honest/old nonorigin rows, while the primitive errors on the signed rough pair agree by the \(\nu\)-cancellation. For a \(5+5\) root, multiplying the two primitive weights gives the exact polynomial term, two single-error terms, and the double-error product. The scalar degree-ten integral pays the first. The single-error terms follow from the exact adjoints \(D_0,\ldots,D_5\) on the actual sources: reducing the scalar mark to powers of \(T\) and using the lower \(Q'\) marks also handles a size-five source carrying a size-four child. The double-error products vanish because the Gram of \(L,U\) vanishes. This linear decomposition, not interval closeness alone, proves exactness for the named mixed conditions. The replay additionally uses both the normalized recursion and the separate unscaled Butcher recursion for all original trees through degree eleven, with interval widths certifying residual signs.

## Remaining true ordinary-order conditions

For the actual compensated discrepancy spaces through size eight, an original root can have at most one child of size at least four. With \(V_n=EH_n+\mathbb R e_r\), the source spaces through six, seven, eight are respectively contained in
\[
\begin{split}
 V_6+B V_5,\qquad&
 V_7+B V_6+TB V_5+B^2V_5,\\
 &V_8+B V_7+TB V_6+T^2B V_5+B^2V_6+
             BTB V_5+TB^2 V_5+B^3V_5 .
\end{split}
\]
The cubic head correction in each application vanishes at both endpoints, since the old stage ending the head is the actual integral of the dense decoder. The final mirror correction is absent at the grades where these formulas are used, once the stated adjoints kill the lower source spaces. This gives a sufficient next system: add \(\nu TB,D_3B,D_4\) on \(V_6\), add \(\nu T^2 B,D_3TB\) on \(V_5\), and add \(\nu TB^2,D_3B^2,D_4B\) on \(V_5\). Each second group need only be tested on \(e_r,EK\); the two zero-integral primitive sources reduce to endpoint-vanishing polynomials plus the existing rough column. The degree-three (size-four) source obeys \(D_6=0\) by the exact \(Q'\) honesty and degree-ten integration. Mixed roots \(4+4,4+5,4+6\) and their admissible leaf marks have matched rough primitive errors and no other size-four error.

The extra 7 linear conditions in the next system add rank four on the original 71 rows, leaving three geometric compatibility equations and three free linear tableau coordinates before the last six transfer tests. The present witness deliberately does not satisfy those added transfers, and its literal first failing tree identifies the separate \(D_4\) relaxation. A complete solution is not claimed.

There are two additional scalar score controls if one only asks for order eleven. On the thirteen distinct scalar labels \(x_i\), with \(P=\prod_i(T-x_i)\), replace the degree-twelve cardinal score by
\(\lambda_i^{\rm card}+(u+v x_i)/P'(x_i)\). The two added terms kill every polynomial of degree at most ten by elementary barycentric interpolation. Retaining degree eleven uses only the constant numerator. These are genuine extra real controls, not a duplicate stage or a relaxation of original order-eleven scalar conditions.
