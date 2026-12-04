# At fourth reverse surplus, seven and fewer high labels cannot fit

Consider the real original strictly explicit order-sixteen width-26 chart with \(f_8=10\), zero first reverse seed, \(L_6\) of rank seven, and first rank surplus at \(\tau=4\). Then the number \(n\) of distinct quadratic-seed clocks cannot be \(4,5,6,7\). At \(n=8\) the actual low ranks are \(f_5=5,f_6=6,f_7=7\), with the exact high reverse spaces below. At \(n=9\) one has \(f_6\le7,\ f_7\le8\). The \(n\le3\) and \(n\ge8\) cases are not excluded as whole charts.

Use the actual paid flags with \(\dim L_j=j\) through index three and \(j+1\) through indices four to six. Let \(r_j=(j+1)N(Y^j\mathbf b)-Y^{j+1}\mathbf b\) be the literal reflected monomial residual. For \(n=4,5\) the completed quadratic band \(D_n\subset L_n\) is invariant of rank \(n\), and \(N D_n\), with the required primitive credits through input degree five, lies in \(L_{n+1}\). The original ordered outgoing gain is at least three, exceeding its rank cap \(n+2\). This is the same original low-flag argument as in the [older backward census](../erk16-width25-eighth-nine-backward-census/README.md), with no width-25 pure rank transfer.

For \(n\ge6\) in the stated range use the [localized fourth surplus](../erk16-real-fourth-reverse-surplus-localized/README.md). It gives a genuine \(\mathbf h\in L_4\), localized at a single actual clock, and \(L_j=D_j+\mathbb R\mathbf h\) through \(j=4,5,6\). The invariant space \(U=D_n+\mathbb R\mathbf h\) has rank \(n+1\), since the localized event makes \(\mathbf h\) independent even of the entire numerical quadratic band. It is in \(L_n\) and annihilates the constant. Thus the paid reflected clock-block detector and the [arbitrary-target outgoing gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) apply: there are at least seven nonzero ordinary clock blocks, and \(U\) is the direct sum of its block pieces, each killing the constant.

Put \(\mathbf g_k=N(Y^k\mathbf d)\). Since \(N\mathbf h\in L_5\) and \(ND_5\subset L_6\subset U\), the actual target
\[
                  Z_7=U+NU+\mathbb R\mathbf r_7
\]
has quotient over \(U\) spanned by \(\mathbf g_5,\ldots,\mathbf g_{n-1},\mathbf r_7\). The genuine primitive credits for input degrees zero through seven are all there, since \(r_j\in L_6\) for \(j\le6\). The outgoing gain of four is therefore paid into \(Z_7\). At \(n=6,7\), the quotient cap \(n-4\le3\) contradicts this gain. No literal higher pure ranks or full \(L_7\) annihilator were assumed in this obstruction.

## Exact eight-label higher ranks

At \(n=8\), the same bound is equality, so
\(\mathbf g_5,\mathbf g_6,\mathbf g_7,\mathbf r_7\) are independent modulo \(U\). In \(L_7\) the subspace \(D_7+\mathbb R\mathbf h\) of rank eight and \(\mathbf g_5,\mathbf r_7\) therefore give rank at least ten. Each reflected flag row is zero at the original terminal: the first seed is zero, \(b_t\ne0,\ y_t=0\), and all original operations preserve the terminal-zero condition. The true terminal axis is outside \(E_7\) by the [paid endpoint theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean). Thus \(\dim L_7\le26-1-(f_7+8)\). The original pure floor and strict growth give \(f_7\ge7\), so \(f_7=7\), \(f_6=6\), \(f_5=5\), and \(L_7=(D_7+\mathbb R\mathbf h)+\operatorname{span}(\mathbf g_5,\mathbf r_7)\).

Likewise \(L_8\) contains \(U+\operatorname{span}(\mathbf g_5,\mathbf g_6,\mathbf r_7)\), of rank twelve. The terminal-zero \(E_6^\perp\) cap is exactly twelve. In particular \(\mathbf r_8\) is already in \(U+\operatorname{span}(\mathbf g_5,\mathbf g_6,\mathbf r_7)\). Now apply the gain of five with actual input degrees through nine to \(Z_9=U+NU+\operatorname{span}(\mathbf r_7,\mathbf r_8,\mathbf r_9)\): the old four directions remain independent and \(\mathbf r_8\) is redundant, so \(\mathbf r_9\) must be independent of them. The terminal-zero \(E_5^\perp\) cap is fourteen, proving
\[
 \begin{split}
 L_8&=U+\operatorname{span}(\mathbf g_5,\mathbf g_6,\mathbf r_7),\\
 L_9&=U+\operatorname{span}(\mathbf g_5,\mathbf g_6,\mathbf g_7,\mathbf r_7,\mathbf r_9)
 \end{split}
\]
with ranks twelve and fourteen. These are the actual flags, not declarations of full numerical saturation at later grades.

## Nine labels

For \(n=9\), write \(s_j=\dim((U+L_j)/U)\). In \(Z_7/U\), the vectors \(\mathbf g_5,\mathbf r_7\) belong to \(L_7\); only \(\mathbf g_6,\mathbf g_7,\mathbf g_8\) can supply directions beyond them. Thus \(s_7\ge1\) by the gain of four, and \(L_7\) has rank at least \(8+1\) since it contains \(D_7+\mathbb R\mathbf h\subset U\). The terminal cap gives \(f_7\le8\). In \(Z_9/U\), the directions \(\mathbf g_5,\mathbf g_6,\mathbf r_7,\mathbf r_8\) belong to \(L_8\); the only possible extras are \(\mathbf g_7,\mathbf g_8,\mathbf r_9\). The gain of five gives \(s_8\ge2\), so \(\dim L_8\ge9+2\) and the terminal cap gives \(f_6\le7\).

The width-26, grade-eight rank-ten and fourth surplus assumptions are retained throughout. No unrestricted order-sixteen lower bound or Lean-native claim is made.
