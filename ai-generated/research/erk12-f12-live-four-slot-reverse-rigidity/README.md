# Four distinct live stages force a low-degree first adjoint

The following obstruction eliminates the whole regular 12+7 construction of [the moving-head 19-stage order-eleven example](../erk12-f12-moving-earlier-contact-twelve-marks-nineteen-eleven/), not merely its chosen weights or nodes. It does **not** exclude all 19-stage order-twelve ERK methods. The obstruction uses four reverse rows, not the highest two rows and not the old geometry.

## A triangular-matrix theorem

Let \(M\) be a strictly lower triangular real matrix with at least four rows. Let \(\mathbf t=(t_i)\) and \(\mathbf e=(e_i)\) be row vectors, with the \(t_i\) distinct and nonzero and every \(e_i\ne0\). Suppose the last \(t_i=1\). In this note products and powers of rows outside a matrix product are entrywise. Suppose that
\[
\begin{aligned}
 \mathbf t M &=\tfrac12\mathbf t^2+\mathbf e,\\
 \mathbf t^2 M &=\tfrac13\mathbf t^3+\mathbf e A(\mathbf t),&
 \mathbf e M &=\mathbf e B(\mathbf t),\\
 \mathbf t^3 M &=\tfrac14\mathbf t^4+\mathbf e C(\mathbf t),&
 (\mathbf e\mathbf t)M &=\mathbf e D(\mathbf t)
\end{aligned}                                                    \tag{1}
\]
for affine \(A,B\) and polynomials \(C,D\) of degree at most two. Then either \(\mathbf e=-\mathbf t/2\) everywhere or \(\mathbf e=-\mathbf t^2/2\) everywhere. In particular if neither holds, already one of the four degree assertions in (1) must fail. No sign condition, stage mixing assumption, input receiver minor, division by a numerical weight in the theorem, or global rank hypothesis is needed.

**Proof.** The first row of (1), in the last column, gives \(e_{\rm last}=-1/2\). Write \(1,u,w,x\) for the last four clocks in **reverse chronological order**, and \(e_u,e_w,e_x\) for their entries. There are unique \(a,b\) such that
\[
 a+b=-1/2,\qquad e_u=u(a+b u).                                  \tag{2}
\]
First show that \(a,b\) cannot both be nonzero. This is a constraint on the four stages, independent of the rest of the tableau.

Let \(\boldsymbol\chi\coloneqq\mathbf e-a\mathbf t-b\mathbf t^2\). It vanishes at the last two sites. By (1)
\[
 \boldsymbol\chi M=-\mathbf t^2P(\mathbf t)+\mathbf e\,\ell(\mathbf t),
 \qquad P(X)\coloneqq a/2+bX/3,\quad \ell\coloneqq B-a-bA .       \tag{3}
\]
At \(1,u,w\), its value is zero by strict triangularity. In particular the affine polynomial \(\ell\) takes the values \(X P(X)/(a+bX)\) at \(1,u\). Direct interpolation gives
\[
 X P(X)-(a+bX)\ell(X)= k(X-1)(X-u),\qquad
 k\coloneqq\frac{b a^2}{3(a+b u)} .                              \tag{4}
\]
Assume \(ab\ne0\). Then \(k\ne0\) since \(a+bu=e_u/u\ne0\). Equations (3) and (4) at \(w\) show \(\ell(w)\ne0\): otherwise \(P(w)=0\) while \(k(w-1)(w-u)\ne0\). Since \(e_w\ne0\), also \(P(w)\ne0\). Thus \(\chi_w=w k(w-1)(w-u)/\ell(w)\ne0\).

We now construct two input rows that vanish on the last three sites. Set
\[
\begin{aligned}
 \lambda&\coloneqq\ell(w)/k,\\
 \mathbf f_1&\coloneqq\mathbf t(\mathbf t-u)(\mathbf t-1)-\lambda\boldsymbol\chi,\\
 \mathbf f_2&\coloneqq(\mathbf t-w)\boldsymbol\chi .
\end{aligned}                                                     \tag{5}
\]
Scalar shifts here denote shifts by the constant row. From strict triangularity, both \(\mathbf f_j M\) vanish on all four sites, including \(x\). From (1) they have the form \(\mathbf t^2 p_j(\mathbf t)+\mathbf e q_j(\mathbf t)\), where all four polynomials have degree at most two. Their pure terms are
\[
\begin{aligned}
 p_1(X)&=(u+\lambda a)/2+(-1-u+\lambda b)X/3+X^2/4,\\
 p_2(X)&=wa/2+(wb-a)X/3-bX^2/4 .
\end{aligned}                                                     \tag{6}
\]
Each \(q_j\) is fixed by its three values \(-z^2p_j(z)/e_z\) at \(z=1,u,w\). Substituting (3)–(6) in the three-point Lagrange formula yields
\[
       p_1(X)q_2(X)-p_2(X)q_1(X)
       =\frac{a}{24P(w)}(X-1)(X-u)(X-w)^2 .                     \tag{7}
\]
The file **symbolic.py** checks this identity directly over \(\mathbb Q(b,u,w)\) using the actual three interpolation values, without division by \(P(1)\) or \(P(u)\). All denominators used in (2)–(7) are nonzero under the current assumptions, so the identity specializes at every such real point. Evaluating both vanishing rows at \(x\) says the determinant on the left is zero (the nonzero column \((x^2,e_x)^\mathsf T\) lies in its kernel), whereas the right side is nonzero. Hence \(ab=0\).

It remains to identify the two cases, including all earlier sites. If \(b=0\), then \(e_u=-u/2\). The last stage alone contributes to (1) at \(u\), with tap \(m=u^2/2+e_u\). Thus \(B(u)=-m/(2e_u)=(u-1)/2\), while \(B(1)=0\); so \(B(X)=(X-1)/2\). Now \((\mathbf e+\mathbf t/2)M=(\mathbf t/2)(\mathbf e+\mathbf t/2)\). The matrix \(M-\operatorname{diag}(t_i/2)\) is invertible, giving \(\mathbf e=-\mathbf t/2\). If \(a=0\), then \(e_u=-u^2/2\), so the tap \(m=0\). Now \(B=0\) and \(A(X)=2X/3\) by their last two values. Thus \((\mathbf e+\mathbf t^2/2)M=(\mathbf t/3)(\mathbf e+\mathbf t^2/2)\); the same triangular argument gives \(\mathbf e=-\mathbf t^2/2\). \(\square\)

## Application to the actual 19-stage construction

In the seven raw stages let \(T_i=1-c_i\). The terminal stage has \(T_6=0=e_6\); it contributes nothing to the five rows in (1). The six remaining \(T_i\) and all six normalized first adjoints are distinct-clock/live as in the cited construction. Drop the terminal, put \(t_i=T_i/T_5\), divide its physical normalized matrix by \(T_5\) and put \(e_i=\eta_i/(\lambda_i T_5^2)\), where \(\lambda_i\) is its raw output weight. Strict triangularity is preserved. The raw covariance for \(d_1=\eta\) is the first row of (1).

For clarity, the four degree conditions are **earned** in this chart. The two-dimensional space of actual size-seven discrepancies is annihilated by the four independent rows \(\eta C^j\), \(0\le j\le3\), on six nonterminal stages. These rows span its annihilator. Clock multiplication preserves the size filtration by adding a root leaf, after subtraction of already-paid bush terms. The genuine order-twelve \(d_2,d_3\) marked equations thus force their ratios to \(\eta\) to have degree at most one and two. For the transported rows, the genuine marked unary identity is \(f_{[t]}=Nf_t+\text{primitive payout}+\text{bush term}\); removing the already-paid direct terms gives the same degree bounds for \(\eta N,\eta C N\). Replacing \(C\) by \(T=1-C\) or changing affine coordinate does not change degrees. The full derivation and its grade budgets are in [the genuine reverse-band theorem](../erk12-f12-cubic-adjoint-reverse-band-cap/); only these four rows, not the degree-three conclusions, are needed here. The [moving earlier-contact chart](../erk12-f12-moving-earlier-contact-twelve-marks-nineteen-eleven/) supplies the true old profiles, paid direct marks and rank-two guards.

Throughout that construction \(\eta_i/\lambda_i=\chi T_i Q_5(c_i)\) with \(\chi\ne0\) and monic \(Q_5\). If either conclusion of the theorem held, \(Q_5\) would agree at the six distinct nonterminal clocks with a constant or an affine polynomial. That is impossible for a monic quintic. Thus moving the old geometry, mesh, raw chronology, scalar weights or leading compensators **within these assumptions** cannot continue this family to order twelve. This also holds in any other chart where (1) is earned and the first adjoint is neither of the two low-degree rows. It does not treat zero raw weights, zero first-adjoint entries, repeated nonterminal clocks, too few distinct active sites, different discrepancy ranks that do not force (1), or different upper architectures. The certified 19-stage order-eleven example and the unrestricted real order-twelve interval are unchanged.

## Replay

Using Python 3 and SymPy; the optional physical check additionally uses python-flint and the replay environment of canonical commit 4fd7638c:

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    RK_RESEARCH_DIR=/path/to/RKResearch/ai-generated/research python3 -B physical.py | cmp - physical.log
