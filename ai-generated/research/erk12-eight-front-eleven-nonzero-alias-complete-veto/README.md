# Eleven live suffix rows: the nonzero second-adjoint alias is impossible

This strengthens the distinct-clock eleven-output coprime and squarefree packets. The old eight-row Cash–Karp inlet and profile normalization are unchanged. There are eleven live suffix rows, no suffix helper, and fourteen pairwise distinct nonrough clocks. The first adjoint difference is zero. Thus the terminal clock is one and the second adjoint difference is nonzero; it uses a degree-at-most-two numerator \(p\) on thirteen retained positions, omitting the terminal. This packet rules out every nonzero alias in that chart, with no squarefreeness or common-factor hypothesis.

Use the true normalized size-six chain discrepancy \(E\), and any actual size-seven discrepancy \(\Delta\) obtained by extending a size-six tree and subtracting its bush. The linear output tree equations give \(b_i E_i=u(c_i)/N_{11}'(c_i)\) and \(b_i\Delta_i=v(c_i)/N_{11}'(c_i)\), with \(\deg u\le3\) and \(\deg v\le4\). The actual squared-tree equations make the interpolant \(W\) of \(uE\) on the eleven live clocks have degree at most eight. Let \(U_E,U_\Delta\) interpolate \(pE,p\Delta\) on the thirteen retained positions. The marked adjoint conditions give degrees at most seven and eight. If \(L_{10}\) is the polynomial of the ten nonterminal active clocks, the case under consideration is
\[
 uU_E-pW=\lambda L_{10},\qquad \lambda\ne0.
\tag{1}
\]
It follows that \(u(1)\ne0\) because \(W(1)=u(1)E(1)\). Any common root of \(u,W\) lies on the nonterminal active grid by (1); their monic gcd \(g\) divides \(L_{10}\) and is thus squarefree. At such a root \(z\), \(E(z)=0\), \(U_E(z)=0\), and evaluating (1) after dividing by \(g\) gives \(p(z)(W/g)(z)\ne0\). Hence \(p(z)\ne0\) and \(W\) has a simple zero there, even if \(u\) has a repeated zero. At the old midpoint and endpoint \(p\) cannot vanish: its vanishing would make \(U_E\) vanish there, contrary to (1) at a nonactive clock.

For an actual branch difference \(\Delta\) with \(\Delta(s)=0\) at the old endpoint, the identity
\[
 u U_\Delta=v U_E
\tag{2}
\]
holds. Its degree is at most eleven; it holds at the ten nonterminal active clocks and at the two further clocks \(0,s\), where both interpolants are zero.

## A divisor accounting for all permissible residuals

Define a monic polynomial \(D\) by giving an exponent \(e\) at each root \(z\) of \(u\) of multiplicity \(k\). This definition is independent of \(\Delta\). By construction \(D\) divides both \(u,U_E\), and \(u/D\) divides every \(v\) in (2).

* **Off the active grid.** Take \(e=\min(k,\operatorname{ord}_z U_E)\). The asserted divisibility of \(v\) is immediate from (2).
* **On the active grid.** Such a root lies in \(g\), and is nonterminal. Put \(\alpha=\operatorname{ord}_z U_E\ge1\). If \(\alpha<k\), polynomiality in (2) gives \(v(z)=0\). The actual value \(U_\Delta(z)=p(z)v(z)/(b_zN_{11}'(z))\) is then zero. This adds one zero to the required multiplicity of \(v\), so take \(e=\alpha-1\).
* If \(\alpha>k\), the analytic value of \(U_E/u\) at \(z\) is zero, so (2) and the actual value force \(v(z)=0\). Take \(e=k-1\).
* If \(\alpha=k\), compare the analytic value of \(U_E/u\) at \(z\) with \(p(z)/(b_zN_{11}'(z))\). If they differ, the actual \(U_\Delta(z)\) forces \(v(z)=0\); take \(e=k-1\). If they agree, take \(e=k\).

Since the input polynomials are real, these rules respect complex conjugation. The polynomial \(D\) is real. Put \(S=U_E/D\), a nonzero polynomial. Its weighted values satisfy at **every** nonterminal active clock
\[
 b_i S(c_i)=\frac{p(c_i)(u/D)(c_i)}{N_{11}'(c_i)}.
\tag{3}
\]
Away from the roots of \(u\) this is the actual size-six profile equation. At a root with \(e<k\), both sides vanish by the exponent choices. At a root with \(e=k\), the equality is just the matched analytic value specified in the last rule.

At terminal clock one, the correction to (3) is nonzero:
\[
 b_{\rm last}\!\left[S(1)-\frac{p(1)E(1)}{D(1)}\right]
 =\frac{b_{\rm last}\lambda L_{10}(1)}{u(1)D(1)}\ne0 .
\tag{4}
\]
If \(\deg D\ge2\), then \(\deg S\le5\) and \(\deg[p(u/D)P_6]\le9\), whose full barycentric sum on eleven nodes is zero. Exact quadrature and (3)–(4), tested against \(P_6\), would make the zero integral \(\int SP_6\) equal a nonzero terminal correction. Thus \(\deg D\le1\).

When \(\deg u\le2\), equation (1) requires \(\deg W=8\), as no degree less than ten can sustain the nonzero alias. In this case \(\deg U_E\ge6\). Otherwise apply (3)–(4) with no division, that is, with \(S=U_E\) and \(D=1\); equation (3) still holds directly from the actual profile. For every test polynomial of degree at most five, its product with \(p u\) has degree at most nine. Exact quadrature would make \(U_E\) proportional to the degree-five integral kernel representing evaluation at one. The kernel takes value \(-6\) at zero, contrary to \(U_E(0)=0\) and the nonzero terminal correction. Also, when \(\deg u\le2\) and \(\deg D=1\), we must have \(\deg U_E=7\): if its degree were at most six, then \(S=U_E/D\) would have degree at most five and the previous \(P_6\) terminal test would again apply.

## The mixed size-twelve tree and the final causal check

For every endpoint-zero \(\Delta\), if \(D\) is linear write \(v=(u/D)w\). Then \(\deg w\le2\): for cubic \(u\) this follows from \(\deg v\le4\), and otherwise it follows from (2) and \(\deg U_E=7\). The true mixed size-twelve equation \(\sum b_i E_i\Delta_i=0\), on regular live clocks, is the barycentric sum of \(wW/D\); its polynomial part has degree at most nine. At a live root of \(u\) the actual summand is zero, and the analytic function \(wW/D\) vanishes at every such clock except possibly the root \(z\) of \(D\).

If \(z\) is off-grid, \(W(z)\ne0\) by (1), and the single partial-fraction residue forces \(w(z)=0\). If \(z\) is live, \(W\) has a simple zero there, so \(W/D\) does not vanish at \(z\). The full barycentric sum of the polynomial \(wW/D\) is zero and the actual sum omits exactly its possible value at \(z\). This again forces \(w(z)=0\). Thus \(u\mid v\).

If \(D\) is constant, divisibility \(u\mid v\) already holds. For cubic \(u\) the ratio \(v/u\) is affine. For \(\deg u\le2\), equation (2) and \(\deg U_E\ge6\) make the ratio at most quadratic. A genuine quadratic makes the mixed sum of \((v/u)W\) a nonzero leading coefficient in degree ten, since \(\deg W=8\), contradicting the mixed tree. In every case \(v/u\) is affine.

Consequently \(\Delta\) is an affine multiple of \(E\) on all live clocks, including roots of \(u\) where both sides vanish by \(u\mid v\), and also at the old midpoint by (2) and its nonzero selector. The exact two endpoint-zero combinations from the ten-output packet therefore have affine ratios. At the old midpoint and first active row, where there are no suffix taps, their ratios are \(X\) and \(X(2X+1)/3\). The first ratio forces the second active row's only suffix tap to vanish. The second ratio would then fit a genuine quadratic at the three distinct clocks of these zero-suffix-tap rows, impossible.

Thus no eleven-live distinct-clock order-twelve tableau in this inlet can have a nonzero second-adjoint alias. Zero alias and nonzero first-adjoint common-factor cells are separate.
