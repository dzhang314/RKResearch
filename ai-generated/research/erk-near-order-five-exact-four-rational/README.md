# A rational exact-order-four five-stage family with limiting product \(1/144\)

For real five-stage explicit tableaux with exact order four let \(\delta\) be the largest factorial-cleared fifth-order residual and \(M\) the maximum coefficient magnitude (including 1). This packet gives a simple rational family with
\[
 \boxed{M\to\infty,\qquad \delta M^2\to1/144=0.00694444444\ldots .}
\]
It improves the previous exact-order-four algebraic construction's \(0.0192030\ldots\) constant. Neither is a global sharp-constant claim in this packet.

Use the seven-parameter reconstruction (2)–(4) from the companion exact-order-four construction, which proves all eight lower conditions for arbitrary admissible parameters \(u,v,k,w,a,s_2,\chi\). Here \(u,v,k,w\) are the final four abscissae, \(a\) sets the first-three-stage vanishing of \(\mathbf c^2-u\mathbf c-a A\mathbf c\), \(s_2=\mathbf b^T AC A\mathbf c\), and \(\chi=\mathbf b^T A^3\mathbf c\). Choose the small parameter \(t>0\) by
\[
 \begin{gathered}
 u=t,\qquad v=2/5,\qquad
 k=1+t/36,\qquad w=1+t^2/144,\\
 a=2-5t+t^2/36,\qquad s_2=1/40-t^2/5760,\qquad
 \chi=1/120-t^2/17280 .
 \end{gathered}
\]
All the reconstruction denominators are eventually nonzero as \(t\to0^+\). Indeed \(U=2-4u-a\sim t\), \(k-w\sim t/36\), \(D=v(v-u)/a\to2/25\), and \(B\to1/36\), with \(b_4\sim-1/t\) and \(b_5\sim1/t\); the other needed clock differences have nonzero limits. The coefficients are rational functions of \(t\), so rational \(t\) gives a rational tableau.

The complete exact reconstruction and independent evaluation of all seventeen rooted-tree weights is in `verify.py`. The first eight order conditions hold identically as rational functions of \(t\). For the nine fifth-order conditions, the leading factorial-cleared residuals after division by \(t^2\) are:

| Weight | Leading residual |
|---|---:|
| \(\mathbf b^T\mathbf c^4\) | \(-1/432\) |
| \(\mathbf b^T C^2 A\mathbf c\) | \(1/864\) |
| \(\mathbf b^T CA\mathbf c^2\) | \(-1/144\) |
| \(\mathbf b^T CA^2\mathbf c\) | \(-1/288\) |
| \(\mathbf b^T (A\mathbf c)^2\) | \(1/216\) |
| \(\mathbf b^T A\mathbf c^3\) | \(1/144\) |
| \(\mathbf b^T ACA\mathbf c\) | \(-1/144\) |
| \(\mathbf b^T A^2\mathbf c^2\) | \(1/144\) |
| \(\mathbf b^T A^3\mathbf c\) | \(-1/144\) |

Thus \(\delta/t^2\to1/144\). Independently the exact rational entry limits are
\[
 tA\to
 \begin{pmatrix}
 0&0&0&0&0\\
 0&0&0&0&0\\
 -2/25&2/25&0&0&0\\
 1&-1&0&0&0\\
 1&-1&0&0&0
 \end{pmatrix},
 \qquad
 t\mathbf b\to(0,0,0,-1,1)^T .
\]
Hence \(tM\to1\), proving the displayed limiting product. For a coefficient cap \(R\to\infty\), taking \(t=(1+\eta)/R\), then \(\eta\to0^+\) after the upper limit, yields \(\limsup R^2\delta_4(R)\le1/144\). This family retains exact order four and requires no implicit-function theorem or irrational coefficients.

Run `python verify.py`. It performs only exact rational-function algebra, tree recursion and exact limits, plus rational sample evaluations. It is not a Lean formalization. This is an algebraic residual-size result and not a claim about actual floating-point accuracy.
