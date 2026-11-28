# Eight-clock F=0: opposing openings cannot both contain two doubled labels

Use the [eight-clock \(F=0\) frame and uniform trace](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md). This packet excludes the case in which each actual three-row end prefix contains both of the two doubled labels and one singleton. It applies to a strict ten-stage SDIRK tableau over a characteristic-zero field, of ordinary order at least eight, with no literal zero quadratic residual and exactly eight distinct physical clocks. Both \(F\ne0\) and mixed one-D/two-D counts remain separate.

Use centered normalized clocks \(t=x-m\), \(2m=1/\gamma\), and write the unused Gaussian as \(\rho=a m\), \(a=0\) or \(a^2=3/5\). The two actual D labels are \(b m,d m\), with \(b,d\) the two other members of \(\{0,\pm\sqrt{3/5}\}\). A prefix in either orientation has actual normalized clocks \(b_i+a_i u\), with
\[
 (a_i,b_i)=(0,1),(1,1),(2,1)\quad\hbox{or}\quad
           (0,1),(1,1),(-1,3)
\]
in actual arithmetic or star order. The original centered clock is \(\sigma(b_i+a_i u-m)\), with \(\sigma=1\) for the literal front and \(\sigma=-1\) for the true weighted mirror. The two D readings \(b m\) and \(d m\) fix \(m,u\) by two linear equations
\[
       (1+\sigma b)m-a_i u=b_i,\qquad
       (1+\sigma d)m-a_j u=b_j .
\]
If a D is first then \(1+\sigma b\ne0\) and the other row determines \(u\). Otherwise the arithmetic determinant has rational part \(-1\) and the star determinant has rational part \(2\) up to an overall sign; its irrational part is a rational multiple of \(\sqrt{15}\). Thus every role and phase has a unique finite candidate in \(\mathbb Q(\sqrt{15})\), with no dropped rank. Both star physical orders and all singleton positions are explicitly enumerated. The front and rear \(m\)'s must agree, and the two consumed singleton labels must be distinct and non-Gaussian.

Let \(\lambda\ne0\) convert normalized mirror residuals to original ones. All four physical D copies have been consumed. At each D the paid \(U\) equation reads
\[
  B\lambda=-\frac{L_4(d)}{g_{\rm f}(d)g_{\rm r}(d)},\qquad
  \lambda A_2(d)=-(B\lambda)(g_{\rm f}(d)+\lambda g_{\rm r}(d)).
\]
Here \(d\) denotes the centered D clock, rather than its scaled coordinate. The first number must be the same at both labels. With \(J=B\lambda\) fixed, the front and rear S readings at \(s,t\) respectively are
\[
 \lambda A_2(s)=\frac{\lambda L_4(s)}{g_{\rm f}(s)}-J g_{\rm f}(s),
 \qquad
 \lambda A_2(t)=\frac{L_4(t)}{g_{\rm r}(t)}-J\lambda g_{\rm r}(t).
\]
All four readings are affine in the actual scale \(\lambda\); they must interpolate a quadratic. Three determine \(\lambda A_2\) and the fourth gives a single exact affine equation. The two actual S readings also fix the coefficients of \(\lambda M\) from
\[
 \lambda M(s)=\frac{\lambda(s-\rho)}{g_{\rm f}(s)},\qquad
 \lambda M(t)=\frac{t-\rho}{g_{\rm r}(t)}.
\]
Thus the uniform trace, multiplied by \(\lambda\), is a second exact affine row. The checker imposes both rows, with no nonzero coefficient assumed: if both coefficients vanish the constants must both vanish. The mirror normalization and these evaluations never divide by a possible zero \(M(d)\).

For central omission there are 24 matched pairs of true prefixes and all 24 pass the common \(B\lambda\) product, but none passes the two affine rows with \(\lambda\ne0\). For noncentral omission there are 14 matched pairs and the common product rejects all. Both signs of the noncentral omission are covered by quadratic conjugation. The calculation covers algebraic coefficient-field extensions because the prefix data are forced in the quadratic field and the remaining equations are affine; a nontrivial solution over an extension can be neither recovered nor lost by extending scalars.

Run **python check_both_two_d.py** with SymPy 1.14. This is a written chronological and coefficient-field argument with exact algebraic replay, not a complete Lean theorem; the parent packet's [scalar Lean gates](../../lean/RKCert/Research/SDIRKEightAllDirtyEightClockFZeroSSS.lean) cover affine elimination and trace cancellation only.
