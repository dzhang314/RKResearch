# Localized sixth-grade inputs and the two first fixed failures

**Theorem.** Retain the [stationary nonneutral protected four/four hypotheses](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md) for an original real nineteen-stage ordinary ERK12 tableau. Let \(a_0,a\) be the two positive \(Q\)-root failures, in physical order \(j_0<j\).

* **Everywhere in this chart:** \(j_0\le13\). Every actual unscored \(a\)-site \(i\) with \(\widehat b_i=0,\rho_i\ne0\) also satisfies \(i\le13\).
* **If \(j=16\):** both bounds improve to **12**. This does not itself exclude \(j=16\).

Here the adjusted rows are the actual original-coordinate rows in the cited proof; no folded tableau or order on adjusted weights is assumed. At least one such unscored \(a\)-site exists. For each of the two types of input below, the first actual advance must have nonzero canonical quadrature weights at **at least three distinct** later \(\omega\)-abscissae.

## Two different genuine sixth-grade inputs

Write \(Y=I-C\), \(Y_i=1-c_i\), \(A_*=1-a\), \(p(y)=P(1-y)\). The original rows satisfy \(K=\mathbb R\mathbf h^\top,\ h_{18}\ne0\), \(\widehat{\mathbf b}^\top=\mathbf b^\top+\mathbf h^\top/Y_{18}^2\), and \(\boldsymbol\omega^\top=\widehat{\mathbf b}^\top\operatorname{diag}(\mathbf w)=\boldsymbol\rho^\top t(Y)\), where \(t\) is a nonzero multiple of \(y-A_*\). The 18 entries of the adjusted rows are zero. In particular
\[
 \operatorname{Ann}E_6=K+\boldsymbol\rho^\top\mathcal P_3(Y),\qquad
 \operatorname{Ann}E_7=K+\boldsymbol\rho^\top\mathcal P_2(Y),\qquad
 \operatorname{Ann}E_8=\langle\mathbf h^\top,\boldsymbol\omega^\top\rangle .
 \tag{1}
\]

1. **Compensate an unscored raw at the later root.** If \(c_i=a,\widehat b_i=0,\rho_i\ne0\), the previous pole theorem gives \(i<j,\widehat b_j\rho_j\ne0,\ w_j=0\). Set
\[
 \mathbf v_0\coloneqq\mathbf e_j-(\rho_j/\rho_i)\mathbf e_i,\qquad
 \mathbf v\coloneqq\mathbf v_0-
          (\mathbf h^\top\mathbf v_0/h_{18})\mathbf e_{18}.
 \tag{2}
\]
The original invariant row and the \(\rho\)-read vanish. The 18 correction is nonzero only when \(c_{18}=a\), since \(\mathbf h^\top\) is a single-clock row. Thus every \(\rho Y^m\)-read vanishes, not just the constant, and (1) puts the input in \(E_6\). It vanishes before \(i\), is supported at reflection \(B_*=1-a\), and has nonzero original mass \(M=\mathbf b^\top\mathbf v=\widehat b_j\).
2. **Start at the earlier positive failure itself.** The failure detector gives \(\widehat b_{j_0}\ne0,\ w_{j_0}=0\). Here the coupling \(t(1-a_0)\ne0\), so \(\rho_{j_0}=0\). No previous raw is used. Set
\[
            \mathbf v\coloneqq\mathbf e_{j_0}-
                         (h_{j_0}/h_{18})\mathbf e_{18}.       \tag{3}
\]
By the same single-clock and 18-normalization argument this is in \(E_6\), vanishes before \(i=j_0\), and is supported at \(B_*=1-a_0\) with \(M=\widehat b_{j_0}\ne0\). This is valid even when the earlier fixed failure is not an individually honest original stage.

The models of (2) and (3) need not be guessed. If \(f\) is any scalar polynomial model of either actual sixth-grade input, its genuine marked moments through degree five satisfy
\(\int_0^1(1-x)^k f(x)\,dx=M B_*^k\), by the original order and the one-clock support. The first and second actual advances therefore give, respectively,
\[
 \begin{aligned}
  \widehat{\mathbf b}^\top Y^k A\mathbf v/M&=B_*^{k+1}/(k+1),
                                               &&0\le k\le4,\\
  \widehat{\mathbf b}^\top Y^k A^2\mathbf v/M&=B_*^{k+2}/[(k+1)(k+2)],
                                               &&0\le k\le3 .
 \end{aligned}                                                   \tag{4}
\]
Indeed the scalar primitive is integration from zero in the forward variable; integrating it once or twice against \((1-x)^k\) gives the stated primitive moments by Fubini. All costs have \(6+k+n\le11\) for \(n=1,2\). Replacing \(\mathbf b^\top\) by \(\widehat{\mathbf b}^\top\) on these advances is legitimate because both advances are at most grade eight and \(\mathbf h^\top Y^k=Y_{18}^k\mathbf h^\top\). Thus (4) gives degree-four quadrature for \(dy\) on \([0,B_*]\) from \(A\mathbf v\), and degree-three quadrature for \((B_*-y)\,dy\) from \(A^2\mathbf v\). Their actual weights are \(\widehat b_k(A^n\mathbf v)_k/M\), not assumed positive.

## Why three later canonical clocks are necessary

Call a scored coordinate canonical here when \(\omega_k\ne0\): it then has \(w_k=p(Y_k)\ne0\). Let \(W_y\) be the sum of the normalized first-advance quadrature weights on canonical stages of reflection \(y\). A zero-amplitude stage at the same numerical reflection is **not** included. Since \(A\mathbf v\in E_7\), the two genuine rows \(\boldsymbol\omega^\top,\boldsymbol\omega^\top Y\) give
\[
                     \sum_y p(y)W_y=\sum_y y p(y)W_y=0.        \tag{5}
\]
If at most two \(W_y\)'s were nonzero, Vandermonde and the canonical nonzero \(p(y)\)'s would force them all to vanish. The degree-four quadrature would then use only zero-amplitude stages after \(i\).

For (2), their possible reflections are \(0,A_*,1-a_0\): the only adjusted zero-amplitude scores are at the three fixed \(Q\)-roots or the literal terminal, and the origin's only such score was physical 1 by the [normalized failure detector](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md#the-final-adjusted-zero-amplitude-score-is-a-known-physical-failure). The polynomial \(y(A_*-y)(y-(1-a_0))^2\) vanishes at all those remaining points but has strictly positive integral on \([0,A_*]\). For (3), the earlier \(Q\)-failure's last zero-amplitude adjusted read is already at \(i=j_0\); only \(0,A_*\) remain. The square \(y^2(y-A_*)^2\) gives the same contradiction on \([0,1-a_0]\), irrespective of the numerical order of \(a_0,a\). Hence at least three distinct canonical pools \(W_y\) are nonzero. Strictness places them strictly after \(i\), and \(j,18,19\) are not canonical.

Now \(i<j\le16\). If \(j\le14\), then \(i\le13\) already. For \(j=15\) or 16, an \(i\ge14\) leaves at most two actual canonical slots before 18 after omitting \(j\), contradicting (5). This proves the first, unconditional cutoff.

## Why physical 13 is also impossible when the later failure is 16

Suppose \(i=13,\ j=16\). Then exactly the three physical slots 14, 15, 17 carry the three required canonical clocks; denote their distinct reflections by \(x,z,u\), respectively. The previous theorem's [last two reflected primitives](../erk12-nineteen-protected-four-four-nonneutral-stationary-pole/README.md#the-two-reverse-residues-cannot-both-vanish) force \(u=2A_*/3\). The noncanonical adjusted quadrature weights of the first advance occur only at 16 (reflection \(A_*\)) and 19 (reflection zero). This leaves the following fixed five-point problem, **also valid when a canonical point is itself at reflection zero**.

Let \(D_A,D_0\) be these two individual noncanonical quadrature weights. Exact degree-four quadrature applied to \(yp(y)\) and \(p(y)\), together with (5), determines both of them:
\[
 D_A=\frac{\int_0^{B_*}yp(y)\,dy}{A_* p(A_*)},\qquad
 D_0=\frac{\int_0^{B_*}p(y)\,dy-D_Ap(A_*)}{p(0)} .           \tag{6}
\]
The fixed factors \(p(A_*),p(0)\) are nonzero. After subtracting \(D_A,D_0\), the known five moments \(m_0,\ldots,m_4\) of the three **canonical** weights are those of \(dy\) on \([0,B_*]\) minus these two fixed endpoint atoms (the atom at \(A_*\) need not be a true endpoint when \(B_*\ne A_*\)). Put \(b_k=m_{k+1}-u m_k\) for \(0\le k\le3\). Multiplying the measure by \(y-u\) leaves only the \(x,z\) atoms, so
\[
      b_{k+2}=(x+z)b_{k+1}-xz\, b_k,\qquad k=0,1 .           \tag{7}
\]
In both choices of \(B_*\), and every ordered fixed pair, the checked \(2\times2\) determinant is nonzero. Equation (7) therefore gives a **fixed monic quadratic** which must vanish at the actual \(z\) of stage 15. The argument does not divide by \(x,z\) or any quadrature weight.

The second advance vanishes through stage 14 by strictness. Its four possible adjusted weights are now at physical 15, 16, 17 and 19, in that order. In addition to the four degree-three moments in (4), \(\boldsymbol\omega^\top A^2\mathbf v=0\) by the original eighth-grade annihilator. Thus the augmented determinant
\[
 \det\begin{pmatrix}
  1&1&1&1&B_*^2/2\\
  z&A_*&u&0&B_*^3/6\\
  z^2&A_*^2&u^2&0&B_*^4/12\\
  z^3&A_*^3&u^3&0&B_*^5/20\\
  p(z)&0&p(u)&0&0
 \end{pmatrix}=0                                                \tag{8}
\]
is necessary even if two of the numerical clocks coincide with the terminal clock. It is a cubic in \(z\). For all twenty ordered positive \(Q\)-root pairs, and for both \(B_*=A_*\) and \(B_*=1-a_0\), (7)'s quadratic and (8)'s cubic have **unit gcd** in the characteristic-zero degree-eight fixed field. Hence no choice of the free physical 14 or 15 clocks can realize either source at 13. This proves the separate \(j=16\) cutoff.

Written proof and exact fixed-number-field arithmetic, not a native Lean certificate or an unrestricted stage-count change.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
