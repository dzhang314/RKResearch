# At least two signed stages must follow the first exceptional stage

Keep the hypotheses of the [hard six-abscissa chronology](../dirk14-m6-coprime-late-hard-signed-stage/README.md), with the clean stage at physical row 11. At least two signed stages lie between the first exceptional stage \(\tau_1\) and that clean stage. In particular, \(\tau_1\) is at row 8 or earlier. The unrestricted DIRK14 interval remains 20–21.

The preceding proof excludes zero intervening signed stages. Suppose exactly one intervenes, at abscissa \(x\). Its two couplings from the preceding argument are nonzero, and it has diagonal \(a_{xx}=x-\tau\ne0\), where \(\tau\) is the abscissa of \(\tau_1\). It suffices to force \(a_{xx}=0\) from another grade-five input whose first nonzero entry is at \(x\).

Let \(N_5\) be the monic polynomial with the five earlier signed abscissae as roots. Choose the affine polynomial \(L\) by
\[
 L(0)=\frac{N_5(0)}{P(0)},\qquad
 L(\tau)=\frac{N_5(\tau)}{P(\tau)-f_{\tau_1}}.
 \tag{1}
\]
The denominators and \(\tau\) are nonzero by the coprime hard-case assumptions. With the same \(P\), \(\mathbf f\), and \(C\) as before, define
\[
 R\coloneqq PL-N_5,\qquad
 \mathbf v_\ast\coloneqq R(C)\mathbf1-L(C)\mathbf f
                  -\sum_{i\ {\rm a\ pure\ axis}}R(c_i)\mathbf e_i .
 \tag{2}
\]
This is a genuine grade-five input with scalar profile \(R\). Indeed, \(\deg R\le5\), \(\mathbf f\in F_4\), \(C\mathbf f\in F_5\), and the axis corrections are in \(F_4\). The corrections clear the axes because \(\mathbf f\) vanishes there.

The signed relation \(f_i=P(c_i)\) and the roots of \(N_5\) clear the five earlier signed rows. Conditions (1) clear the origin and \(\tau_1\); this also covers either physical placement of the weighted origin relative to \(x\). Both pure axes occur before \(\tau_1\). Thus every component before \(x\) is zero, whereas \((\mathbf v_\ast)_x=-N_5(x)\ne0\) by the distinctness of the signed abscissae.

Use the same commutator \(K=CA-AC-A^2\). It sends the input to \(F_7=U_f+\mathbf h\mathcal P_4(C)\) by the integration identity used in the preceding proof. Strictly before \(x\) the output vanishes by lower triangularity. The five earlier distinct signed clocks have nonzero \(\mathbf h\), so the quartic part vanishes globally. The remaining vector is supported on the two earlier axes and therefore also vanishes. At \(x\) the only contribution is the diagonal term \(-a_{xx}^2(\mathbf v_\ast)_x\). Hence \(a_{xx}=0\), a contradiction.

This deduction was independently checked directly against the preceding chronology, including the weighted-origin placement and the grade and support conditions. It adds no modular computation or Lean claim. The cases with at most four signed rows before \(\tau_1\) are not excluded.
