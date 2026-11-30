# Native SDIRK7 reflected arithmetic read

This is a native bridge from the original reviewed \(\operatorname{HasOrder}\,7\) tableau to the two arithmetic border profiles and the exact doubled Legendre projection. Stage indices in the Lean statements and below are zero-based. The physical width is eight. The starting matrix is lower triangular with nonzero common diagonal \(\gamma\). There is no assumption of ordinary order on a scaled or reversed tableau.

## 1. The weighted reflect and its paid rank-two terminal cut

Write \(c=A\mathbf1\), \(y=\mathbf1-c\), \(g=2Ac-c^2\) and \(w=b\odot g\). Let \(E_j=\mathrm{treeSpace}(A,j)\) with vertex budget \(j+1\). The actual reflected second-stage row is
\[
 D_2=2A^\top(b\odot y)-b\odot y^2.
\]
The original order conditions put \(w\) and \(D_2\) in \(\operatorname{Ann} E_4\) at budget seven. The reviewed rank \(\dim E_4=7\) makes this a line, and the actual last stage gives \((D_2)_7=b_7\gamma^2\ne0\). Comparing at that literal coordinate proves, over a field,
\[
 w=\frac{g_7}{\gamma^2}D_2 .
\]
This identity does not divide by any weight or by \(g_7\); it includes \(w=0\). Separately, \(g_0=\gamma^2\) and \(b_0\ne0\) imply \(g_7\ne0\). This is enough for a normalized reflected seed on the all-active chart.

For \(g_7\ne0\), set \(\delta=c_7-c_6\), \(n=(A^\top-\gamma I)w\), \(m=(\operatorname{diag}y-\gamma I)w\). The true dual space \(\operatorname{Ann} E_3\) has dimension two; \(n,m\) belong there because \(A\) and \(\operatorname{diag}c\) carry \(E_3\) into \(E_4\). The native terminal laws give \(y_7=\gamma\), \(b_6b_7\delta\ne0\), and \(b_7 A_{76}=\delta b_6\). In particular,
\[
 n_7=m_7=0,\qquad n_6=\delta b_6g_7\ne0,\qquad m_6=\delta b_6g_6.
\]
Requiring coordinate 7 to vanish cuts the dual space to a line because \(w_7\ne0\). The weight-advance row \(n\) generates it; the terminal formula \(\gamma^2g_6=(\gamma^2+2\gamma\delta-\delta^2)g_7\) now implies
\[
 \gamma^2m=(\gamma^2+2\gamma\delta-\delta^2)n .
\]
In particular the proof neither assumes nor cancels \(g_6\). Its nonzero pivot is \(n_6\), not \(m_6\) or \(g_6\).

## 2. Literal normalized reflected action and the arithmetic certificate

When all \(b_i\ne0\), put \(z=\gamma^{-1}\) and let \(\widehat B_{ij}=z A_{7-j,7-i}b_{7-j}/b_{7-i}\). This is the concrete weighted transpose in reverse chronology, not an assumed order-seven tableau. The exact native adjoint \(A^\top b=b\odot y\) identifies the row sums of \(\widehat B\) with \(z y_{7-i}\). The full weighted quadratic identity above then gives
\[
 \widehat g_i=\frac{z^2(D_2)_{7-i}}{b_{7-i}}=\frac{g_{7-i}}{g_7}.
\]
After the same change of coordinates the paid cubic is
\[
 (\widehat c_i-1)\widehat g_i
 =\widehat g_1\big((\widehat B\widehat g)_i-\widehat g_i\big).
\]
No reverse ordinary order, cross-bank clock distinctness, tap nonvanishing, or penultimate-seed nonvanishing enters this proof.

At the literal terminal arithmetic clocks \(c_{7-i}/\gamma=z-1-iv\) for \(i=0,1,2\), the reversed row sums are \(1,1+v,1+2v\). The exact terminal distinctness implies \(v\ne0\), and the first physical tap of the original matrix similarly forces \(u\ne0\) at literal forward arithmetic clocks. The finite row expansion gives the exact opposed read:
\[
 d(v)r_R=2v(3v-2),\quad
 (\widehat g_0,\widehat g_1,\widehat g_2)
   =(1,\kappa(v),\kappa(2v)+2v r_R),\qquad r_R=\widehat B_{21}.
\]
This is the existing native scalar \(\mathrm{ArithmeticRead}\), with \(d(s)=-2+s+4s^2-s^3\) and \(\kappa(s)=1+2s-s^2\). The actual clock equality gives the same physical seed normalization as in the border transform: \((\mathrm{endScale})^{-1}\) times the scaled original seed.

* `actual_arithmetic_face` obtains both literal arithmetic reads, including nonzero strides, from the original tableau, all-active weights and the two literal arithmetic clock progressions. It does not require any of the four interior seed guards.
* `actual_certificate_projection_of_arithmetic` obtains the arithmetic certificate's exact doubled-\(H\) equation
  \[
   D_3(u,v,z)D_4(v,u,z)+D_4(u,v,z)D_3(v,u,z)=0
  \]
  over characteristic zero. In addition to the above, it takes only the four seed nonvanishing inputs at original rows \(1,2,5,6\), which are needed by the existing bank interpolation. Both endpoint seed guards are internal theorems. Proportional profiles, equal strides and cross-bank coincidences are not excluded in this statement.

The remaining native ingress is to earn the literal arithmetic progressions from the phase exclusions (the third-clock law, then exclusion of the zero-tap phase), rule out the non-active and interior-zero guards, and connect the four paid \(Q,P\) cuts and finite algebra certificate. Some of those steps are proved mathematically in the [complete lower packet](../strict-sdirk7-eight-complete/README.md), but this is not yet an unconditional native lower theorem.

## Replay

Native dependencies: `RKCert.Research.SDIRKSevenEightStageTerminal` and its reviewed imports, plus the previous [border-pencil](../strict-sdirk7-native-border-pencil/README.md) and [arithmetic projection](../strict-sdirk7-native-arithmetic-projection/README.md) packets. First populate the direct module path for those dependencies; then, with the same cache and an object directory on LEAN_PATH, run:

```sh
lean -j1 -M3500 -o "$OBJ/SDIRKSevenRearPaid.olean" SDIRKSevenRearPaid.lean
lean -j1 -M3500 -o "$OBJ/SDIRKSevenActualRearRead.olean" SDIRKSevenActualRearRead.lean
sha256sum -c manifest.sha256
```

The exact reviewed pin tested was Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the dependency snapshot `4630d6865942e6799ad57761400e0dc90324e594`. These are module-style native Mathlib files, not stock Init-only replays. Both checks completed cleanly with only the standard listed axioms.
