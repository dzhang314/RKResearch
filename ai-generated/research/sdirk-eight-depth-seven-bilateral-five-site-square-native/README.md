# Two original five-site square equations at depth seven

**Scope.** Take a positive-width lower-triangular Runge–Kutta tableau over a characteristic-zero field, of order at least eight and width at most ten, common nonzero diagonal \(g\), and no strict path of eight nonzero taps to an individually nonzero output weight. The native endpoint `Delayed.Square.physical_donor_gates` produces the true two-ended frame and an ordinary donor parameter \(B\) on it. Its conclusion gives an explicit scalar quadratic in \(B\); **no assumption about detection is needed for this side.** If some individual \(b_i(2Ac-c^2)_i\ne0\), it gives the opposite scalar quadratic in the signed donor parameter \(B'\) as well. Neither equation alone rejects a method. An eight-edge path is outside the statement.

**What is being measured.** In the ordinary orientation let \(h=c-g\), \(z=\mathbf1\), \(N=A-gI\), \(Y=N^2z\) and let \(r\) be the opposite three-letter delayed row. In the signed orientation let \(h=1-g-c\), \(z=b\), \(Y=(N^\top)^2z\), and \(r\) the ordinary delayed column. Both are unnormalized, original coordinates. Each delayed functional is a difference of two ordinary grade-three words, each multiplied by a genuine seven-slot scalar. Passing a singleton by this difference confines it to five possible sites in its own orientation. The \(Y\)-coordinates on the first three sites are zero. At the two remaining sites write \(X=h_i,\ Z=h_j\).

The only numbers needed from \(r\) are
\[
m_l=\sum r_i z_i h_i^l\quad(0\le l\le4),\qquad
u=\sum r_iY_i,\qquad v=\sum h_i r_iY_i.
\]
All seven are paid by words of total grade at most seven. In particular each repeat of the signed clock is an ordinary original clock shifted by \(1-g\), **with one minus sign per repeat**. The formal `Fjet` and `Rjet` compute these from the original order-eight integral-word model, up to the common harmless factor \((8!)^2\). No original weight or total path coefficient was inverted.

**The square and why it survives collisions.** Put \(k(t)=g^2+2gt-t^2\) and \(P_B(t)=t^2-2gt+B-g^2\). Both physical first donor shifts satisfy \(P_B=0\). With \(I(p)=\sum r_i z_i p(h_i)\), set \(M_X=I(hP_B(h)(h-Z))\), \(D_X=X P_B(X)(X-Z)\), and interchange \(X,Z\) for the other two quantities. Then \(M_X=r_i z_i D_X\) as a literal polynomial identity, including at repeated abscissae. Set \(\rho_X=r_iY_i,\rho_Z=r_jY_j\). The physical identity is
\[
[I(k^2)+4k(X)\rho_X+4k(Z)\rho_Z]M_XM_Z+
4\rho_X^2D_XM_Z+4\rho_Z^2D_ZM_X=0.
\]
For an ordinary represented feature \(q\), one has \(z(q-k(h))=2Y\) and \(\sum rzq^2=0\). The ordinary side takes \(q=2Ac-c^2\). On the signed side the **detection** premise gives a pure ordinary representative of the actual signed quadratic through the individual weights. Its square is a genuine ordinary pure grade-four feature. Pointwise,
\[
r_i z_i(q_i-k_i)^2 M_X=4(r_iY_i)^2D_X.
\]
This uses no reciprocal, even for \(z_i=0\). Multiplying the displayed square by \((X-Z)^2\) puts it entirely in the seven measured numbers: \((X-Z)\rho_X=v-Zu,\ (X-Z)\rho_Z=Xu-v\). This is the Lean `gate`. The separate polarization theorem proves over **any commutative ring** that it is at most quadratic in \(B\), with degree drops and repeated clocks retained.

**What is and is not certified.** The two physical necessary equations, word-to-integral transfer, degree bound, and finite-index-free square are native, under the hypotheses above. The exact Python comparison in `original.py` separately integrates the seven original polynomial words and evaluates the gates in the full clock algebra for \(d_7\) and \(d_{28}\). In both orientations it obtains zero constant coefficient and invertible linear and quadratic coefficients. Its nonzero roots in the normalized scale \(B/g^2\) agree with the independent [earlier field calculation](../sdirk-eight-depth-seven-detected-double-ends-impossible/README.md). **This coefficient specialization is not yet part of the native theorem.** The [undetected source theorem](../sdirk-eight-depth-seven-bilateral-blind-source-native/README.md) has different hypotheses and remains separate.

**Replay.** With python-flint 0.9.0 run `python3 -B original.py --repo "$REPO"` and compare `original-exact.txt`. The independent stdlib `python3 -B direct.py` checks 1,680 literal readings in nonsymmetric ten-row matrices plus zero-weight and collision cases in the algebraic square, without treating the fixtures as order-eight methods. Compare `direct-exact.txt`. For the native proof use `python3 -B replay.py plan --repo "$REPO"` to reproduce `closure.txt`, then `python3 -B replay.py run --repo "$REPO" --build "$EMPTY_BUILD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH"`. Its 16 public axiom prints match `native-exact.txt`; the inherited diagnostic exception remains source- and transcript-pinned, and no new file emits a warning.
