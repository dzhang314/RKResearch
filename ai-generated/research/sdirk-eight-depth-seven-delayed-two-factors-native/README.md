# Two diagonal factors at active depth seven

Let \(A,b\) be a lower-triangular tableau of positive width at most ten over a characteristic-zero field. Suppose it has order at least eight in the rooted-tree sense, common nonzero diagonal \(g\), and **no eight-edge strict path ending at an individually nonzero output weight**. The native theorem `Delayed.Bank.depth_seven_two_factors` proves
\[
d_7(g)=0\qquad\text{or}\qquad d_{28}(g)=0.
\]
Here the subscripts are degrees, not numbers of real roots. A separate exact rational Sturm computation finds three positive real roots of \(d_7\), ten positive real roots of \(d_{28}\), no nonpositive roots, and no overlap. Hence there are thirteen possible **real diagonal values on this branch**, not thirteen tableaux; no root is asserted realizable. An eight-edge path is outside both this factor conclusion and this candidate count. This is a native necessity result for depth seven, not an overall stage bound.

The second, more general native statement, `Delayed.Bank.two_factors_at_fixed_sites`, takes any finite stage index, order eight, \(g\ne0\), nonzero scalar tall moment, and a rising profile of height seven for \(N=A-gI\). It only requires that labels 2, 3, 4 and 5 are singletons and that their last two clocks satisfy \(2(1-g-c_4)=3(1-g-c_5)\). No early clock mean, nonzero individual middle weight, positivity, or matrix-rank condition is needed. In the actual tableau the [common rising cover and proven reflected mean](../sdirk-eight-depth-seven-bilateral-four-factors-native/README.md) supply those sites in both surviving true incoming-height layouts, \(\{1,5\}\) and \(\{1,6\}\). The retimed labels are not claimed to be true reverse heights.

**Why two further bilinear equations hold.** Put \(C=\mathrm{diag}(A\mathbf1)\), \(x=c_2\), \(y=c_5\), and \(p=b^TN^7\mathbf1\). Using only original rows and columns, put
\[
\begin{aligned}
V&=p(C-xI)N^2\mathbf1-\bigl[b^TN^4(C-xI)N^2\mathbf1\bigr]N^3\mathbf1,\\
W&=p\,b^TN^2(C-yI)-\bigl[b^TN^2(C-yI)N^4\mathbf1\bigr]b^TN^3 .
\end{aligned}
\]
The two columns in \(V\) vanish below active label 3. At its singleton, the two calibrating reads through \(b^TN^4\) cancel their values. Thus \(V\) is supported at active labels at least 4. Dually \(W\) is supported at labels at most 3. It follows that \(WV=WCV=0\), even if either calibrated vector vanishes. No pivot is inverted. The actual order pays every expanded reading: each word contains at most seven operators. The formal proof uses the scaled scalar reads \(40320\,b^T(\cdots)\mathbf1\) and proves their normalization. Both new equations remain bilinear in \(x,y\).

**Eliminating the two clocks.** With \(c_4=(3y+g-1)/2\), add the existing covariance between labels 2 and 4, taken across the singleton at 3. Write the three rows in the order \(xy,x,y,1\). Their signed \(3\times3\) minors \(\Delta_i\) satisfy \(\Delta_i=\Delta_3(xy,x,y,1)_i\) at a common finite pair, whether or not \(\Delta_3\) vanishes. Consequently \(\Delta_0\Delta_3-\Delta_1\Delta_2=0\). The literal integral-coefficient circuit has the exact factorization
\[
\Delta_0\Delta_3-\Delta_1\Delta_2=-5800621768704\,g^{12}L(g)^4d_7(g)^2d_{28}(g).
\]
Here \(L=40320p\) up to sign. It is already nonzero for the physical cover. The integer multiplier and \(g\) are nonzero. Nothing is divided by a minor or by a function of a middle clock.

**Reproduce independently.** From this packet, with python-flint 0.9.0 and the checkout root in `REPO`:

* `python3 -B generate.py --repo "$REPO" --emit "$EMPTY"` reconstructs all integer rows from rooted factorials, checks the original factorization, and regenerates `SDIRK8DelayedCorners{0,1}.lean` byte-for-byte under an empty directory.
* `python3 -B direct.py --repo "$REPO"` instead integrates polynomials in \(t\) directly over the rationals, using \(Nf=\int_0^t f(s)\,ds-gf\). It compares all eight literal corners and the full affine identity at 117 distinct integer diagonals. For fixed corners a seven-operator reading has degree at most seven in \(g\); the substituted covariance has degree at most 16, and each new row has degree at most 21. The full minor identity has degree at most \(2(16+21+21)=116\), making the interpolation exhaustive. The same script performs the independent Sturm and coprimality checks.
* `python3 -B replay.py plan --repo "$REPO"` reproduces the 403-source closure. For a pristine native replay use `python3 -B replay.py run --repo "$REPO" --build "$EMPTY_BUILD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH"` with Lean 4.36.0, its pinned Mathlib, and no project objects in those paths. Compare each of the three outputs to its corresponding `*-exact.txt`. The independent importer checks twelve endpoints using only standard axioms. The inherited, individually hashed `GradedProducts` warning and a separate older informational tactic message are recorded. All eleven new modules are warning-free. The Sturm root counts are exact Python certificates, not claims discharged by the Lean importer.
