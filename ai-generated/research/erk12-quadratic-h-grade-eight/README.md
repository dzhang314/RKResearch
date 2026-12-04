# A quadratic size-five raw mode with a mixed-term cancellation

This is a real algebraic strict **fourteen-row** inlet with true fourth Beta through size eight, true fifth Beta through size seven on thirteen, and true third Beta through size seven on fourteen. Its old quartet has a nonzero size-five source response to a **second difference**, while the actual mixed products of the chain discrepancy and this size-five discrepancy cancel under cubic interpolation. Unlike the earlier [rational third-difference inlet](../erk12-raw-quartet-rational-seventeen), the mixed \(D H\) exclusion furnished by that quartic setup does not apply to this raw model. There is not a width-seventeen Beta-two extension in this packet, nor an ordinary bound.

## 1. Two actual raw input effects appear at different grades

Use the six-row tape of the [early live-e construction](../erk12-early-live-e-two-mode-inlet). Its two actual primitive defects at child size five have amplitudes \(L(T),K(T,w)\). After the two genuine derivative donors at \(w,r/h\) the \(L\)-mode amplitude is independently controllable while keeping \(K=0\).

The old two rough rows at \(e=2h\) define affinity parameters 0 and 1. Put new physical rows at parameters 2 and 3, both still at \(e\), and perturb their size-five child primitives in the same original shape mode \(\varepsilon_t\), with amplitudes \(\eta\) and \(3\eta\). Their incoming lower primitives are unaltered. In the parameter \(t\) this perturbation is \(\eta t(t-1)/2\). The raw chain discrepancy \(D(t)\) is affine in \(t-1/3\), so their mixed product with the quadratic size-five amplitude has degree at most three. Cubic interpolation at \(1/3\) therefore annihilates the **actual mixed rooted mark**. The normalized replay checks this identity at the final constructed matrix, not only in a nominal tape.

The physical second difference \((1,-2,1,0)\) on the quartet kills the linear raw effects and genuinely reads \(\eta\varepsilon_t\) on an original size-six unary. This is permitted for Beta six through six, before the first rooted square of a size-three child (at size seven). The third difference \((-1,3,-3,1)\) annihilates both ingredients at these early grades; it is used only as a separate later high control. The explicit coefficient check uses nonzero \(\eta\), and the physical order is \(z,r,t=2,a,b,t=3\) after the old six rows.

## 2. A small scalar system for a non-Jacobi mode

Choose \(h=1/5,w=3/2,r=1/4,a=3/5\), and let \(b\) be the small real root of
\[
 547239b^2-481888b+34264=0 .
\]
The guarded rational isolation is around \(0.0780154802457\). Let \(R_6\) be the nodal polynomial on the six old effective scalar sites \(\{0,z,r,a,b,e\}\), with \(z=wh\), and put \(A_m=\ell_m R_6\). These choices make \(5A_3 A_5=4A_4^2\) exactly. Take a degree-five \(G\) agreeing with the actual prescribed amplitude on \(0,z,r\). Solve for its remaining three coefficients by
\[
 A_5\ell_3G=A_3\ell_5G,\qquad
 A_5\ell_4G=A_4\ell_5G,\qquad
 6A_4\ell_6G=5A_5\ell_5G .
\]
These are the three nonsingular linear conditions in the checker. At \(e\), choose the previous \(\eta\) so that the virtual cubic evaluation \(t=1/3\) has precisely \(G(e)\); the other two free amplitudes are realized physically at \(a,b\). The model is not globally Jacobi; in particular \(\ell_5G\ne0\).

On these old six effective sites take degree-five Beta-six cardinals, using cubic weights on the quartet. Add the exact second difference to obtain a true Beta-six row through size six. Append a distinct nonunit clock \(x=1-6\ell_6G/\ell_5G\), approximately \(0.8025650339\), with literal Beta-five adjoint. At \(x\) the new mode is the value of
\[
 \widehat G=G-\frac{\ell_5G}{A_5}R_6.
\]
This follows by subtracting old physical moment contributions in the adjoint. The scalar relations give \(\ell_3\widehat G=\ell_4\widehat G=\ell_5\widehat G=0\) and control the residual leaf mark. Thus the Beta-five and Beta-four scalar and linear marked requirements through size seven are compatible on thirteen rows. The Beta-four scalar rule already pays degree seven because \(\ell_4((X-x)R_6)=0\). The Beta-three rule already pays degree eight because \(\ell_3((X-x)R_6)=0\) and the preceding Beta-four equality. In particular the leaf marks from these polynomial relations are budget-valid, rather than a comparison using unpaid scalar moments.

## 3. Actual largest-unary payments

Use the cubic interpolation row for the pooled raw mass. Add a small chosen multiple \(1/1000\) of the cubic-null third difference to the Beta-five row, and \(25/3000\) to the Beta-four reference. This preserves all low and quadratic marks. The ratio ensures \(p_4(I-C)=5q_5\) for the unsplit physical fourth-Beta reference \(p_4\), including the cubic-null coefficients. The new fourteenth stage duplicates the nonunit clock \(x\), sharing its Beta-four mass, and its literal Beta-four adjoint is the true Beta-five row.

The highest unary equations of the Beta-four and Beta-three references are paid on actual rooted inputs. Form the true through-five null spaces on each available strict prefix. The missing last-width projection fixes the cubic-null coefficient of the third-Beta reference by rational arithmetic in the guarded quadratic field. Pay the remaining order-six input reads using the resulting rank-five matrix, reconstruct stages 13 and 14, and replay. These changes leave the actual primitives through size five unchanged, including the earlier quadratic correction. The independent unscaled recurrence verifies the same upper outputs of 85, 200, and 85 original trees in addition to the normalized tests.

For the displayed choice of high phase, killing both old raw output directions in a subsequent two-row leaf transfer forces the pair of clocks \(\{e,1\}\). This is a checked constraint on this fixed phase, not an exclusion of all possible completions. No later grade is claimed.

## Replay

Use Python 3 and python-flint and set RK_RESEARCH_DIR to the research directory. The public early tape is pinned by exact hash. All asserted rooted equalities are verified in the exact rational polynomial quotient with the stated real root isolation.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
