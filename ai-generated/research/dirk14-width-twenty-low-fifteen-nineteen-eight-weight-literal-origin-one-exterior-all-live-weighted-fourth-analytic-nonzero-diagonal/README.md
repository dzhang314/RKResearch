# The first weighted fourth debut has a nonzero diagonal

**Theorem.** In the real normalized width-twenty seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class, exactly one ordinarily weighted exterior singleton, and a noninvariant \(U=F_6^0\). Suppose the first physically weighted nonorigin raw is the fourth proper retained debut and the three preceding proper heads are live. If all five exterior ghosts precede the third proper raw, the actual diagonal of the weighted fourth raw is nonzero.

This is an analytic contradiction from the true scalar and marked equations of that weighted-fourth placement. It includes either physical site for the second proper row and either value of the earlier tap recovery pivot. Together with the [separate late-ghost exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-late-ghost-gram-p251-companion/README.md), this weighted-fourth placement requires all five ghosts before the third proper raw and a nonzero terminal diagonal. No claim is made about a different first weighted raw or about the unrestricted 20–21 stage interval.

## 1. The equations to compare

Use units in which the actual fourth proper clock is \(1\). The earlier proper clocks are \(a,b,c\), all distinct and outside \(\{0,1\}\). The third proper raw is physical \(9\), the weighted fourth is \(10\), and the true order-seven prefix output \(\boldsymbol\beta^{\mathsf T}\) is its actual terminal row. Let \(\delta=A_{10,10}\), \(z=\beta_9\) and \(\eta=A_{99}\) be the normalized entries. Assume \(\delta=0\). By the [true third-tap and affine-row reduction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-third-tap-elimination/README.md), the integral Gram determinant \(\Gamma=\Delta\) is nonzero (using the pure proper-role incompatibility proved in the late-ghost packet). Its first-adjoint multiplier is therefore zero. The [separate nonzero third-tap theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-nonzero-third-tap/README.md) gives \(z\ne0\), so actual first adjoint column \(9\) gives \(\eta=1-c\). The calibrated Hermite column identity now reads
\begin{equation}
           z=\omega_c(1-c)+\zeta_c,\qquad
           \omega_s=H_s(1),\quad \zeta_s=K_s(1)\quad (s=a,b,c),
\tag{1}
\end{equation}
with the same Hermite primitives \(H_s,K_s\) as in the [weighted-fourth calibration](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-calibration/README.md). All \(\omega_s\) are nonzero.

Write \(\mathbf h\) for the genuine sixth head restricted to the three early proper raws. The calibration gives \(\boldsymbol\omega^{\mathsf T}\mathbf h=0,\ \sum_s s\omega_s h_s=0\); its marked equation at \(\delta=0\) is \(\sum_s\zeta_s h_s=0\). The two covectors \((\omega_s)_s,(s\omega_s)_s\) are independent, since all entries \(\omega_s\) are nonzero and the three clocks are distinct. Therefore
\begin{equation}
      w(s)\coloneqq \frac{\zeta_s}{\omega_s}=w(c)+q(s-c)
              \quad(s=a,b,c),\qquad
      \xi_s\coloneqq(s-c)\omega_s
\tag{2}
\end{equation}
for a scalar slope \(q\). No assumption on its sign is used.

## 2. Hermite interpolation fixes the earlier ghost row

Use the same primitive operator \(J_s f=\int_0^s f(x)\,dx\) as in the calibration. The polynomials used in the comparison are
\begin{equation}
             G(x)\coloneqq x(x-a)(x-b)(x-c),\qquad
             P_c(x)\coloneqq x(x-a)(x-b)(x-1).
\tag{3}
\end{equation}
For each \(f=G,xG,P_c\), both \(J_xf\) and \((x-c)J_x f\) have degree at most seven and a double zero at \(0\). The latter has value \((s-c)J_s f\) and derivative \(J_s f\) at \(s=a,b,c\): the derivative's extra term \((s-c)f(s)\) vanishes at each of those three labels. Interpolation of these two primitives using the actual \(H_s,K_s\) on the space with a double zero at \(0\) gives the exact identities
\begin{equation}
 \begin{split}
     J_1 f&=\sum_s\omega_sJ_s f+\sum_s\zeta_s f(s),\\
     (1-c)J_1 f&=\sum_s\xi_s J_s f+\sum_s\zeta_s J_s f .
 \end{split}
\tag{4}
\end{equation}
With (2) these combine to
\begin{equation}
       (1+q)\sum_s\xi_s J_s f
           =[1-c-w(c)]J_1 f+w(c)\sum_s\zeta_s f(s).
\tag{5}
\end{equation}

We must earn \(1+q\ne0\). If \(q=-1\), apply (5) to \(G,xG\); their values at all three labels vanish. At least one of \(J_1G,J_1(xG)\) is nonzero because \(\Gamma\ne0\). Thus \(w(c)=1-c\), and then \(w(s)=1-s\) for all three \(s\). Put \(\tau(x)=\prod_s(x-s)\) for this calculation. The explicit Hermite formulas give
\begin{equation}
 \frac{K_s(1)}{H_s(1)}
  =\frac{1-s}{1-(1-s)\,[\,2/s+\tau''(s)/\tau'(s)\,]} .
\tag{6}
\end{equation}
Here the common \(V_s(1)/V_s(s)\) is nonzero, as is \(1-s\). Equality to \(1-s\) would therefore force \(2\tau'(s)+s\tau''(s)=0\) for all three \(s\). But \(2\tau'(x)+x\tau''(x)\) has degree two and leading coefficient \(12\). This contradiction proves \(q\ne-1\).

Set \(k\coloneqq [1-c-w(c)]/(1+q)\). By the actual affine-row result of the parent, the combination of the first three proper rows with coefficients \(\boldsymbol\xi\) has ghost taps \(\beta_i L_\xi(c_i)\) for an affine \(L_\xi\). Its two true scalar moment equations on \(G,xG\) are
\[
       J_1(L_\xi f)=\sum_s\xi_sJ_s f\qquad(f=G,xG).
\]
Indeed the scalar discrepancies are in \(F_5,F_6\) and the combination kills them; the inputs on \(0,a,b,c\) vanish and the terminal output weight is zero. By (5) the constant polynomial \(k\) solves these two equations. The coefficient matrix has determinant \(\Gamma\ne0\), so \(L_\xi=k\) identically. This saves an additional slope or real sign assumption.

## 3. Use the last physical tap to get the contradiction

Apply the true row combination to \(P_c\). This degree-four input has zero values at \(0,a,b,1\), and \(\xi_c=0\); the only two combined rows are earlier than \(c\). Therefore the physical output of the combination is exactly its ghost part. Scalar quadrature then gives
\begin{equation}
                    \sum_s\xi_sJ_sP_c
                           =k[J_1P_c-zP_c(c)] .
\tag{7}
\end{equation}
In contrast, (5) gives
\[
          (1+q)\sum_s\xi_sJ_sP_c
               =[1-c-w(c)]J_1P_c+w(c)\zeta_c P_c(c).
\]
Compare with (7) and cancel \(P_c(c)\ne0\). The sign of the omitted proper contribution in (7) is negative, hence
\begin{equation}
                     [1-c-w(c)]z+w(c)\zeta_c=0 .
\tag{8}
\end{equation}
By (1) and (2), \(z=\omega_c[1-c+w(c)]\) and \(\zeta_c=\omega_c w(c)\). Substitution in (8) gives exactly
\[
       0=\omega_c\bigl([1-c-w(c)][1-c+w(c)]+w(c)^2\bigr)
         =\omega_c(1-c)^2 .
\]
This is impossible because \(\omega_c\ne0\) and \(c\ne1\). The proof does not divide by the affine tap \(L_\xi\), its original slope, or the earlier pivot \(N(c)\). No new finite-field calculation is needed.

## Replay

Source-only pin and checksum verification. The previously checked p251 input is used only for the Gram guard; no other residue-prime or companion replay is invoked here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
