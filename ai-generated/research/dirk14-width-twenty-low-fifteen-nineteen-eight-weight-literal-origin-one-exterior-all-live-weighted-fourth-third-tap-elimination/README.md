# An exact elimination of the surviving third tap at a first weighted fourth debut

**Scope.** Work in the real normalized width-twenty seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, one ordinarily weighted exterior singleton, and a noninvariant \(U=F_6^0\). The first physically weighted nonorigin raw is the fourth proper retained debut, and the first three proper heads are live. In the main statement all five exterior ghosts are physically **before** the third proper debut. Thus the third and fourth proper raws are actual stages \(9\) and \(10\); the tap from \(10\) into \(9\) is nonzero by the [separate third-tap theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-nonzero-third-tap/README.md).

The exact equations below eliminate that tap and the stage-nine diagonal from a necessary condition on the four proper clocks and the weighted-fourth diagonal. The pivot for explicitly recovering the tap is not assumed nonzero. At its zeros the two numerator tests and the stated affine boundary remain necessary. This is a restriction, not an exclusion of the earlier-ghost placement or a new unrestricted lower bound.

## 1. An invertible moment pair and a true row relation

Use units in which the weighted fourth clock is \(1\); its original clock is a nonzero \(r\). Call the earlier three normalized proper clocks \(a,b,c\) in physical order and let \(A\) and \(\boldsymbol\beta^{\mathsf T}\) be the actual scaled width-ten leading block and its order-seven output row. Write \(\delta=A_{10,10}=\beta_{10}\). By the [true grade-five normal](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-normal/README.md) and the [Hermite calibration](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-calibration/README.md), the ghost output is \(\kappa\alpha\) with \(\kappa\ne0\), the actual grade-five rank is nine, and the first adjoint discrepancy is a scalar \(\lambda\) times its displayed normal.

For scalar polynomials, use the same primitive operator \(J_s\) as in the calibration. Define
\begin{equation}
 \begin{split}
 G(x)&\coloneqq x(x-a)(x-b)(x-c),&
 B_j&\coloneqq J_1(x^jG)-\delta G(1)\quad(0\le j\le2),\\
 \Delta&\coloneqq B_0B_2-B_1^2,&
 \mathbf V_j&\coloneqq \bigl(J_s(x^jG)\bigr)_{s=a,b,c}.
 \end{split}
\tag{1}
\end{equation}
The physical terminal-column equation of the normal theorem reads \(\delta^2=-\lambda\Delta/G(1)\). If \(\Delta=0\) it gives \(\delta=0\), then \(\Gamma=0\) for the integral Gram determinant in the calibration. But the [p251 clock incompatibility](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-late-ghost-gram-p251-companion/README.md#why-all-eligible-roles-are-tested-in-just-three-factor-fields) forbids \(\Gamma=0\) together with the marked-Hermite equation at \(\delta=0\) on **any** four distinct nonzero original proper roots of the weighted hull: the two homogeneous tests in that argument depend only on those labels. Here those two tests have been earned by the normal equation and the calibration, not by a late-ghost assumption. Hence
\begin{equation}
                 \Delta\ne0,\qquad \lambda=-\frac{\delta^2G(1)}{\Delta}.
\tag{2}
\end{equation}
This argument does not presume the location of the last ghost.

For a row combination \(\boldsymbol\xi=(\xi_s)_{s=a,b,c}\) orthogonal to the true sixth head \(\mathbf h\), write \(L_{\boldsymbol\xi}\) for the affine polynomial such that its combined actual tap at ghost \(i\) is \(\beta_i L_{\boldsymbol\xi}(c_i)\). Such an affine polynomial exists by the [physical look-ahead proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-physical-lookahead/README.md#3-one-late-ghost-determines-the-head-direction-by-two-mask-moments): the three genuine ghost rows are \(\alpha\) times quadratics, and the quadratic coefficient vector is proportional to \(\mathbf h\) by \(AF_5\subset F_6\). This part does not use any last-ghost placement. The affine polynomial is unique because \(\alpha\) is supported at at least four distinct ghost clocks.

On \(G,xG\) the true scalar primitive discrepancies are in \(F_5,F_6\), respectively. The first vanishes on the three proper raws and the second is killed by \(\boldsymbol\xi\). The polynomial inputs vanish at all the early non-ghost clocks. Replacing the ghost sum by the exact degree-six scalar output of the width-ten tableau, with its actual terminal contribution subtracted, gives
\begin{equation}
 \begin{bmatrix}B_0&B_1\\ B_1&B_2\end{bmatrix}
 \begin{bmatrix}L_{\boldsymbol\xi}(0)\\ L'_{\boldsymbol\xi}\end{bmatrix}
    =\begin{bmatrix}\boldsymbol\xi^{\mathsf T}\mathbf V_0\\
                     \boldsymbol\xi^{\mathsf T}\mathbf V_1\end{bmatrix}.
\tag{3}
\end{equation}
The scalar output applications in (3) have degrees at most six. These are exact identities of the actual rows, not output identities of a pooled tableau.

Let \(\omega_s=H_s(1)-\delta H_s'(1)\) be the calibrated Hermite normal, which kills both \(\mathbf h\) and its clock multiple, with \(\omega_s\ne0\) for each \(s\). The calibration gives \(\boldsymbol\omega^{\mathsf T}\mathbf V_j=B_j\). From (2)–(3), \(L_{\boldsymbol\omega}=1\). In other words \(\boldsymbol\omega^{\mathsf T}\) applied to the first three proper rows of \(A\) gives **exactly** the \(\boldsymbol\beta\) taps on all five ghost coordinates, including any inactive coordinate.

## 2. One marked test and one adjoint column fix a quadratic in the true tap

Assume now that all five ghosts precede the third proper raw. Introduce
\begin{equation}
  z\coloneqq\beta_9=A_{10,9},\qquad
  \eta\coloneqq A_{99},\qquad
  \zeta_c\coloneqq K_c(1)-\delta K'_c(1),
\tag{4}
\end{equation}
where \(K_c\) is the same degree-seven Hermite primitive as in the calibration. On the degree-six input \(K_c'\), the discrepancy is genuinely in \(F_7\), and \(\boldsymbol\omega\) kills its two-dimensional trace on \(a,b,c\). The three primitive values \(K_c(s)\) are zero. Also \(K_c'\) is zero at \(0,a,b\) and one at \(c\); column \(9\) enters the earlier three proper rows only through \(A_{99}\). Their combined ghost row is \(\boldsymbol\beta|_{\mathrm{ghosts}}\) by (3). Exact scalar output on \(K_c'\) therefore gives \(0=K_c(1)-z-\delta K_c'(1)+\omega_c\eta\), or
\begin{equation}
                                   z=\omega_c\eta+\zeta_c .
\tag{5}
\end{equation}
In particular the actual stage-nine diagonal can always be substituted out using the earned \(\omega_c\ne0\).

For the first adjoint column define, with \(\ell_0=M_1-M_0x\) from the normal theorem,
\begin{equation}
 P_c(x)\coloneqq x(x-a)(x-b)(x-1),\qquad
 S_c\coloneqq \frac{J_1(\ell_0P_c)}{P_c(c)},\qquad
 H\coloneqq \omega_c(\delta+c-1)-\zeta_c .
\tag{6}
\end{equation}
All four labels are distinct, so \(P_c(c)\ne0\). In physical column \(9\) the normal is \(z\ell_0(c)-S_c\) and the actual discrepancy is \(z(\eta+\delta+c-1)\); the only two rows in that column are \(9,10\), with \(\beta_{10}=\delta\). Combining with (5) gives the monic quadratic
\begin{equation}
              z^2+[H-\omega_c\lambda\ell_0(c)]z+\omega_c\lambda S_c=0 .
\tag{7}
\end{equation}
Thus there are at most two possible third taps even if the scalar recovery pivot below vanishes. For example, when \(\delta=0\), (2) gives \(\lambda=0\), and the independently earned \(z\ne0\) gives \(\eta=1-c\) and \(z=(1-c)\omega_c+\zeta_c\). The zero diagonal is not assumed in (5)–(7).

## 3. A scalar condition eliminates the tap without assuming a rank

Choose now \(\xi_s=(s-c)\omega_s\), which is head-orthogonal because \(\boldsymbol\omega\) kills both head traces, and has \(\xi_c=0\) and nonzero entries at \(a,b\). Define the following polynomials in \(\delta\)
\begin{equation}
 \begin{split}
 X_j&\coloneqq\boldsymbol\xi^{\mathsf T}\mathbf V_j\quad(j=0,1),\\
 N(x)&\coloneqq (B_2 X_0-B_1 X_1)+(B_0 X_1-B_1 X_0)x,\\
 B&\coloneqq N(c),\qquad
 E\coloneqq\frac{J_1(NP_c)-\Delta\boldsymbol\xi^{\mathsf T}
                                  \bigl(J_sP_c\bigr)_{s=a,b,c}}{P_c(c)} .
 \end{split}
\tag{8}
\end{equation}
Equation (3) says \(N=\Delta L_{\boldsymbol\xi}\). Test the same actual row combination on \(P_c\), of degree four, so its primitive discrepancy is killed even on each proper raw separately. Its scalar values vanish at \(0,a,b,1\); the combination uses only the rows at \(a,b\), which precede \(c\) and have no tap into its actual raw. Thus the combined output consists of the ghost terms \(\beta_i L_{\boldsymbol\xi}(c_i)P_c(c_i)\). Multiply by \(\Delta\) and compare with the true scalar quadrature of \(NP_c\) of degree at most five. The only non-ghost output omitted is \(zN(c)P_c(c)\), and we obtain
\begin{equation}
                                             zB=E .
\tag{9}
\end{equation}
No ghost clock is required to be distinct from \(c\).

Multiplying (7) by \(B^2\), substituting (9), and using (2) gives the claimed proper-clock equation
\begin{equation}
   \Delta E^2+
   [\Delta H+\omega_c\delta^2G(1)\ell_0(c)]BE
             -\omega_c\delta^2 G(1)S_c B^2=0 .
\tag{10}
\end{equation}
It has degree at most seven in \(\delta\): both \(B,E\) have degree at most two, \(\Delta\) has degree at most one, and \(\omega_c,\zeta_c\) are affine. The formulas in this paragraph are polynomial in \(\delta\) for fixed proper clocks. Any denominators in these formulas involve only nonzero proper differences or the constant terms of the fixed scalar integrations, not \(B\) or a weight. Also no assertion is made that (10) has nonzero coefficients for every proper quadruple. When \(B\ne0\), the actual \(z=E/B\) and \(\eta=(E/B-\zeta_c)/\omega_c\) are uniquely recovered. When \(B=0\), (9) gives \(E=0\) and (7) still bounds the two physical values.

## 4. A square-integral boundary at the zero pivot, and the b-at-seven physics

For this choice of \(\boldsymbol\xi\), \(L_{\boldsymbol\xi}\) is nonzero even at the exceptional pivot. For the two-root argument define
\begin{equation}
       G_2(x)\coloneqq x(x-a)(x-b),\qquad I(x)\coloneqq G_2(x)^2 .
\tag{11}
\end{equation} If its combined ghost row were zero, applying the same true scalar tests \(G_2,xG_2\) at \(a,b\) would give \((\xi_a,\xi_b)\) in the left kernel of their primitive matrix. That matrix is invertible: a nonzero kernel input of degree at most four would have a primitive of degree at most five with three distinct double roots \(0,a,b\). Therefore \((\xi_a,\xi_b)\ne0\) proves the assertion.

If \(B=0\), then \(L_{\boldsymbol\xi}\) is a nonzero multiple of \(x-c\). The degree-five input \(I'\) vanishes at \(0,a,b\), with primitives zero at \(a,b\); its discrepancy belongs to \(F_6\). Because \(\xi_c=0\), its combined output at those two actual earlier raws vanishes; hence the ghost part of the true scalar output on \((x-c)I'\) is zero. The extra physical \(c\)-contribution is killed by \(x-c\), and the endpoint contributes \(\delta(1-c)I'(1)\). The input degree is six. Integration by parts now yields
\begin{equation}
        (1-c)\bigl[I(1)-\delta I'(1)\bigr]=J_1 I>0 .
\tag{12}
\end{equation}
The positivity uses the square of a nonzero real polynomial, not nodes ordered by numerical size or nonnegative weights. If \(I'(1)\ne0\) this fixes \(\delta\); otherwise it gives \(c=1-J_1 I/I(1)<1\) with \(I(1)>0\). It is valid in either physical location of the second proper raw.

If \(b\) is physical stage \(7\), exactly one ghost is later than \(b\) and before the third raw, at stage \(8\), since there are five ghosts and the origin is the only other earlier class. Its clock \(d\) has \(\alpha_8\ne0\) by the look-ahead argument, hence \(\beta_8\ne0\). The actual earlier rows used by \(\boldsymbol\xi\) cannot tap that new column, so \(L_{\boldsymbol\xi}(d)=0\). It follows that \(N'\ne0\) and \(d=-N(0)/N'\); in particular \(B=0\) in this placement means exactly \(d=c\), not absence of an active ghost. The separate relation \(L_{\boldsymbol\omega}=1\) gives \(\omega_c A_{9,8}=\beta_8\), because the \(a,b\) rows precede stage \(8\). In actual column \(8\) the first adjoint only uses rows \(8,9,10\), so after division by the earned \(\beta_8\ne0\) it gives
\begin{equation}
      A_{9,8}=\frac{\beta_8}{\omega_c},\qquad
      A_{88}=1-d-\delta+\lambda\ell_0(d)-\frac{z}{\omega_c}.
\tag{13}
\end{equation}
These formulas neither merge the two raw stages when \(d=c\) nor appeal to anything beyond the original triangle. No last-ghost clock is fixed by this argument when \(b\) is physical stage \(8\).

## Replay

Source-only pin and checksum verification. The earlier modular exclusions are exact pinned dependencies; no additional factor arithmetic or Lean run is needed to replay this packet.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
