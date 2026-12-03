# Where the single reverse rank excess enters with three quadratic-seed clocks

Consider a real strictly explicit 25-stage Runge–Kutta tableau satisfying the ordinary rooted conditions through order sixteen. Assume eighth pure rank nine, zero first reverse seed, reverse rank \(\dim L_6=7\), and exactly three numerical labels on the nonzero quadratic-seed sites. Use
\[
 \begin{gathered}
 \mathbf y\coloneqq\mathbf1-A\mathbf1,\qquad Y\coloneqq\operatorname{diag}(\mathbf y),
 \qquad N\coloneqq A^{\mathsf T},\qquad \mathbf w\coloneqq Y\mathbf b,\\
 \mathbf d\coloneqq2N\mathbf w-Y\mathbf w,\qquad
 \mathbf f\coloneqq4N(Y^2\mathbf w)-Y^3\mathbf w,\qquad
 U\coloneqq\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}.
 \end{gathered}                                                               \tag{1}
\]
Order the three seed labels \(u,z,a\) by their **last physical seed sites** \(j_u<j_z<j_a\). In particular no order on the values \(u,z,a\) is assumed. Let \(\mathbf d_x\) denote \(\mathbf d\) restricted to its physical seed sites of label \(x\), extended by zero elsewhere.

## 1. The quadratic seed's second clock mark supplies a genuine new direction

By the [third-rank theorem](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md), \(L_2=\operatorname{span}\{\mathbf d,Y\mathbf d\}\), \(L_3=U+\mathbb R\mathbf h\) of rank four, and \(L_4=U+\operatorname{span}\{\mathbf h,Y\mathbf h\}\) by the [cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). In fact
\[
                              N(Y^2\mathbf d)\notin L_3.                      \tag{2}
\]
Otherwise \(NU\subseteq L_3\), since \(N\mathbf d\in L_2\) and \(N(Y\mathbf d)\in L_3\). Take \(U\) as the invariant subspace and **\(L_3\) itself as the target** in the [paid reverse outgoing theorem](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean), with gain two and the reversed physical chronology. The hypotheses hold: \(U\) is invariant by numerical fibre interpolation and annihilates the constant by the paid flag; the [failed-block detector](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean) supplies at least two unmatched nonzero labels; all primitive discrepancies for input degree at most three lie in \(L_3\) by the [paid primitive law](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean). The only additional inclusion, \(NU\subseteq L_3\), is the current supposition. The theorem would give \(\dim L_3\ge\dim U+2=5\), contrary to rank four.

Thus there are precisely two structural alternatives for the adjoint image modulo \(U\):
* If \(N(Y\mathbf d)\notin U\), it generates \(L_3/U\); together with \(N(Y^2\mathbf d)\) it generates all of \(L_4/U\). The fourth scalar residual \(\mathbf f\) may or may not have a component on the same line.
* If \(N(Y\mathbf d)\in U\), then \(\mathbf f\notin U\) and it generates \(L_3/U\). The image of \(U\) under \(N\) modulo \(U\) is the single line spanned by \(N(Y^2\mathbf d)\), distinct from the line of \(\mathbf f\). In either case the cyclic line and its first clock mark are independent modulo \(U\).

These are disjoint alternatives; in the first, a nonzero fourth residual is not assumed **independent** of \(N(Y\mathbf d)\) modulo \(U\).

## 2. Three distinct late roots when the transpose generates \(L_3/U\)

Assume \(N(Y\mathbf d)\notin U\). Choose \(\mathbf h\) by subtracting the unique member of \(U\) that matches \(N(Y\mathbf d)\) at each of \(j_u,j_z,j_a\); thus \(\mathbf h\) vanishes at those three physical sites. For each original row \(\mathbf v\), let \(\widehat{\mathbf v}\) denote the same normalization, by subtracting its three values expanded in the independent signed rows \(\mathbf d_x\). The operation is linear and commutes with \(Y\), because \(Y_i=y_{j_x}=x\) on the support of \(\mathbf d_x\). Equations (1)–(2) give
\[
 \widehat{N\mathbf d}=0,\qquad
 \widehat{N(Y\mathbf d)}=\mathbf h,\qquad
 \widehat{N(Y^2\mathbf d)}=(\ell_0 I+\ell_1Y)\mathbf h,\qquad \ell_1\ne0.              \tag{3}
\]
Applying the Lagrange polynomial for one fibre gives the exact formula
\[
 \widehat{N\mathbf d_x}
        =\frac{\ell_1}{(x-x')(x-x'')}(Y-r_x I)\mathbf h,\qquad
 r_x\coloneqq\frac{x'+x''-\ell_0}{\ell_1},
 \qquad \{x,x',x''\}=\{u,z,a\}.                                               \tag{4}
\]
The three \(r_x\) are distinct. The normalization does not change \(N\mathbf d_u\), since by strictness it vanishes at all three finishers. Thus every nonzero \(\mathbf h\)-entry at or after \(j_u\) is at reflected clock \(r_u\), **including** entries at seed sites. After \(j_z\), \(N\mathbf d_z\) vanishes; its normalized row also vanishes there because any subtracted multiple of \(\mathbf d_u\) lies entirely before \(j_z\), and its values at the two other finishers are zero. The two distinct roots therefore give \(h_i=0\) for \(i\ge j_z\).

## 3. If the intervening suffix contains this head, its clock is determined by the actual affine slopes

Let \(\rho\) be the slope in the [original affine identity](../erk16-width25-eighth-nine-three-quadratic-labels-physical-affine/README.md), \(N\mathbf d=\rho(Y-a I)\mathbf d\), where \(a\ne0\). Define
\[
 k_x\coloneqq w_{j_x}/d_{j_x}\quad(x=a,z),\qquad
 \boldsymbol\delta\coloneqq\mathbf w-k_a\mathbf d_a-k_z\mathbf d_z,\qquad
 K_m\coloneqq\frac{a^m k_a-z^m k_z}{a-z}\quad(0\le m\le2).                   \tag{5}
\]
The same affine-identity proof yields \(k_a=-1/a\), and if \(z\ne0\) it gives \(k_z=-(1+2\rho(z-a)/a)/z\). If \(z=0\), then \(k_z=0\) by definition. In fact \(\boldsymbol\delta\) vanishes at and after \(j_z\): it is zero at \(j_z\) by calibration, while the quadratic identity after \(j_z\) gives \(\mathbf w=-\mathbf d/a\) there by the strict induction in that proof.

On the strict suffix \(i>j_u\), the two possible incoming signed seed contributions are those from \(a,z\). Their sum has no normalized component, while their clock-weighted sum has normalized component \(\mathbf h\) by (3). Subtract the value at the corresponding finisher times \(d_i/d_{j_x}\) at seed sites of label \(x=a,z\), and subtract zero elsewhere. The normalized incoming components are respectively \(h_i/(a-z)\) and \(-h_i/(a-z)\). The same subtraction in the first three primitive identities gives the actual equations
\[
 (N(Y^m\boldsymbol\delta))_i
     =\frac{y_i^{m+1}}{m+2}\delta_i
        +\left(\frac{\nu\,\mathbf1_{m=2}}4-K_m\right)h_i,
      \qquad 0\le m\le2,\qquad i>j_u,                                        \tag{6}
\]
where \(\nu\) is defined by \(\widehat{\mathbf f}=\nu\mathbf h\) and \(\mathbf1_{m=2}\) is the number one for \(m=2\), zero otherwise. There is no contribution from a reference \(\boldsymbol\delta\)-read: its transpose reads are zero at \(j_a,j_z\), as \(\boldsymbol\delta\) vanishes from \(j_z\) onward. The calibration at \(j_u\) is not used in (6); its signed seed fibre has no physical site on this strict suffix.

If no \(h_i\ne0\) occurs at \(i>j_u\), the \(m=0\) equation in (6) forces \(\boldsymbol\delta=0\) throughout that suffix by backward induction, since \(\delta_i=0\) when \(y_i=0\). Otherwise put \(r\coloneqq r_u\) and start at the last physical site with \(h_i\ne0\) after \(j_u\). All later \(\boldsymbol\delta\)-entries are zero by the same induction. If \(K_0=0\) at the first head, the \(m=0,1\) equations force \(K_1=0\), which would give \(k_a=k_z=0\), impossible. Hence \(K_0\ne0\). Equations (6) at this site give
\[
    r\ne0,\qquad r=\frac{3K_1}{2K_0},\qquad
    \nu=4K_2-2r^2 K_0,\qquad
    \frac{\delta_i}{h_i}=\frac{2K_0}{r}.                                     \tag{7}
\]
In particular,
\[
 r=\begin{cases}
     3\rho z/(2\rho-1), & z\ne0,\quad \rho\notin\{0,1/2\},\\[1mm]
     3a/2,             & z=0 .
    \end{cases}                                                              \tag{8}
\]
If a hypothesized suffix head fails the exclusions on \(\rho\) in (8), no such head exists. For transport without a fourth-residual component (\(\nu=0\)), the exact two-node identity \(K_2=(a+z)K_1-azK_0\) reduces (7) to
\[
                              3r^2-4(a+z)r+6az=0.                             \tag{9}
\]
The case \(z=0\) is then impossible because (8) would make the left side \(3a^2/4\ne0\). If \(z/a\in(1/2,2)\), its discriminant \(8(2a-z)(a-2z)\) is negative over \(\mathbb R\), so again no such suffix head exists.

Finally, \(N\mathbf h\in L_4\), and its normalized decomposition has zero \(U\)-coefficients on \(a,z\), since \(N\mathbf h\) vanishes at their finishers. On \(i>j_u\) it is therefore an affine multiple of \(\mathbf h\). That affine factor vanishes at the first actual head clock \(r\) by strictness; since all suffix head sites have clock \(r\), \(N\mathbf h\) vanishes throughout this suffix. Backward induction in (6) at \(m=0\) now gives \(\delta_i=(2K_0/r)h_i\) for **every** \(i>j_u\): on earlier processed coordinates this equality turns the actual incoming \(N\boldsymbol\delta\) into \((2K_0/r)N\mathbf h=0\), and the scalar \(y_i\) is invertible unless it is zero. At zero both \(\delta_i=0\) and \(h_i=0\). This allows repeated or blind physical sites and does not identify their individual coefficients.

Thus the nonzero late head, when it exists, occupies a single explicitly prescribed clock, has no signed internal transpose into this suffix, and supplies the entire remaining reflected ordinary weight there. The early chronology and the cases not specified by (9) are not excluded. This is a written structural theorem, not a new stage floor or an end-to-end Lean verification.
