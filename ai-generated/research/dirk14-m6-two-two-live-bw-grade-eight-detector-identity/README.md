# Original real DIRK14 M6 (2,2): the exact two-term grade-eight detector

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), original M6 and \(k=z=2\), live numerical \(q,bw\), an actual grade-four escape \(v=w+u\) with \(u\in U_f\), and \(e(v^2)\ne0\) for its true second reverse axis. This independently proves the two-term detector for the actual scalar leakage and the genuine square leakage. No headless chronology, prefix visibility bound, or width exclusion is part of this packet.

## 1. An exact local read on every genuine pure grade-eight vector

Use the [original live Gram and fixed cross-cardinal](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md), [proper-root cancellation](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md), [actual cube input](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md), and the [exact scalar leakage theorem](../dirk14-width-nineteen-exact-pure-scalar-leakage/README.md). Write \(T=IG-(X-1)G/8\) for its scalar polynomial; \(T(1)=1/56\), and at every proper fixed clock \(x\), \(T(x)=xL_7(x)/56\ne0\). Its exact grade-eight statement is
\[
    F_8=(U_f+w\mathcal P_4(c))\oplus\mathbb R v^2
                              \oplus\mathbb R T(c).
\]
The true \(e\) vanishes on the numerical \(B_8\), and hence on the first and last displayed summands. The literal terminal read vanishes on the first two. These are actual global evaluations, not a restriction on the ordinary signed weights of a repeated clock.

Let \(\Lambda_x\) be any real row functional on actual physical rows at one numeric clock \(x\), possibly restricted to a prefix. Suppose it kills the true local \(U_f\) and \(w\) restrictions, and normalizes the local unit to 1. Then for every \(Z\in F_8\) its exact value is
\[
  \Lambda_x(Z)=\frac{T(x)}{T(1)}Z_s
           +\frac{\Lambda_x(v^2)}{e(v^2)}\,e(Z).
 \tag{1}
\]
Indeed the first strip term is killed by the local detector, its scalar coefficient is the literal terminal read divided by \(T(1)\), and its square coefficient is the actual \(e\) read divided by \(e(v^2)\). A headless block \(x\ne\theta\), where \(\theta\) is the clock of \(e\), has no square term in (1): multiplication by \(v|_x\) preserves the true \(V|_x\) (the block is full or \(\ker d\), and \(d(v E_6)=0\) genuinely). The map is self-adjoint for its actual signed ordinary form, hence preserves the radical. On this unheaded block \(v|_x\) belongs to the radical, so \(v^2|_x\) also lies in the local core. In contrast the scalar term at a proper \(x\) is nonzero unless the literal terminal read is zero.

At any headed formal \(x\ne\theta\), the same multiplication acts on the nondegenerate two-dimensional quotient with \(1,v\) independent. It is diagonalizable because it comes from the raw diagonal map. If its distinct real eigenvalues are \(\omega_1,\omega_2\), then \(\Lambda_x(v^2)=-\omega_1\omega_2\): on the quotient \(v^2\) is \((\omega_1+\omega_2)v-\omega_1\omega_2\,1\), and the detector reads \(v=w+u\) as zero. This formula, if applied, does not assume that either amplitude is zero. At the real \(e\) clock neither such simplification is imposed; (1) retains the actual physical square read.

## 2. Both coefficients of the genuinely new head advance

Put \(t=13-m\); the fixed and moving factors from proper-root cancellation are \(f=D/J,\ g=P/J\), with \(\deg f=6-t,\ \deg g\le2-t\). Write \(\sigma\) for the full head measure \(U/K'\); actual pools are \(\mu_{qw}=-f\sigma,\ \mu_{bw}=\lambda g\sigma\), \(\lambda\ne0\). Its true moments through degree \(m-2\) vanish, and its next moment is the leading Lagrange read \(U\).

Define the genuinely pure \(Z_3=A(C^3 w)\in F_8\), using \(C^3w\in F_7\). Its two reads in (1) can be bound to actual reverse cubic coefficients. Use **forward** abscissa \(c\) for these polynomials even when the reverse transpose is written in inverse physical order. The true reverse advance \(eA\in M_7^0\) (it annihilates \(E_6\), and \(Ae_s=0\)) is uniquely \(U_r+qR_e(c)\) with \(\deg R_e\le3\). Hence
\[
         e(Z_3)=-U\operatorname{lc}(f)[X^3]R_e .
 \tag{2}
\]
Indeed \(U_r\) kills the numerical \(C^3w\); the remaining signed read is \(-\sigma(f X^3 R_e)\), whose maximum degree is \(m-1\). This is a true coefficient of the actual reverse trace, not a higher-stage \(q\) annihilation.

For the literal terminal row \(\ell_s=A_{s,*}\), define the actual signed row \(r_s=\ell_s-b+bL_7(c)\). On any true \(E_6\) input with model \(p\in\mathcal P_6\), \(\ell_s\) and \(b\) agree because the actual grade-seven pure error vanishes at the literal terminal. The \(bL_7(c)\) read is zero on that input by genuine grade \(7+6=13\) and fixed Legendre orthogonality. The literal terminal coordinate of \(r_s\) is zero by \(a_{ss}=0,\ L_7(1)=1\). Thus \(r_s\in M_7^0=U_r+q\mathcal P_3(c)\); denote its actual polynomial by \(R_s\). From \(b(C^3w)=0\), (2)'s analogous \(q\) calculation, and the true numerical \(\mu_{bw}\) identity, we obtain
\[
 (Z_3)_s
   =-U\left(\operatorname{lc}(f)[X^3]R_s
             +\lambda\operatorname{lc}(L_7)[X^{2-t}]g\right).
 \tag{3}
\]
Here \([X^{2-t}]g\) is allowed to vanish by a degree drop. The last term is the measured numerical read \(-\lambda\sigma(L_7 X^3g)\); degree at most \(m-1\) is exactly what earns its leading coefficient. No grade-fourteen \(bL_7 w c^3\) cancellation is presumed.

## 3. Replay

Both stdlib modes verify the four original canonical inputs. They independently check the two measured leakage coordinates with signed raw controls and all maximal/head-degree-drop leading-coefficient cases of (2)–(3). The physical evaluation identity is the mathematical proof above, not a native Lean result or an inference from the arithmetic controls.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
