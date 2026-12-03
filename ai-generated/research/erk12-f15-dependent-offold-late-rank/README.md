# Five true late directions on the off-old dependent family

The verified [off-old order-eleven tableau](../erk12-f15-dependent-offold-nineteen-eleven) has five locally independent real coordinates after imposing its seven original equations. All six five-by-five deletion minors of the six genuine remaining order-twelve payments are nonzero at that point. The two released degrees of freedom therefore control actual high conditions, not just an old/raw representation. This is an exact local rank and scalar reduction, not the existence of a point paying any further set of conditions.

## 1. Original high equations with the effective mark

Keep the notation of the preceding construction, \(A=1-a,\ B=1-b\), the actual raw pair \(\nu\), visible \(v\), effective \(\gamma\) and actual \(Nv=\tau K+\sigma v\) on the nonterminal raw sites. Let \(P=K_5(X)(X-h)(X-e)\), \(P_\star=(X-z)P\), \(N_4=(X-a)(X-b)(X-w)(X-1)\), and \(W_{12}=N_4K_9/(X-w)\). In particular the last expression equals \(K_9(X)(X-a)(X-b)(X-1)\). With
\[
 H=(X-z+\gamma-w)P,\qquad k=\ell_7-[X^4]K_5,\qquad
 T=1-X ,
\]
its leading two high coefficients are those of \(r_3+k r_2\). Write \(u_\star=z+w-\gamma,\ q_1=he+(h+e)u_\star,\ q_0=-he u_\star\); thus \(H=r_3+k r_2+q_1r_1+q_0r_0\). This high source vanishes at \(h,e\), so only its literal \(z\to w\) original old tap can act. The original \(N_4\) quartic functional kills the old cardinal \(C_w\) by actual scalar support.

The two safe quartics are still \(Q_i=\widehat I(N_4 L_i)=0,\ i=0,1\). Their exact original covariance and rank proofs apply to the true safe and low spans in this off-old point. For the mixed fourth test the exact scalarization, **modulo** those two safe equations, is
\[
 Q_{\mathrm{s}}=
 \int_0^1 N_4 I_X H+
 \frac{I(X W_{12})}{5}
 +\frac{-a+12b+12-9\gamma-5w}{45}\epsilon_{12}=0 .             \tag{1}
\]
To derive it, use the actual raw \(d_4v=-(13/45)(A+2B)\epsilon_{12}\), by the same raw factorization and paid third equation (the ratios of the true \(v\) components are unchanged by the release). Then \(I(N_4 K_9)=I(XW_{12})+w\epsilon_{12}\) and \(\epsilon_{13}=(-[X^8]K_9+a+b+1)\epsilon_{12}-I(XW_{12})\). Inserting in the original mixed covariance gives exactly \(Q_{\mathrm{s}}=Q_{\mathrm{mix}}+q_1Q_1+q_0Q_0\). The two independent literal recursions verify this uneliminated identity at every one of the 20 mixed size-seven inputs.

The other three tests are the original \(\nu V(L_2)^{a,b}=0\), the true \(H_a(L_1)=0\) and the true \(H_a(L_3+kL_2)+v_a(\ell_7/8-[X^8]K_9/9)+K_9(a)/9=0\), where \(H_a(L)=V_a(L)-v_a[X^8]L\). The \(K_9(a)/9\) in the last test is now live. These are appropriate genuine rooted tests: after the exact order-eleven equations, the paid \(w,\nu\) reads give the real visible line and the first coordinate sets its normalization on the mixed unary. The proof that the six further tests suffice follows the earlier contact proof with \(\gamma\) instead of \(a\) in the leaf-mark normalization, and \(\nu Nv=\tau\nu K\) in the unary. In particular the safe size-eight bush double unary forces \(\nu V(L_2)=0\), and all fourth tests and the fifth original mark follow with the same true grades. No residual value in these checks is treated as zero unless paid.

## 2. Two exact scalar eliminations for further continuations

As before put \(\mathbf m(F)=(I(TX^jF))_{j=0}^2\) and \(\ell=-B^2(1,a,a^2)^{\mathsf T}/[A(3B-2A)]+(1,b,b^2)^{\mathsf T}\). The proportionality between the determinant \(\det[\ell,\mathbf m((X-z)P),\mathbf m(I_X P)]\) and the true \(\nu\) value of the safe bush unary does not require the \(a\) response of \(P_\star\) to be zero. In the three actuator column determinant, the first and third columns have zero \(w\) coordinate, so only the second column's \(w\) coordinate contributes. The individual norm, raw Vandermonde and \(w\) pivot remain live. Consequently the same affine \(z\) condition is necessary and sufficient for that higher paired test, with its zero-slope cases left separate.

Also write \(n_j=I(TX^jP_\star)\) and \(D_a=\lambda_a P_\star(a)(a-b)(a-1)\). The actual mass cardinal condition is
\[
 w(n_1-bn_0+D_a)=n_2-bn_1+aD_a .
\]
Its denominator has an independently earned physical guard: exact scalar integration gives \(n_1-bn_0=(a-b)\lambda_a(1-a)P_\star(a)+(w-b)B_w(1-w)K_9'(w)\). The first term is \(-D_a\), so the denominator is exactly \((w-b)B_w(1-w)K_9'(w)\), nonzero on the actual \(w\) recipient pivot. The only other singular case in *these two eliminations* is the already explicit affine \(z\) slope. Off this slope, both late clocks can thus be calculated in a reduced, fully real simultaneous system without imposing extra clock order or weight signs.

## 3. Exact five-direction rank and replay

The complete seven-equation pivot in \((s_0,b,x_0,w,h,e,z)\) is nonzero at the certified exact point. The remaining free coordinates are \((u,y_0,\theta,\varepsilon,\lambda_a)\); their derivatives are calculated using the full real interval Schur complement through the seven actual original equations. The six tested rows are \(Q_0,Q_1,Q_{\mathrm{s}},\nu V(L_2)^{a,b},H_a(L_1),H_a(L_3+kL_2)+v_a(\ell_7/8-[X^8]K_9/9)+K_9(a)/9\). Replacing the original mixed by (1) only adds the explicit multiples of the safe equations. Every five-row subset has a rigorously nonzero determinant in this Schur derivative, with the six values printed in rank.log. This is not an inference of common zeros from nonzero minors, nor a general impossibility result for this family.

Python 3 and python-flint; set RK_RESEARCH_DIR to the canonical ai-generated/research in an out-of-tree replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B rank.py | cmp - rank.log
    python3 -B verify.py | cmp - verify.log

The two literal rooted recursions independently replay the 20 original mixed quartic covariance values, the original safe size-eight paired failure, and the scalar \(w\)-pivot identity at the pinned true order-eleven point.
