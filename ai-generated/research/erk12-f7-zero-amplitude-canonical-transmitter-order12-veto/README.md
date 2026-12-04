# The single-mirror \(7+12\) terminal transmitter cannot reach order twelve

Normalization of the signed pair: formulas below use rough scores \(+1,-1\). More generally, for scores \(+s_0,-s_0\) with \(s_0\ne0\), use the weighted mirror difference \(d=s_0(\mathbf v_m-\mathbf v_r)\), replace the literal mirror covector by \(\nu=s_0\nu_{\rm literal}\), and divide each literal transmitting tap by \(s_0\). All subsequent uses of mirror differences and taps refer to these normalized quantities. The identities and row counts are unchanged.

This note excludes two fixed-head, single-rough-pair nineteen-stage layouts through real ordinary order twelve. Both use the rational seven-stage dense-four head and cubic decoder \(D\), the first rough row \(r\) with zero raw row at nonendpoint reflected clock \(a\), the second rough copy (mirror) of opposite nonzero score at the **same** zero pooled clock, and ten honest base raw rows. All ten honest physical scores are nonzero. The first honest nonendpoint row is honestly supplied by the single early rough donor at \(b=a+Q(a)/Q'(a)\), with nonzero tap, as in the strict order-eleven construction. Only the two old endpoints have scores within the old head.

The mirror row may occur anywhere after \(r\). Its actual primitive is \(A_r\mathbf v-\nu z(\mathbf v)\), where \(z(\mathbf v)=\mathbf v_{\rm base}-ED\mathbf v_F\) and \(\nu\) can use only prior base donors. Any honest row after the mirror may have an arbitrary added compensated tap \(s_i(\mathbf v_m-\mathbf v_r)\). The base honest rows satisfy the usual true \(H_5\) honesty. Write \(T=1-X\) for reflected clocks, \(K=T(T-1)\), \(Q=K^2\), \(Q_j=\lambda^\mathsf T T^jB\), \(D_j=Q_j-\lambda^\mathsf T T^{j+1}/(j+1)\), and \(\Omega_j=\sum_i\lambda_iT_i^j s_i\).

- In the **retained endpoint layout** there are nine distinct nonendpoint honest clocks and the last honest clock is \(w=0\) in reflected coordinates (sections 0–2).
- In the **interior-only layout** there are ten distinct nonendpoint honest clocks, with no retained endpoint (section 3).

There is no sign or pointwise-adjoint hypothesis. The result does not cover two genuinely different rough primitive directions, a different head, or arbitrary nineteen-stage tableaux.
## 0. The retained endpoint forces the three canonical covectors

For the actual order adjoint
\[
 d_j^{\mathrm{RK}}=\mathbf b^\mathsf T T^j A-\mathbf b^\mathsf T T^{j+1}/(j+1),
\]
the transmitting calculation gives
\[
 d_j^{\mathrm{RK}}\mathbf v
 =(D_j+a^j\nu)z(\mathbf v)
 +\left(\Omega_j+\frac{a^{j+1}}{j+1}\right)
                (\mathbf v_m-\mathbf v_r).
\]
It vanishes on each original normalized profile with \(|t|+j+1\le12\).

The small original child profiles through four have zero compensated raw discrepancy, so mirror and initial rows give the same short tree profiles at every grade. In particular their input profiles through five agree. The original unary size-six equations have scalar weights everywhere except at the two rough copies: the honest \(H_5\) conditions handle the normal raw rows, the terminal transmission sees zero input difference, and the old scored endpoints are exact through six. The signed pair then makes \(\nu EH_5=0\), so its primitive errors match at grade six. The old/nominal head rank gives the genuine original vector \(\mathbf R=\mathbf e_r+\mathbf e_m\) at grade six with zero old and nominal pieces. Thus
\[
                     \mathbf b^\mathsf T(\mathbf R\odot A\mathbf R)=0
\]
is an original linear combination of conditions through twelve. Its only possible contribution is the scored mirror: \(A_r\mathbf R=0\), \(A_m\mathbf R=-\nu_r\). Hence \(\nu_r=0\). The real extension \(A\mathbf R\) has old part zero, mirror difference zero and raw base \(l=B e_r\); its first honest entry is nonzero.

The short profiles and \(\mathbf R\) all have zero mirror difference, so the possibly nonzero coefficient \(\Omega_0+a\) is irrelevant on them. Short sources through size eleven span \(EH_{11}=EKP_8\), whose restrictions to the nine distinct nonendpoint honest labels are onto. The two highest ranks beyond \(H_9\) also follow by appending the corresponding short corollas, whose source polynomials add the next monic degrees. The real \(\mathbf R\) supplies raw coordinate \(r\), and causality with \(T_w=0\) handles \(w\). Therefore \(D_0=-\nu\).

For \(d_1^{\mathrm{RK}}\), short sources through ten have zero mirror difference and supply \(EH_{10}=EKP_7\). Again use the real \(\mathbf R\) and the terminal zero coordinate. The remaining possible row \(D_1+a\nu\) is supported on the nine honest nonendpoint coordinates and has the form \(\sigma L\) there, with \(L_i=1/(K(T_i)R'_9(T_i))\). This is the one-dimensional annihilator of \(EKP_7\).

If \(\sigma\ne0\), apply the original \(d_1^{\mathrm{RK}}\) to \(A\mathbf R\) and its one, two, and three reflected leaf marks. Their grades are seven through ten and their mirror differences are all zero (the two rough clocks agree). Thus \(\sigma L, \sigma TL,\sigma T^2L,\sigma T^3L\) all kill \(l\) on the nine interior labels. These span the cubic cofactor space, so the interior values of \(l\) are \(K(T_i)p(T_i)\) for \(p\in P_4\), with no constraint on \(l_w\). The five exact original \(d_j^{\mathrm{RK}}\) on the mask \(\mathbf R\), \(j=1,\ldots,5\), give \(\sum_i\lambda_i T_i^j l_i=0\): the mask's mirror difference and \(\nu_r\) are zero. Testing those five moments by the coefficients of \(T p\) yields
\[
         0=\sum_{\mathrm{int}}\lambda_i T_i K(T_i)p(T_i)^2
           =\int_0^1 T K(T)p(T)^2\,dT .
\]
The zero-reflected terminal does not enter, and both scalar endpoints vanish in the integrand. Its degree is at most eleven, and the integral is strictly negative because the contact is genuinely nonzero. This contradiction forces \(\sigma=0\), hence \(D_1=-a\nu\).

Let \(v\) be the last nonunit honest donor. If the mirror precedes \(v\), then \(\nu_v=0\) by causality, whereas \(Q_1(v)=0\) because its only later base receiver is the zero-reflected endpoint. The forced \(D_1=-a\nu\) would give \(\lambda_v v^2/2=0\), impossible. The mirror therefore follows \(v\), so only the retained endpoint can transmit and \(\Omega_1=0\) for **any** value of its tap. Now \(d_1^{\mathrm{RK}}\) makes the mirror profiles agree through ten, so \(\nu\) kills actual base discrepancies through nine. Similarly \(d_2^{\mathrm{RK}}\) makes \(D_2\) kill actual base discrepancies through nine, since its mirror-difference term and \(\nu\)-term are already zero there. The two rows vanish at \(r,w\) and are both affine cofactors on the nine nonendpoint labels. If independent, they and their first and second \(T\)-marks would span the full cubic cofactor space and all kill \(l\) (use actual grades seven through nine). The identical endpoint-safe \(TKp^2\) test is impossible. Thus \(D_2\) is proportional to \(\nu\). Its proportion is forced by the last nonunit donor \(v\): the only later base receiver has \(T=0\), so \(Q_1(v)=Q_2(v)=0\) and \(\nu_v=\lambda_v v^2/(2a)\ne0\). It follows that
\[
                      D_2=-\tfrac23av\,\nu .
\]

## 1. Four actual original reads would contradict the one-donor contact

We now use the just-forced identity \(D_1=-a\nu\) and the resulting original mirror agreement through size ten. In particular \(\nu\) annihilates every actual base discrepancy through size nine. The short spaces through sizes nine, eight, and seven are \(EH_9=EKP_6\), \(EH_8=EKP_5\), and \(EH_7=EKP_4\).

The first rough pair has nonzero size-five primitive amplitude \(Q(a)\), matches at both copies, and has no counterpart at the second clock \(b\). The old/nominal rank therefore supplies the real grade-six vector \(\mathbf R=\mathbf e_r+\mathbf e_m\). Its extension has old vector zero, mirror difference zero and raw base \(l=B e_r\); its first honest entry is the nonzero contact tap \(B_{b,r}\). Multiplication by \(T^i\) increases its grade by at most \(i\) and leaves its old part zero.

On the nine honest nonendpoint labels, use \(R_9(T)=\prod_i(T-T_i)\) and \(L_i=1/(K(T_i)R'_9(T_i))\). Annihilation of \(EKP_5\) is precisely the three-dimensional quadratic cofactor space \(L_iP_2(T_i)\); annihilation of \(EKP_4\) gives the four-dimensional cubic cofactor space. The raw coefficients of the covectors used below at \(r,w\) vanish:
- \(\nu\) does so by the real mask and causality, and belongs to the affine cofactor space because it kills \(EH_9\).
- \(T\nu\) is quadratic.
- \(N=\nu B\) kills \(EH_8\) by one extension of each actual short source, peeling the compensated endpoint-vanishing polynomial (degree at most four); \(\nu_w=0\) also kills the transmitting correction. It has zero \(r\)-coordinate by the real extension of \(\mathbf R\) and zero terminal coordinate by causality.
- \(D_3\) kills \(EH_8\) by the original \(d_3^{\mathrm{RK}}\) conditions, since the actual mirror difference and \(\nu\) reads already vanish at that grade. The same test on \(\mathbf R\) gives \((D_3)_r=0\), and \(T_w=0\) and causality give \((D_3)_w=0\).

All four covectors \(\nu,T\nu,N,D_3\) annihilate \(l\). Moreover \(T^2\nu,TN,TD_3\) annihilate \(l\) where needed: use \(\nu\) on the grade-nine twice-marked extension of \(\mathbf R\); \(\nu\) on the grade-nine extension of the once-marked \(l\), with terminal correction killed by \(\nu_w=0\); or \(D_3\) on the grade-eight once-marked \(l\). These are original profile grades, not additional polynomial ansatz equations.

If \(\nu,T\nu,N,D_3\) span the full quadratic cofactor space, at least one of \(T\nu,N,D_3\) has a genuine quadratic coefficient. Its \(T\)-mark gives a cubic cofactor which also annihilates \(l\). Thus all four cubic cofactors annihilate the nine interior coordinates of \(l\). Those nine values must be \(K(T_i)p(T_i)\) for \(p\in P_4\). There is deliberately **no claim about its terminal value**.

The five original adjoint reads on \(\mathbf R\) for \(j=1,\ldots,5\) give \(\sum_i \lambda_iT_i^j l_i=0\), since the rough mask has zero mirror difference and \(\nu_r=0\). The reflected endpoint contributes nothing to these five reads. Combine them with the coefficients of \(Tp(T)\). The nonendpoint values give
\[
     0=\sum_{\mathrm{int}}\lambda_iT_i K(T_i)p(T_i)^2
       =\int_0^1 T K(T)p(T)^2\,dT .
\]
Both scalar endpoints give zero, and the polynomial has degree at most eleven, so the last equality uses exact ordinary scalar quadrature only. The integral is strictly negative for nonzero \(p\), and \(p(b)\ne0\) because the physical contact is nonzero. This contradiction shows the quadratic span has dimension at most two.

The two rows \(\nu,T\nu\) are independent: the one-receiver column has \(\nu_v=\lambda_v v^2/(2a)\ne0\), and its nonzero affine cofactor cannot vanish at eight of the nine distinct clocks. Consequently both \(N,D_3\) must belong to their span. Since \(N_v=0\), this would make \(N=\eta(T-v)\nu\) for a scalar \(\eta\).

## 2. The three literal tail columns forbid that rank-two alternative

The tail calculation is homogeneous; divide the clocks and corresponding tap units by \(v\), so the last nonunit clock is \(1\). Let \(z,t\) be its preceding two honest clocks in reverse chronology. They are distinct from each other, \(0\), and \(1\). For a donor of normalized clock \(u\), denote \(a\nu_u/\lambda_u\) in these rescaled units by \(h_u\). The last two actual columns give
\[
       h_1=\tfrac12,\qquad h_z=\tfrac12 z^2(3-2z),\qquad
       aN_z/\lambda_z=\tfrac12 z^2(z-1).
\]
Thus \(3-2z\ne0\) and \(\eta=1/(3-2z)\); a zero \(h_z\) would contradict \(N_z\ne0\).

At donor \(t\) the three receivers have clocks \(0,z,1\). Their values of \(a\nu_i/\lambda_i\) are the values of the polynomial \(zX+(1-2z)X^2/2\). The canonical pure first and second receiver moments are \(t^2/2-h_t\), \(t^3/3-2h_t/3\), so \(N=\eta(T-1)\nu\) gives the exact scalar equation
\[
      z(t^2/2-h_t)+\tfrac{1-2z}{2}(t^3/3-2h_t/3)
                               =\eta(t-1)h_t.
\]
Its coefficient denominator \(D=2z^2-z-3t\) cannot vanish in a tableau. If it did, \(t=z(2z-1)/3\) and the constant term could vanish only at \(z=2\) or \(z=-1\), which gives \(t=z\) or \(t=1\) respectively (zero \(t,z\) were already excluded). Thus
\[
          h_t=-\frac{t^2(2z-3)((2z-1)t-3z)}{2D}.
\]

At the same three receiving clocks \(X^3=(z+1)X^2-zX\). Hence the literal normalized defect \(D_3/\lambda\) at donor \(u\) is
\[
     (z+1)(u^3/3-2h_u/3)-z(u^2/2-h_u)-u^4/4 .
\]
The unique fit in \(\operatorname{span}(\nu,T\nu)\) to its already determined values at \(u=1,z\) would read \((k+\beta(u-1))h_u\), where \(k=-1/2\) and \(\beta=(z-1)/(2(2z-3))\). Substituting the forced \(h_t\), the actual residual against that fit is
\[
                      \frac{3t^2(z-t)^2(t-1)}{4D}.
\]
It is nonzero on every admissible tail. Thus \(N,D_3\) cannot both lie in \(\operatorname{span}(\nu,T\nu)\), contrary to section 1. This proves the scoped veto.

## 3. Replacing the retained endpoint by a tenth nonendpoint clock also fails

The size-six arguments, the true mask \(\mathbf R\), the necessary \(\nu_r=0\), and the genuine extension \(l=B e_r\) used in section 0 still hold unchanged. Since the short \(EH_{11}=EKP_8\) has dimension nine on ten distinct nonendpoint labels, it leaves only a **constant** cofactor row \(D_0+\nu=\sigma L\), now using the ten-node nodal polynomial. The raw \(r\)-coordinate is zero by the real mask. The actual \(d_0^{\mathrm{RK}}\) on \(A\mathbf R\) and its first four \(T\)-marks (grades seven through eleven) then makes \(\sigma T^jL\), \(0\le j\le4\), annihilate \(l\). Their mirror differences are zero because \(\nu_r=0\). If \(\sigma\ne0\), the five independent quartic cofactors force **all ten** honest entries to be \(K(T_i)p(T_i)\), \(p\in P_4\). The actual pure moments on \(\mathbf R\) now give, by testing with \(p\) itself,
\[
       0=\sum_{\mathrm{honest}}\lambda_iK(T_i)p(T_i)^2
         =\int_0^1 K(T)p(T)^2\,dT,
\]
a contradiction at the nonzero contact. Thus \(D_0=-\nu\).

If the mirror precedes the last honest donor \(v\), its \(\nu_v=0\) contradicts \(D_0(v)=-\lambda_v v\ne0\). Therefore the mirror is terminal and no honest row can transmit. The original \(d_0^{\mathrm{RK}}\) now only sees the nonzero factor \(a\) times the mirror difference, so the mirror profiles agree through size eleven and \(\nu\) kills actual base discrepancies through ten.

On the ten nonendpoint labels \(\nu,D_1\) are both affine cofactors (they kill \(EH_{10}\)), while \(N=\nu B,D_2\) are quadratic cofactors (they kill \(EH_9\)). Each has zero \(r\)-coordinate, and the moment and extension arguments are as above. The first three \(T\)-marks of \(\nu,D_1\), and the first two of \(N,D_2\), all kill \(l\): for \(N\) apply \(\nu\) after one further extension. This uses grades at most ten for \(\nu,D_1\) and at most nine for \(D_2\). If \(\nu,D_1\) are independent, their marks span all quartic cofactors and the same \(\int K p^2\) contradiction follows. Thus \(D_1\) is proportional to \(\nu\), with \(D_1=-(v/2)\nu\) from the last honest column. Similarly, if either \(N\) or \(D_2\) is independent of \(\nu,T\nu\), the corresponding quadratic span and its first two marks generate every quartic cofactor. Consequently \(N,D_2\in\operatorname{span}(\nu,T\nu)\) and \(N=\eta(T-v)\nu\), since \(N_v=0\), \(\nu_v=\lambda_v v\ne0\).

Normalize the last honest clock to one and call the previous two \(z,t\). Put \(h_u=\nu_u/\lambda_u\) in rescaled units. The first two trailing columns give
\[
           h_1=1,\quad h_z=z(2-z),\quad
           N_z/\lambda_z=z(z-1),\quad \eta=\frac1{2-z}.
\]
The denominator \(2-z\) is nonzero because \(N_z\ne0\). The fit of \(D_2/\nu\) as a linear polynomial determined at \(1,z\) is \(k+\beta(u-1)\) with \(k=-1/3,\ \beta=-(z-1)/(3(2-z))\). On the two later honest receivers \(z,1\), the coefficient ratio \(h\) equals \(z+(1-z)X\), so at donor \(t\) the rank-two \(N\) condition is
\[
       z(t-h_t)+(1-z)(t^2/2-h_t/2)=\eta(t-1)h_t .
\]
Its denominator \(z^2-z-2t\) cannot vanish: if it did, the constant term forces \(z=3\) or \(z=-1\), giving \(t=z\) or \(t=1\). Finally the literal \(X^2=(z+1)X-z\) at the two receiving clocks makes the actual \(D_2\) residual against its fitted span
\[
                      \frac{2t(z-t)^2(t-1)}{3(z^2-z-2t)} ,
\]
again nonzero. This is the interior-only contradiction.

The strict order-eleven transmitter remains valid. Neither keeping a retained endpoint with arbitrary compensated mirror placement, nor replacing it by a tenth distinct interior clock, produces order twelve in this single-zero-pool-mirror architecture. The companion exact program checks the head ranks, both tail factors, singular branches and original grade costs. No unrestricted bound changes.
