# Sixth pole, no extra origin: structure at a coalescing fourth residue

**Exact scope.** On the original real ordinary width-20 DIRK14 exact rank tuple \((12,14,15,16,18,19,20)\), take \(\dim U=0,\ f_5=3\), hidden cubic, a zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans, and a literal exterior unweighted first ghost. Use the actual principal array dropping only the other exterior pure axis. The first physical pole is the sixth proper retained debut and has no extra retained origin before it. At a compatible place above seven assume the true \(\lambda\) is a unit, \(\alpha\) has negative valuation, and the fourth proper clock has residue 1 on the scale where the earlier clock \(e\) is exactly 1, as in the [negative-half source](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-sixth-no-extra-origin-p7-alpha-pole-negative-half-exclusion/README.md). We prove a local structure statement, **not an exclusion**. In this branch the fourth and fifth clocks are on the scaled Gauss line, at the two nonzero roots of its critical-level residual quadratic (counting possible multiplicity); the fifth actual diagonal has positive valuation. The \(\lambda\)-pole case is untouched.

## 1. Initial guards and both scaled clocks

Use \(q=a-\rho\) for one cleaned Gauss label \(a\) on the \(e=1\) scale, and the valuation \(v(q)=1,\ v(7)=6\). Write \(O_{\ge s}\) for valuation at least \(s\). None of the actual tableau coefficients is assumed to have integral valuation. The common first-three part of the negative-half source (before selecting the fourth residue) gives
\[
 r=1/2+O_{\ge4},\quad t=1+O_{\ge4},\quad \lambda\equiv1/4,\quad
 c\equiv1/2,\quad \kappa/\alpha_0=-2+O_{\ge4},\qquad v(\mu_0)=-4 .
\]
The relabeling of the first two numerical roots used to arrange \(e=1\) does not change physical rows. Let \(f(z)=\overline{P_4(1+qz)/q^4}\), \(f_0=f(0)\), \(g(z)=(f(z)-f_0)/z^2\). In that source \(f_0,g(0)\ne0\), \(f'(0)=0\). Its normalization and proof of the leading \(V\) relation likewise precede any use of the negative-half choice:
\[
 \overline{q^4\mu_0}=\frac1{120f_0},\qquad
 \overline{q^2 V(1+qz)}=\frac{g(z)}{60f_0}.
\tag{1}
\]
Indeed the coefficientwise product with \(W_3(1+qz)/q^2\) reduces to \(z^2g(z)/(120f_0)\), and the monic-scaled \(W_3\) factor is primitive with reduction \(z^2/2\). This is not an evaluated \(z^2\) division at a later clock.

Use the physical \(d,X,\eta\) and the exact row equations of the [sixth-row source](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-sixth-no-extra-origin-exact-rows-and-unit-fits-support/README.md) (its Sections 1–2, without the unit-\(\alpha\) hypothesis of Section 3). Thus \(d\) is fourth, \(X\) fifth, \(\eta\) the fourth diagonal, \(B=U(d)/d,\ A=1+B\), and \(\eta A=(d-t)B\). Here \(A\equiv3/2,B\equiv1/2\), and \(\eta\) has positive order. In
\[
 Jp_1(d)-\eta d W_3(d)=\mu(d)P_4(d)
\tag{2}
\]
the left side is a unit with residue \(-1/120\) and \(\mu(d)/\mu_0\equiv-1\). Hence \(v(P_4(d))=4\). If \(v(d-1)<1\), each complementary Gauss factor would have order \(v(d-1)\), impossible. By (1), \(b=\overline{(d-1)/q}\) is a root of \(g\), and is nonzero by \(g(0)\ne0\). In particular \(v(d-1)=1\), \(\overline{\eta/q}=b/3\).

The exact fifth commutator is
\[
 {\cal K}(x)=(x-\rho)[(x-d-\eta-L(x))V(x)-x(x-d-\eta)L(x)]
        +\eta^2 d (d-\rho)P_4(x)/P_4(d),\qquad {\cal K}(X)=0,
\tag{3}
\]
where
\[
 L(x)=-t-A\alpha_0-\frac d c(\ell-A V_2)x,\quad
 \ell=1/4-\lambda,\quad V_2=1/5-\lambda\kappa .
\tag{4}
\]
Coefficientwise, \({\cal K}/\mu_0^2\) is integral with reduction \(-12(x-1)^4\). Indeed \(L/\mu_0\) reduces to \(6(x-1)\), \(V/\mu_0\) to \(2(x-1)^2\), and the term involving \(P_4(d)^{-1}\) has positive order after this scaling (use \(v(P_4(d))=4,\ v(\eta)=1,\ v(d-\rho)\ge1\)). Its unit leader makes \(X\) integral with residue 1. Moreover the coefficients of \(L/\mu_0-6(x-1)\) have order at least one, since all parameters in (4) after this scaling have the displayed constant reductions up to order one. Specifically \(d-1\) and all complementary root deviations from 1 have order at least one, \(\lambda\) is recovered from \(Jp_0(r)/P_4(r)\) using a unit denominator and \(r-1/2,t-1\) have order four, and \(V_2/\mu_0=2+O_{\ge4}\). If \(0<T=v(X-1)<1\), then \(v(L(X))=T-4\) and \(v(V(X))=2T-4\) by \(V=(Jp_1-\mu P_4)/W_3\), as \(v(W_3(X))=2T,\ v(P_4(X))=4T,\ v(\mu(X))=-4\). In (3) the first term has order \(4T-8\) (the \(-LV\) contribution strictly dominates the other contributions), while the second has order at least \(4T-1\). Impossible. Thus \(v(X-1)\ge1\). Put \(z=\overline{(X-1)/q}\).

## 2. The exact grade-five interpolation and the pole value

Let \(\Delta=d-1\), \(W_4=(x-d)W_3,\ p_2=xW_4\), \(M(x)=Jp_1(x)\), \(N(x)=Jp_2(x)\), and let \(R_3\) be the paid cubic error fit for the physical \(p_2\). Set
\[
 F(x)=-\frac{N(x)}{(x-r)P_4(x)},\qquad
 G(x)=-\frac{\mu(x)N(x)}{(x-r)M(x)},\qquad R_r=R_3(r).
\]
We use \(F,G\) at the three actual distinct nodes \(1,t,d\). All denominators here are nonzero: \(M\) is a unit there by its residue, and all three are live proper \(R\) nodes with \(P_4\ne0\). The exact four calibrations of \(R_3\) give
\[
 \frac{R_3(\rho)}{W_4(\rho)}
  =-F[1,t,d]+\frac{R_r}{(\rho-r)(r-1)(r-t)(r-d)} .
\tag{5}
\]
For this, write \(R_3(x)=R_r+(x-r)I_2(x)\). At \(1,t,d\), \(I_2(x)=(x-\rho)F(x)-R_r/(x-r)\). The interpolating quadratic for the first term is \((x-\rho)\) times the quadratic interpolant of \(F\), minus \(F[1,t,d](x-1)(x-t)(x-d)\). For the second term, \(1+(x-r)\) times the quadratic interpolant of \(-1/(x-r)\) is the cubic vanishing at \(1,t,d\) and equal to 1 at \(r\). This proves (5) before reduction. Its second summand is bounded: \(R_r=-(r-\rho)N(r)/P_4(r)\) is integral and every displayed linear factor in its denominator is a unit.

At \(1,t\), \(F=G\). At \(d\) equation (2) yields exactly
\[
 F[1,t,d]=G[1,t,d]-\frac{\eta d N(d)}{M(d)P_4(d)} .
\tag{6}
\]
Indeed \(F(d)-G(d)=-N(d)(M(d)-\mu(d)P_4(d))/[(d-r)M(d)P_4(d)]\), and \(W_3(d)=(d-r)(d-1)(d-t)\); the latter two factors are divided only in the actual field.

Write \(y=x-1\). With \(r=1/2+O_{\ge4},t=1+O_{\ge4}\), one may use the base primitive
\[
 M=-1/120+y^3/6+3y^4/8+y^5/5,\qquad
 J[(x-1)p_1]=1/120+y^4/8+3y^5/10+y^6/6
\]
up to coefficientwise error \(O_{\ge4}\). The base ratio of the second primitive to \(M\) is \(-1-20y^3-60y^4+O(y^5)\), and \(N/M=J[(x-1)p_1]/M-\Delta\) exactly. In the power series ring at 1, \(M,x-r\) have unit constants and \(\mu/[\mu_0(x-r)]=-2+O_{\ge4}\) coefficientwise. Thus
\[
 G[1,t,d]=\mu_0(-40\Delta-120\Delta^2)+O_{\ge-1}.
\tag{7}
\]
The coefficientwise estimate is valid despite \(v(t-1)=4\): the second divided differences of \(y^k\) are the complete homogeneous polynomials of degree \(k-2\) in \(0,t-1,\Delta\) for \(k\ge2\), and zero at degrees zero and one. Hence this step does not bound divided differences by inverse small clock gaps.

For the other term in (6), the fourth relation gives
\(\eta=\Delta/3-2\Delta^2/9+O_{\ge3}\). For clarity, write \(a_1=\sum_\gamma(\gamma-1)\) over the four complementary roots. Then \(P_4(0)=1+a_1+O_{\ge2}\), \(P_4(1/2)=1/16+a_1/8+O_{\ge2}\); evaluating \(Jp_0/P_4\) at \(r\) gives \(\lambda=1/4-a_1/2+O_{\ge2}\). It follows that \(c=(1-a_1)/2+O_{\ge2}\), \(\ell=a_1/2+O_{\ge2}\), and \(B=1/2-\Delta/2+O_{\ge2}\). This gives the stated \(\eta\) expansion by \(\eta=(d-t)B/(1+B)\). Also \(\mu(d)=-\mu_0(1+2\Delta)+O_{\ge0}\), \(N(d)/M(d)=-1-\Delta+O_{\ge3}\), and \(M(d)-\eta dW_3(d)=-1/120+O_{\ge3}\). Using (2) to replace \(1/P_4(d)\), we get
\[
 -\frac{\eta d N(d)}{M(d)P_4(d)}
   =120\mu_0\eta(1+\Delta)^2(1+2\Delta)+O_{\ge-1}
   =\mu_0(40\Delta+(400/3)\Delta^2)+O_{\ge-1}.
\tag{8}
\]
Combining (6)–(8) gives \(F[1,t,d]=(40/3)\mu_0\Delta^2+O_{\ge-1}\). Its order is exactly \(-2\), and
\[
 \frac{P_4(d)}{\eta^2d}F[1,t,d]\equiv1
\tag{9}
\]
by (1), \(P_4(d)/q^4\equiv f_0\) from (2) or \(g(b)=0\), and \(\eta/q\equiv b/3\).

Let \(Q=Jp_0(\rho)\), \(E=(\rho-t)Q-A M(\rho)\), and let \(K=K_Tp_1(\rho)\) denote the actual first-pole read. The exact sixth-row formulas give
\[
 w_\rho R_3(\rho)
 =\frac{P_4(d)K}{\eta^2 d}\frac{R_3(\rho)}{W_4(\rho)}
 =-d E X/c-N(\rho).
\tag{10}
\]
The sign in the first equality follows from \(W_4(\rho)=(\rho-d)W_3(\rho)\) and the original \(w_\rho=-w_d K/(\eta^2d W_3(\rho))\). Its coefficient of \(K\) is a unit with residue \(-1\) by (5),(9) (the bounded term has order at least two after multiplication). The right side is a unit with residue \(-1/30\): \(E\equiv1/80\), \(N(\rho)\equiv1/120\), \(d,X\equiv1\), \(c\equiv1/2\). Hence \(K\equiv1/30\).

## 3. The fifth scaled label and its diagonal

The exact affine polynomial \(H_1\) from the sixth-row source gives
\[
 K=(\rho-d-\eta)M(\rho)-\frac{dE}{c}H_1(X),\qquad
 H_1(X)=-(1+V_2)X+\frac{V(0)}d .
\]
The first term has positive order, \(dE/c\equiv1/40\), so \(H_1(X)\equiv-4/3\). On the other hand \(V_2/\mu_0=2+O_{\ge4}\), \(V(0)/\mu_0=c/\lambda=2+2a_1+O_{\ge2}\), and therefore
\[
 \overline{H_1(X)/(\mu_0 q)}=-2(z+b-\sigma),\qquad \sigma=\overline{a_1/q}.
\]
The left side is zero because \(H_1(X)\) is integral and \(v(\mu_0 q)=-3\). The monic \(g(z)\) has linear coefficient \(-\sigma\), so \(z=\sigma-b\) is its other root, which is also nonzero since \(g(0)\ne0\). This does not require distinct residues for \(d,X\).

Finally \(V(0)=\alpha_0 c\) gives an exact rearrangement of (4),
\[
 L(X)=-t-\frac d c[(A+\ell)X+A H_1(X)].
\tag{11}
\]
Using \(H_1(X)\equiv-4/3\) yields \(\overline{L(X)}=-1-2(3/2-2)=0\). The equality is for the true fifth diagonal on the principal array, not a hypothetical fitted stage. Thus the two scaled labels and the positive valuation of that diagonal are necessary in the stated branch. Nothing here excludes this branch or enlarges the scope of the earlier unit-fit selector.
