# Both outsiders in rows four and five in the progression case

> **Verification hold.** The all-dirty result below relies on the historical `--ap-both-late-regular` check, which used the wrong sign in the scalar model. Do not use that exclusion until the corrected replay is verified.


## Both late outsiders in the progressing first five: the all-dirty SDIRK10 case

**Result.** In real strict width-fifteen SDIRK of ordinary rooted order at least ten with exactly five nonzero pooled clocks, suppose there are exactly two physical outsiders on distinct numerical clocks, both in rows 4 and 5. In the nonzero-\(\kappa\) progression branch, **the first five cannot all have nonzero quadratic defects**. This is an exclusion of the regular both-late chart. It does not exclude either actual \(g_4=0\) or \(g_5=0\), the two outsiders in rows 2/3, or unrestricted width fifteen.

The two outside weights are zero. As in the mixed progression proof, \(\gamma\) is a Gaussian clock, the five-actual-weighted-label result forces \(qG=0\), and the true last-four count gives at least nine clean Gaussian physical sites. All first-five clocks in this chart are distinct, the first three are the fixed Gaussian progression \((\gamma,\frac12,1-\gamma)\), and the four possible \(\gamma\)'s have the exact preceding \(U,T,m,B,\eta\) data from the mixed proof. Continue its notation \(v=x_4,\ w=x_5,\ \Delta=g_4-U(v)=\eta T(v)/B(v)\). Both \(T(v)\) and \(T(w)\) are nonzero. In the regular case \(m(v)\ne0,\ a=g_5\ne0\), the actual \(F_4=GE_2\) and first-five rank-five evaluation of \(E_3\) follow exactly as in that proof. Let \(f=p(x)+g\ell(x)\) span the true first-five kernel. We use \(N=L-I,\ \mu=J-I,\ P_2=\mu^2p,\ V_s(t)=\mu((X-s)p)(t)\).

### The first paid cut fixes the kernel line without the fifth clock

A necessary first scalar probe is \(\Phi p=0\), with \(\Phi=\mu\) or \(\mu^2\) evaluated at a Gaussian label, as chosen below. Put \(R_0=\Phi U,\ R_1=\Phi(XU),\ H=\Phi T,\ r=R_1-vR_0,\ \alpha=B(v)/\eta\), and \(C_*=\eta H+B_0R_0+B_1R_1\). The mixed paid formula has \(D=(w-v)H+\alpha(wR_0-R_1)\), \(D(a-U(w))=-T(w)r\), and \(D\ne0\) on the actual chart by \(C_*\ne0\). Its two exact degree-four equations, after canceling \(T(w)\) and \(w-v\), are denoted \(Q_e(v,w)=Q_z(v,w)=0\), of bidegree at most \((5,2)\).

The first-four kernel construction of the mixed proof simplifies further. After rescaling its first-five vector by the nonzero \(D/(\Delta T(w)(w-v))\), its **entire** true column is
\[
 f=-r T(X)+\ell_v(X)(g-U(X)),\qquad
 \ell_v(X)=\alpha r-(H+\alpha R_0)(X-v),\qquad
 p=-rT-\ell_v U.
\]
In fact \(D+\alpha r=(w-v)(H+\alpha R_0)\), so both the pure and defect parts of that earlier kernel formula have the same exact factor. This pays a scalar model affine in \(v\), independent of \(w\). Note \(D=-\ell_v(w)\) as a polynomial after this normalization.

### The two labels of the second paid read

Set \(\rho=\dim GE_3\in\{5,6\}\). The clean restriction of \(F_5\) has rank at most \(6-\rho\), since \(GE_3\) is supported on dirty sites and \(\dim F_5=6\). Every actual clean grade-four read equals its scalar model because \(F_4=GE_2\). All five Gaussian pools have a clean occurrence, and no first-five row is clean. In each case with two chosen clean labels below, the second is the first subsequent clean stage at a different numerical label. Consequently every intervening clean read has the first chosen label, even if there are many physical repeats.

* If \(\rho=6\) and row six is clean at \(s\), take \(\Phi(p)=(\mu p)(s)\). Both strict \(Nf,N^2f\) vanish there, and \(F_5=GE_3\) pays \(P_2(s)=0\) as the second probe.
* If \(\rho=6\) and row six is dirty at \(a\), all later sites are clean. With \(s=x_7\), take \(\Phi(p)=P_2(s)\) by the zero strict read of \(N^2f\). At the first distinct clean \(t\), the actual grade-four input columns \((X-a)f,Nf\) are zero through row six and read the two constants \((s-a)p(s),\mu p(s)\) at each intermediate \(s\)-stage. Their strict two-read determinant at \(t\), paid by \(F_5=GE_3\), gives
\[
             (s-a)p(s)P_2(t)-(\mu p)(s)V_a(t)=0 .
\]
* If \(\rho=5\), \(f\) is identically zero on dirty sites by the first-five rank. Take the first clean \(s\) after the first five. Then \(Nf=0\) at \(s\), giving \(\Phi(p)=(\mu p)(s)\). Let \(t\) be the first distinct later clean label. At both selected clean sites the strict actual \(N((X-s)f)\) is zero, because every earlier nonzero \(f\) has clock \(s\). There is at most one intervening dirty site. If no intervening dirty site has nonzero \(Nf\), then the true \(N^2f\) is also zero at both selected sites: earlier \(Nf\) is zero before the first clean stage and equals \((\mu p)(s)=0\) on all intervening clean sites. The clean restriction of \(F_5\) has rank at most one, so the two true fifth errors yield
\[
                   P_2(s)V_s(t)-V_s(s)P_2(t)=0.
\]
This last assertion intentionally uses \(N^2f-P_2(X)\mathbf1\), not the expression with \(Mf\) added: that alternative two-column determinant simplifies to an identity and supplies no cut.

Here the second polynomial is linear in \(v\) in the first case and at most quadratic in the next two. The exact resultant in \(w\) of \(Q_e,Q_z\) is incompatible with each of them by the respective 20, 400, and 80 norms below. These are paid cases, not tests of hypothetical sixth tap values.

### Rank five with a live intervening dirty row

This is the only other case: a later dirty row of Gaussian clock \(a\) intervenes before \(t\) and has \(Nf\ne0\). The first clean \(s\) is now physical row six, for otherwise the sixth dirty row already used the entire extra dirty budget. At a Gaussian clock \(a=x_i\) of the first three, \(T(a)=0\). If \(\ell_v(a)\ne0\) then \(f=0\) on that dirty site forces \(g_a=U(a)\). The actual \(Nf-\mu p\) is in \(GE_2\); its value depends only on the pair \((x,g)\). It is therefore the same at that dirty site as at the old stage \(i\), where \(Nf=0\). This contradicts the live choice. If \(\ell_v(a)=0\) the exact old-root tests below exclude the whole fourth-clock fibre, independently of the actual dirty read. Thus \(a\) is one of the two remaining Gaussian clocks. For this \(a\), \(\ell_v(a)=0\) would give \(p(a)=0\) and hence \(r=0\) since \(T(a)\ne0\). Then \(a\ne v\) forces \(H+\alpha R_0=0\), contradictory to \(C_*\ne0\). Consequently the actual dirty defect is \(g_a=n/d\), \(d=\ell_v(a)\ne0,\ n=-p(a)\). If \(p(s)=0\), every earlier \(f\) through that dirty row is zero and \(Nf\) there would be zero, already covered.

Let \(r_f=T(X)-\alpha(g-U(X))\), the true grade-three column vanishing on the first four, and use the four genuine \(E_4\) columns
\[
             f,\quad (X-s)f,\quad Nf,\quad u=(X-w)r_f.
\]
Each vanishes through row five, including the last by its actual fifth clock. At the clean \(s\) their read row is exactly the model evaluation row, and their strict read row is zero; their grade-five error row is minus the first primitive model row. All intermediate clean reads at the same \(s\) are identical. At clean \(t\), the strict read row is therefore a combination of the \(s\) model read row and the sole intervening dirty read row. Since the two grade-five error rows on these columns are dependent by clean \(F_5\) rank at most one, the four rows below have zero determinant (also if the first error read is zero):
\[
 \begin{pmatrix}
 p(s)&0&0&\bar u(s)\\
 0&V_s(s)&P_2(s)&\mu\bar u(s)\\
 0&0&J_a&U_a\\
 \mu p(t)&V_s(t)&P_2(t)&\mu\bar u(t)
 \end{pmatrix}.
\]
Here \(\bar u(X)=(X-w)(T(X)+\alpha U(X))\) and \((J_a,U_a)\) are the actual \(Nf,u\) reads at the dirty stage, scaled by the **same** nonzero \(d^2m(v)\eta T(v)\).

These two scaled actual reads are determined without the dirty tap row. If \(q_2(X)\) interpolates \(-(\mu p)(x_i)/g_i\) on the first three, then the true fit for \((Nf-\mu p)/g\) on dirty coordinates is
\[
 q_2(X)+\frac{-\mu p(v)/g_4-q_2(v)}{\Delta}(g-U(X)).
\]
This is the unique \(GE_2\) fit from the invertible first-four evaluation. At \(a\) substitute \(g_a=n/d\) and take the stated scale. It gives \(J_a\) depending only on \(v\) and \(U_a\) proportional to \(a-w\). Thus the displayed determinant is \(L_0(v)+L_1(v)w=0\), **affine in the still free fifth clock**. No assumption that either coefficient is a unit is needed. If \(P(w)=P_0+P_1w+P_2w^2\) is either \(Q_e\) or \(Q_z\), an actual common root also forces
\[
                         P_0L_1^2-P_1L_0L_1+P_2L_0^2=0 .
\]
Here the \(P_2\) in this last formula is just the quadratic coefficient. These two necessary polynomials in \(v\) close the 160 live dirty choices after the exact resultant deflations next.

### Exact degree and deflation at the retained fourth clock

Write \(\mathcal R(v)=\operatorname{Res}_{w;(2,2)}(Q_e,Q_z)\). Its characteristic-zero degree is at most eighteen. Indeed, from the exact quotient formula in the mixed AP proof, the only possible \(v\)-degree-five terms in \(Q_e,Q_z\) come respectively from \(-m(v)\alpha C_*D\) and \(-m(v)\beta C_*D\) with \(\beta=v+U_2\alpha\). The remaining numerators had \(v\)-degree at most five before division by \(w-v\), so their quotients have degree at most four. If \(\alpha_1,\beta_1\) denote the affine slopes, \(\alpha_1\ne0\) at these fixed frames and the combination \(\alpha_1Q_z-\beta_1Q_e\) has \(v\)-degree at most four. This scales the padded resultant by \(\alpha_1^2\) and bounds its degree by \(2\cdot5+2\cdot4=18\). Thus three formal evaluations at \(w=0,1,2\) may be used solely to recover the three polynomial coefficients in \(w\), not to infer any characteristic-zero degree.

The \(m(v)^2\) factor is exact. In the two mixed-AP numerators the terms not already proportional to \(m\) are proportional to \(e_2(v)\) and \(z_2(v)\) with the same factor, so \(z_2 Q_e-e_2 Q_z\) is a multiple of \(m\), even after the exact division by \(w-v\). The square \((2,2)\) row combination gives \(e_2(v)^2\mathcal R(v)\) a factor \(m(v)^2\) by homogeneity. The finite-place norm of \(e_2\) against the full cubic \(m\) is nonzero; hence exact coprimeness permits the asserted \(m^2\) division. Actual regular fourth reads have \(m(v)\ne0\).

For every old \(a=x_i\) in the \(\Phi=\mu_s\) chart, the affine equation \(\ell_v(a)=0\) has a unique fourth value \(v_*\ne a\), distinct from the two other old-label forced values. At \(w=a\) one has \(D=-\ell_v(a)=0,\ T(a)=0\), so both exact numerator polynomials vanish there. As \(w-v_*\ne0\) there, both \(Q_e,Q_z\) have the exact factor \(w-a\) after specialization at \(v_*\). Their remaining linear padded determinant is nonzero in every one of sixty choices. This proves no physical fibre \(\ell_v(a)=0\), with no reliance on residue-only factors. It also proves that each \(\ell_v(x_i)\) divides \(\mathcal R(v)\), and the exact coprimeness checks between these linear factors and \(m\) justify the combined division. For the live case the remaining polynomial \(\mathcal R/(m^2\prod_i\ell_v(x_i))\) has degree nine with unit leading coefficient at the integral place. The two necessary elimination polynomials above generate the unit ideal of its reduction algebra in all 160 choices. Equivalently, the multiplication columns of those two polynomials span that nine-dimensional residue algebra, so a nonzero maximal minor gives the same unit ideal over the Gaussian coefficient field. This excludes any actual common real root; no claim of actual stage-value reduction or of a fixed unit minor in another ring is needed.

### Exact replay and limit

The [shared replay](sdirk10-five-gauss-width15.py) preserves earlier modes. Run --ap-both-late-regular stdout SHA 2ad4b4511223a8bbc4a188f1a5244dd91a739ded397a350ff4d8472e5c777dc9, exit zero with assertions, no stderr. Single split/simple place \(10079\) with the same five Gaussian roots. The exact per-diagonal products (20/400/80 causal norms overall and 60 old-root retentions) are (4724,2114,6896,4777), (2290,1192,6498,5836), (5232,10057,8729,8236), (6821,7601,2434,1235); all 160 live dirty ideal checks pass. No outside roots are enumerated. The first-zero-defect \(g_4=0\) and \(g_5=0\) are outside this section; the clean fifth is treated below.

## Both late AP outsiders, dirty fourth and clean fifth: a paid quartic

**Result.** In the same real strict width-fifteen order-ten chart with exactly five nonzero pooled Gaussian clocks and exactly two distinct outside singleton stages in physical rows 4 and 5, the nonzero-\(\kappa\) progression case \(g_4\ne0,\ g_5=0\) is impossible. Together with the regular all-dirty result this excludes every such both-late progression with \(g_4\ne0\). The \(g_4=0\) cases remain separate. No unrestricted bound or both-early progression conclusion.

### The literal clean fifth earns a quartic and a clock graph

Use the actual normalized first-three Gaussian progression, and the fixed \(U,T,m=\mu U,B,\eta\) of the mixed AP proof. Let \(v=x_4,\ w=x_5,\ \Delta=g_4-U(v)=\eta T(v)/B(v)\ne0\). Their both-outside distinctness earns \(T(v),T(w),w-v\ne0\). The first four are dirty with invertible \(V=(1,x,x^2,g)\), hence the actual \(F_4=GE_2\) is zero at the clean fifth.

The genuine grade-two column \(u=g-U(X)\mathbf1\) has model \(-U\) and three null reads. Since \(F_4\) is zero at the fifth, the [paid strict-prefix probe](SDIRK10-FIVE-GAUSS-TWICE-STRICT.md#paid-probes-after-the-first-five) with \(k=2\) gives \(\mu^2 U(w)=0\). At the same literal fifth, \(N(Xu)=v\,Nu\) because only predecessor four can have nonzero \(u\). Both true primitive discrepancies are zero there, giving
\[
              Q(w)=\mu m(w)=0,\qquad
              v\,m(w)=\mu(XU)(w).
\]
The quartic \(Q\) is full degree at the exact place, and its norm against \(m\) is nonzero. This earns the clock graph \(v=\mu(XU)(w)/m(w)\); neither statement assumes integrality of an actual outside clock.

For the literal grade-three kernel on the first five, take the same first-four basis \(R_f=\Delta T(X)-T(v)(g-U(X)),\ S_f=(X-v)(g-U(X))\), and \(f=(S_f)_5R_f-(R_f)_5S_f\). It is nonzero: the two fifth reads cannot both vanish since \(w\ne v,\ T(w)\ne0,\ \Delta\ne0\). Its true scalar model \(p\) divided by \(\Delta\) is
\[
 T(w)(X-v)U+\delta[(w-v)T+(B(v)/\eta)(w-X)U],\qquad \delta=-U(w).
\]
Multiply by \(m(w)\) and substitute the graph for \(v\). With \(b=(B_0m+B_1\mu(XU))/\eta\) evaluated at \(w\), the coefficient of \(XU(X)\) is \(T(w)m(w)-\delta b\), that of \(U(X)\) is \(\delta b w-T(w)\mu(XU)(w)\), and that of \(T(X)\) is \(\delta(wm(w)-\mu(XU)(w))\). This is the exact unit-scaled model tested in the four quartic algebras. The two denominator factors \(\Delta,m(w)\) are nonzero on the actual frame.

### The clean hull pulse pays grade five at the next Gaussian

The two outside singleton weights are zero, so the five-active-label exclusion forces \(qG=0\). The actual Gaussian last four give at least nine clean Gaussian sites by the audited terminal count. Since the first three are dirty Gaussian, at most one further Gaussian stage is dirty. All rows after five have Gaussian clocks.

The [paid strict-prefix probe](SDIRK10-FIVE-GAUSS-TWICE-STRICT.md#paid-probes-after-the-first-five) gives \(\mu p(x_6)=0\) if six is clean, or \(\mu p(x_7)=0\) if six is dirty and \(f_6=0\); seven must be clean in the latter case by the Gaussian count. If six is dirty and \(f_6\ne0\), the first four rank-four reads and the detecting sixth give five independent dirty reads of \(E_3\). Thus the restriction of \(F_5\) to clean sites has rank at most one. The true \(P_{\rm G}(x)\in F_5\) (by the paid zero pooled moments) spans it, since its only nonzero clean read is the outside fifth. This earns zero \(F_5\) read at the clean seventh, not global \(F_5=GE_3\). The same paid probe gives \(\mu^2p(x_7)=0\). The exact norms exclude both polynomials on the five Gaussian clocks.

### Exact shared receipt

Run --ap-both-late-clean-fifth stdout 9f8994cd64995cfe5b56bcaaf584ae8c439a68022fda28ea8080479315d5488f, exit zero with assertions and no stderr. At the same split simple \(10079\) place, the four quartics have four graph-denominator norms and five one-strict and five twice-strict norms each. The denominator/one-strict/twice-strict products by Gaussian diagonal are (6289,9286,3041), (1512,6759,807), (315,9329,5930), (3541,5701,2862). No clock roots were enumerated.

## Both late AP outsiders, clean fourth and dirty fifth: a single clean visible label

**Result.** In real strict width-fifteen ordinary order-ten SDIRK with exactly five nonzero pooled Gaussian clocks and exactly two distinct outside singleton sites, both in physical rows 4 and 5, the nonzero-\(\kappa\) progression case \(g_4=0,\ g_5\ne0\) is excluded. Together with the existing dirty-fourth results, the only remaining quadratic-defect pattern of this both-late progression chart is \(g_4=g_5=0\). The two-outsiders-in-rows-2/3 progression and unrestricted width are not covered.

Use \(N=L-I\), \(M=XL-LX-L^2\), \(\mu=J-I\), and the actual first-three Gaussian progression data \(U,T,m=\mu U,B,\eta\) already checked on the four fixed Gaussian diagonals. Put \(v=x_4,\ w=x_5,\ u=g-U(X)\mathbf1\). The actual \(u\) is zero on the first three, and \(Nu=B(X)g-m(X)\mathbf1\) by the true \(Lg\) and \(Lx^2\) reads. Its fourth strict read is zero, so clean \(g_4=0\) implies \(m(v)=0\). Since \(v\) is outside and \(m-BU=\eta T\), both \(B(v)\) and \(U(v)\) are nonzero. Thus \(V=(1,x,x^2,g)\) has full first-four restriction. The actual \(F_4=ME_2\) restricts isomorphically there by the lower-triangular block with diagonal \(-1\).

Because the fourth site is clean, \(GE_2\subset F_4\) has zero fourth read, so its rank is at most three. The first three dirty reads are distinct and detect \(g,Xg,X^2g\); therefore \(g^2=gU(X)\mathbf1\) globally, by interpolating \(g_i\) at those three reads. In particular \(u\) vanishes at every dirty site, not just at the first three. Let \(j=Mu\in F_4\); the actual fourth read is \(j_4=-u_4=U(v)\ne0\). As \(GE_2\) has rank three and is supported on dirty sites, the clean restriction of \(F_4\) is exactly the line generated by \(j\).

Now let \(f=(X-v)u\in E_3\), a true column with scalar model \(p(X)=-(X-v)U(X)\). It vanishes on all dirty sites, including the outside fifth, and on the single clean outsider \(v\). By the previously paid five-active-label exclusion, \(qG=0\): the two outside singleton weights are zero, and each of the five Gaussian pools is positive. In particular there is a clean physical stage at every Gaussian label. Let \(s\) be the first clean Gaussian clock in chronological order. All earlier actual \(f\)-reads vanish, so the literal \(Nf\)-read there is zero. Its grade-four difference from \(\mu p(X)\mathbf1\) is in \(F_4\). The five cubic norms of \((\mu p)(s)\) against \(m(v)\) ensure nonvanishing for every choice of \(s\). Hence \(j\) has a nonzero clean read at \(s\).

The actual \(GE_3\) has rank at least four by the four distinct dirty reads at the first three and at the outside fifth: their pure cubics already separate these four clocks. Thus the clean restriction of \(F_5\) has dimension at most two. The pure Gaussian hull \(P_{\rm G}(X)\mathbf1\in F_5\) by the paid zero pooled marks has clean support **exactly** the nonzero fourth coordinate. Consequently \(P_{\rm G},j\) are independent on clean sites (use the read at \(s\)) and fill that clean restriction. The true \(Xj\) is also in \(F_5\). On every clean Gaussian site it follows that \(Xj=\lambda j\) for the same scalar \(\lambda\), since \(P_{\rm G}\) is zero there; its read at \(s\) sets \(\lambda=s\). Hence \(j\), and in fact all of \(F_5\), vanish on clean Gaussian clocks different from \(s\).

Take the first later clean stage at a different Gaussian label \(t\ne s\). Every earlier read of the actual grade-four \((X-s)f\) is zero: dirty and outside clean reads are zero by construction, and all earlier clean Gaussian reads have clock \(s\). Its strict primitive is exactly its model at \(t\) since \(F_5\) vanishes there. This yields \(\mu((X-s)p)(t)=0\), ruled out by the twenty remaining cubic norms per fixed diagonal. This is a different use of the clean hull pulse and does not require paying exact \(F_4\) on all clean sites, knowing the fifth clock, or selecting a root of \(m\).

### Exact shared receipt

The shared runner preserves all previous receipts. Run --ap-both-late-clean-fourth-dirty-fifth stdout SHA b3b2a0fc67cfb08f8d545b2ca15f46d33bafda8c275b09b0198a0a3fc4259014, assertion-enabled exit zero, empty stderr. At the same split/simple \(10079\) place, \(m\) is a full cubic with nonzero leading coefficient for each fixed diagonal. The 20 first / 80 shifted norm products by diagonal are (9175,6318), (5699,6690), (4310,393), (7152,9421). The unknown outside \(v\) is never enumerated or reduced; only coefficient norms in the cubic algebra are tested. No tracked edits.

## Both late AP outsiders, both clean: complete width-fifteen exclusion

**Result.** In real strict width-fifteen SDIRK of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian clocks, suppose exactly two physical stages are outside those clocks, on distinct labels, and both are in rows 4 and 5. The nonzero-\(\kappa\) progression case with \(g_4=g_5=0\) is impossible. This completes all defect patterns for the two-outside placement \(\{4,5\}\) in the progressing chart. It does not cover the placement \(\{2,3\}\), any \(\kappa=0\) progression, or unrestricted width.

### A retained cubic over a cubic, with an actual clean grade-four line

Continue the actual first-three Gaussian progression notation of the mixed AP proof. Use \(v=x_4,\ w=x_5,\ N=L-I,\ \mu=J-I,\ u=g-U(X)\mathbf1,\ m=\mu U,\ B\) affine, and \(m-BU=\eta T\), where \(T\) is the first-three monic clock polynomial. The first three sites are dirty. Both \(v,w\) are distinct from these three and from one another. The true relation \(Nu=B(X)g-m(X)\mathbf1\) gives \(m(v)=0\). Hence \(B(v)U(v)=-\eta T(v)\ne0\), so the first-four physical \(V=(1,x,x^2,g)\) is invertible. Consequently \(F_4=ME_2\) restricts invertibly to those four coordinates. The subspace \(GE_2\) has zero fourth read and has rank exactly three from the three distinct dirty sites; this gives \(g^2=gU(X)\mathbf1\) globally by the three-read interpolation. In particular \(u=0\) at all dirty sites.

The actual \(j=Mu\in F_4\) vanishes on the first three, and its two literal clean outside reads are
\[
 J_v=U(v),\qquad J_w=U(w)-(w-v-2)m(w).
\]
Indeed \(Nu_5=-m(w)\), \([X,N]u_5=(w-v)(Nu)_5\) because only predecessor four has nonzero \(u\), and \(N^2u=0\) through row five; insert these in \(M=-I+[X,N]-2N-N^2\). Since \(J_v\ne0\), the clean restriction of \(F_4\) is precisely the line through \(j\). Also \(j\) generates the one-dimensional kernel of the first-three \(F_4\) evaluation.

For the true fourth-grade \(e=Lx^3-x^4/4\), subtract \(gP_e(X)\) fitted on the first three as in the mixed proof. The resulting fourth read is \(e_0(v)\) and the true fifth read is \(A=e_0(w)-(B(v)/\eta)m(w)\), with \(e_0=-\mu T\). This is the same actual four-tap formula at \(a=g_5=0\); it uses the invertible \(V\), not \(F_4=GE_2\). The actual \(e-gP_e\) is in the first-three kernel line through \(j\), so
\[
 E(v,w)=U(v)\big[e_0(w)-(B(v)/\eta)m(w)\big]-e_0(v)J_w=0 .
\]
This polynomial has degree at most four in \(w\); modulo \(m(v)\) it vanishes identically at \(w=v\), since there \(J_w=U(v)\) and \(m(v)=0\). Divide by the exact monic \(w-v\) in the coefficient algebra modulo \(m(v)\). Its retained cubic \(Q_v(w)\) is necessary for every actual distinct pair. The leading coefficient has nonzero norm at the same split place in all four Gaussian frames, and \(m\) is a full cubic, so the finite coefficient algebra obtained by monic normalization has dimension nine. No factorization or enumeration of a hypothetical outside root is used.

For the first-five kernel, take the same two genuine grade-three first-four null columns as in the mixed proof:
\[
 R_f=\Delta T(X)-T(v)u,\quad S_f=(X-v)u,\quad
 \Delta=g_4-U(v)=-U(v).
\]
The column \(f=(S_f)_5R_f-(R_f)_5S_f\) is nonzero: simultaneous zero fifth reads would imply \(u_5=0\) since \(w\ne v\), then \(\Delta T(w)=0\), impossible. Its scalar model divided by \(\Delta\), denoted \(p\), is
\[
 p(X)=T(w)(X-v)U(X)-U(w)\big[(w-v)T(X)+(B(v)/\eta)(w-X)U(X)\big].
\]
Rescale the actual \(f\) by this same nonzero \(\Delta\) below, so its literal first-five reads are still zero and its model is exactly \(p\). The arithmetic first probes show \((\mu p)(s)\ne0\), and twice-strict probes show \((\mu^2 p)(s)\ne0\), for each Gaussian choice \(s\). Both norms are in the same nine-dimensional algebra.

### Signed terminal pooling and the two sparse cases

The two outside weights are zero, so by the five-actual-weighted-label exclusion \(qG=0\). All five Gaussian pools are positive and contain a clean row. Since the last four physical clocks are Gaussian, the true terminal argument gives \(K=qM\) supported on clean Gaussian sites, nonzero at its four distinct terminal labels, with zero \(K\)-pool at every label. Thus at least nine of the thirteen Gaussian physical stages are clean: four terminal pairs plus one at the fifth label. There are only \(d=3\) or \(d=4\) dirty stages, since the first three are dirty and both outsiders clean.

Here \(qj\) has zero pool at every Gaussian label by the genuine grade-four zero-model column and paid degree-four cardinals. Also the row \(K\operatorname{diag}j\) annihilates \(E_3\) because \(jE_3\subset E_7\). It has Gaussian support. Consequently if any of its five pools is zero, all are zero by the four pure marks. With zero pools, a terminal pair's opposite nonzero \(K\)'s force equal clean \(j\); positive pooled \(q\) and zero pooled \(qj\) make both reads zero. For a single clean read at the fifth label, the positive pool makes its \(j\) zero.

If \(d=4\), there are exactly nine clean Gaussian sites, hence the fifth group is a singleton with \(K=0\). All five \(Kj\)-pools vanish and every clean Gaussian \(j\)-read is zero. Thus \(F_4\) is exactly zero at all clean Gaussian sites. If row six is clean, or row six is dirty and \(f_6=0\), the strict first probe now gives a forbidden \(\mu p=0\) at clean Gaussian row six or seven respectively. In the other case row six is the only further dirty stage and \(f_6\ne0\). This earns \(\dim GE_3\ge4\): the first three dirty reads are independent, and \(f\) vanishes on them but is detected by the sixth dirty site. Therefore \(F_5\) has clean restriction of dimension at most two. The hull \(P_{\rm G}(X)\mathbf1\in F_5\) has clean support only at the two outsiders, by the actual pooled degree-four marks. So does the clean restriction of \(j\) in this branch. They are independent on the two clean outsiders since
\[
 C_0=P_{\rm G}(v)J_w-P_{\rm G}(w)J_v\ne0
\]
by its exact module norm. They fill the clean \(F_5\) restriction, so \(F_5\) is zero at clean Gaussian row seven. The strict \(N^2 f\) has zero seventh read, paying the forbidden \(\mu^2p(x_7)=0\).

If \(d=3\), all dirty stages are exactly the first three. In particular the first clean Gaussian label \(s\) occurs at physical row six. There are ten clean Gaussian sites. If all \(Kj\)-pools vanish, only the one extra clean site beyond the nine baseline can make any Gaussian label \(j\)-visible. The following argument works whenever there is at most one such label. The strict \(Nf\) read is zero at \(s\), and the nonzero \(\mu p(s)\) together with the actual \(F_4\) clean line forces \(j_s\ne0\). Thus \(s\) is the unique visible Gaussian label. Define
\[
 C_a=P_{\rm G}(v)(w-a)J_w-P_{\rm G}(w)(v-a)J_v .
\]
The two actual clean \(F_5\) restrictions \(P_{\rm G},(X-s)j\) are independent on the outsiders by the nonzero \(C_s\) norm, and both vanish on all Gaussian clean sites. Add \(j\) detected at \(s\); these three fill the clean \(F_5\) restriction, of dimension at most three because \(GE_3\) detects the first three dirty stages. Thus \(F_5\) vanishes at clean Gaussian labels other than \(s\). At the first physically later clean stage at a different Gaussian label \(t\), the true \((X-s)f\) has all earlier reads zero (the first five are null, and earlier clean Gaussian reads have label \(s\)). Its strict read yields the paid \(\mu((X-s)p)(t)=0\), contradicted by the eighty shifted norms.

### All five nonzero pools: genuine grade-four lifts and the last affine gate

The remaining \(d=3\) case has every pooled \(Kj\) nonzero. In particular each of the five Gaussian labels has a nonzero clean \(j\)-read. Thus \(j\) and \(Xj\) are independent on clean Gaussian sites, and \(P_{\rm G}\) is independent of them by its nonzero outsider reads. They fill the actual clean \(F_5\) restriction. Each clean grade-five zero-model read therefore has the form \(cP_{\rm G}+\mathcal L(X)j\) there, for a scalar \(c\) and an affine polynomial \(\mathcal L\).

In this branch **every** scalar polynomial \(p_*(X)\) of degree at most four is the model of a genuine \(E_4\) column which reads \(p_*(x)\) at all clean sites and is zero at all dirty sites. To see it, interpolate \(p_*(x_i)/U(x_i)\) at the first three to obtain \(r_*(X)\) of degree at most two, using their nonzero dirty defects. Then \(p_*=T\ell_*+Ur_*\) with \(\deg\ell_*\le1\) by exact division by \(T\). The actual column \(T(X)\ell_*(X)\mathbf1-u\,r_*(X)\) lies in \(E_4\) and has the two stated read properties since all dirty sites are the first three, and \(u=-U(X)\mathbf1\) on clean sites. Its pure model is exactly \(p_*\).

Let \(s,t\) be the first physical clean Gaussian label and the first subsequent distinct one. Use the two genuine lifts with
\[
 p_1=(X-v)(X-w)(X-s),\qquad p_2=Xp_1,\qquad g_i^*=\mu p_i.
\]
These inputs vanish on every earlier physical stage at each of the four cuts \(v,w,s,t\): all first-three dirty sites are zero by construction, the clean outsiders and the repeated \(s\)-label are zero by the literal polynomial. Thus their \(N\)-reads at those four actual stages are zero. Let \(\mathcal L_i\) be the affine coefficient in their actual grade-five errors described above.

The earlier first-five \(f\) gives \(j_s=J_v \mu p(s)/\mu p(v)\): its strict \(Nf\) is zero at both \(v\) and \(s\), and its grade-four clean error is proportional to \(j\). The denominator and numerator are nonzero by the paid first norms (the denominator also has a separate norm). Put
\[
 E_i^* = P_{\rm G}(w)g_i^*(v)-P_{\rm G}(v)g_i^*(w).
\]
The two clean outsider error reads eliminate \(c_i\) and give
\[
 P_{\rm G}(v)J_w\mathcal L_i(w)-P_{\rm G}(w)J_v\mathcal L_i(v)=E_i^*.
\]
At \(s\), \(\mathcal L_i(s)=-g_i^*(s)/j_s\). Affine interpolation therefore gives
\[
 C_s\mathcal L_i(t)=C_t\mathcal L_i(s)+(t-s)E_i^*.
\]
Here \(C_s\ne0\) by the same exterior norm as in the sparse case. At \(t\) the two true errors give \(g_i^*(t)+\mathcal L_i(t)j_t=0\). After clearing the common nonzero scalar \(C_s j_s\mu p(v)\), the two rows
\[
 \left(g_i^*(t),\ -C_t\mu p(v)g_i^*(s)
       +(t-s)J_v\mu p(s)E_i^*\right),\qquad i=1,2,
\]
are dependent. These are the last eighty exact determinant norms over the retained nine-dimensional algebra, all nonzero. This excludes the remaining dense signed branch without assuming nonnegative individual weights, a pure profile for a fitted decoder, or any unearned order at the outsiders.

### Exact shared receipt

The [shared replay](sdirk10-five-gauss-width15.py) preserves all 16 earlier CLI outputs. Run --ap-both-late-clean-clean gives assertion-enabled exit zero, no stderr, stdout 334ff6974a2ed864cafd529aac7231a51dc78af2c2c58c604d84f13d626463c0. At the split simple place \(10079\), nonzero norms certify both monic retentions and test only coefficient polynomials, not unknown stage values. By four Gaussian diagonals, the graph-lead / \(C_0\) / \(\mu p(v)\) / first / twice / exterior / shifted / affine products are
\[
(3205,2974,5258,5415,9488,4298,4031,8558),\
(6303,7083,8317,1979,2655,7054,7627,2525),\
(4738,3941,4053,3559,4156,8155,9458,4828),\
(7775,1740,7722,1365,620,3433,8238,1162).
\]
The separate both-outsiders-in-2/3 progression remains open.
