# M6-double corefree live rank three, C(2): complete exclusion by same-clock pair reweighting and the actual two-residual census

**Theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with original rank sequence
\[
                     (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
\]
zero reverse invariant core, live numerical \(q\)-pools, \(C(2)\), and maximal forward clock-invariant rank three.

The earlier two-clean rank-three dispatch left the own-fifth pair in the low-clean-count M6 double because the previous M4 proof used a smaller grade-eight strip than is available here. We replace that pair calculation by a genuine scalar/marked moment reweighting using only the degree-six bank. The previous M5 two-residual closure then transfers after an independent physical support argument earns its exact local census without a grade-eight \(q\)-annihilation. The theorem does not exclude the surviving unanchored non-\(C(2)\) rank-three case or nonzero reverse cores.

## 1. Actual ranks and the numerical interface

Use the [two-clean rank-three dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-three-two-clean-dispatch/README.md) §§1–4. All double-gain tuples there have, before spending any grade-eight containment, the genuine grade notation (rooted order minus one)
\[
        F_6=U+h\mathcal P_2(C),\qquad
        F_7=U+h\mathcal P_3(C),\qquad
        E_7=\mathcal P_7(\mathbf c)+F_7,\qquad
        M_6=q\mathcal P_4 .
\]
Here \(U\) is the maximal forward invariant pure subspace, \(\dim U=3\), \(\mathcal P_j\) denotes polynomials of degree at most \(j\), \(C\) is the clock diagonal, and \(q\) the escaping reverse row. The actual local invariant vectors are precisely those with pointwise ordinary product zero and signed local sum zero. Its literal part \(K\) is the span of the actual joint-zero axes. The two-clean case, including every visible fourth, is already excluded in that proof for the M6 tuple with its extra grade-eight direction. Thus there is at most one nonterminal weighted clean, \(F_4\subset U\), \(f_4=2,\ f_5=4\). These ranks were earned by the lower hiding and two-detector arguments, not by equality in a larger grade-eight rank cap.

Causally project along the first independent clock-local pivots of \(U\) as in that proof. In quotient notation \(T=\pi AE,\ \beta=\pi\mathbf1,\ g=\pi h\), nonzero bases normalized to one; the actual numerical operator is lower triangular and commutes with clock-local projection. The literal first origin and actual terminal survive (head zero, bases one, clocks zero and one). The original terminal column is zero. The actual local trace is spanned by \(\beta,g\), at most two independent peers per clock. A head-only residual has nonzero head; any base-live peer at its clock has head zero by the actual raw ordinary-zero-block property and \(bh\in q\mathcal P_4\). There are at least thirteen nonzero signed numerical pools supported by base-live labels, and sixteen retained nonterminal slots.

The actual full degree-six laws and terminal card are
\[
\begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_3&&(\deg p\le6),\\
 T(g\mathcal P_2)&\subset g\mathcal P_3,\qquad Jp(x)=\int_0^xp(t)\,dt,\\
 gR_3&=\beta xD &&\text{on all nonterminal retained rows},\\
 &\deg R_3\le3,\qquad
 D=L_7'/56=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1 .
\end{aligned}
\tag{1}
\]
The terminal card also holds at every actual weighted clean by its zero head and fixed card root. There are two possible genuine lower banks. Full refund \(U\subset F_5\) gives a true nonzero mark \(w=gR,\ \deg R\le1\) with
\[
 T(\beta p)-\beta Jp\in g\mathcal P_2\ (\deg p\le5),\qquad
                                 Tw\in g\mathcal P_2 .
\tag{2}
\]
Missing refund \(F_5\cap U=F_4\) gives a genuine combined linear cut \(\ell(p,R)=0\) on \(p\in x\mathcal P_4,\ R\in\mathcal P_1\), whose coefficient is the cubic numerical primitive error of \(Y=\beta p-gR\). On that cut its actual primitive discrepancy is quadratic and its true commutator \(CT-TC-T^2\) is cubic in the head. In both banks these conditions use only the actual sixth/seventh-grade advances and the precise omitted-\(U\) correction.

We first prove the remaining pair endpoint with a more economical numerical argument than the former grade-eight remainder calculation.

## 2. A general own-fifth pair obstruction with four or five earlier live-head labels

Assume that after the literal origin there are \(r=4\) or \(5\) earlier distinct live-head selected rows, comprising four distinct nonzero proper base-live debuts and, if \(r=5\), one extra with zero scalar base or zero clock. Their labels are all distinct. Immediately next are two retained rows at the same *new* nonzero clock \(d_*\), different from all those selected labels, with independent local \((\beta,g)\) values and at least one base-live row. Both diagonals are zero. There is no assumption on the direct tap between them or on any later row. These are precisely the remaining own-fifth chronologies after the preceding rank tests, including the silent-gap one.

Normalize the clock \(d_*\ne0\) to one, scaling \(T\) accordingly and writing \(u\) for normalized clocks. The terminal card becomes \(gR_3(d_*u)=\beta d_*u D(d_*u)\) on these nonterminal rows. Comparing the two independent same-clock rows gives
\[
                              R_3(d_*)=D(d_*)=0 .
\tag{3}
\]
Thus write \(R_3(d_*x)=(x-1)S_2(x)\) with \(\deg S_2\le2\); \(D(d_*x)/(x-1)\) is an exact polynomial quotient of degree five.

### The first pair row has zero head

Its base is one by full trace and it is an actual explicit row. Its scalar row through degree six is exact by (1); its images on \(g,gC,gC^2\) vanish. Let \(U_r\) be the monic hull of the \(r\) earlier selected live-head labels, and \(a_i\) its actual taps from those rows. Barycentric annihilation on those distinct labels gives
\[
                       a_i g_i=\frac{P_{r-4}(u_i)}{U_r'(u_i)}
\]
for a polynomial of degree at most \(r-4\) (zero allowed). This is exactly the nullspace of three marked powers on \(r\) distinct live-head inputs. The literal origin contributes neither marked nor positive scalar inputs. The exact scalar test \(x D(d_*x)/(x-1)\) of degree six now gives
\[
 \int_0^1 x\frac{D(d_*x)}{x-1}\,dx
     =\sum_i a_i\beta_i u_i\frac{D(d_*u_i)}{u_i-1}
     =\frac1{d_*}\sum_i\frac{P_{r-4}(u_i)S_2(u_i)}{U_r'(u_i)}=0 .
\tag{4}
\]
The terminal card proves every summand identity, also at an earlier zero-base or zero-clock extra (its \(S_2\)-value is zero). There is no division by the dead first head. The last numerator has degree at most \(r-2\), so the exact last equality is barycentric interpolation. The [previous pair moment proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-first-five-complete/README.md) §2 calculated the left side at \(D(d_*)=0\) as \(d_*G(d_*)/140\), with
\[
                 G=95667x^5-261261x^4+266805x^3-125125x^2+26250x-1890 .
\]
Its exact two-mode check gives \(\gcd(D,G)=1\). This contradicts (3). In particular an implicit computation for a dead first peer is not needed.

### The first pair row has a live head

Now include the actual first explicit peer at normalized clock one among the selected rows, with \(N=r+1\in\{5,6\}\) distinct live-head labels. It may be head-only (zero base). Write \(H_N=(x-1)U_r\) and define the true unnormalized moments
\[
                          n_k=\sum_{i=1}^N
                                \frac{\beta_i u_i^{k+1}}{g_iH_N'(u_i)} .
\tag{5}
\]
There are four or five distinct nonzero scalar support labels with nonzero weights: four actual proper earlier donors and possibly the first peer. A zero-base or zero-clock extra contributes zero scalar weight but remains among the live-head nodes in every marked nullspace. The moment functional below is on its actual four/five support labels, not a fake quadrature on all selected rows.

For \(N=5\), the barycentric row \(\ell_5\) with coefficients \(1/(g_i H_5'(u_i))\) annihilates \(g\mathcal P_3\). Its image by \(T\) is supported on the four strict earlier selected inputs and literal origin (the fifth selected row is explicit), and annihilates \(g\mathcal P_2\). Thus its non-origin coefficients are a multiple of the four-node barycentric row. Testing the actual scalar powers \(x^k,\ 1\le k\le6\), gives
\[
             n_k/(k+1)=\theta(n_k-n_{k-1}),\qquad
                       1\le k\le6 .
\tag{6}
\]
The guard \(\theta\ne0\) follows from the actual four/five nonzero support weights at distinct nonzero labels: otherwise six consecutive moments would vanish, contradicting Vandermonde. Let \(s=1/\theta\ne0\).

For \(N=6\), both \(\ell_6,\ell_6 C\) annihilate \(g\mathcal P_3\). Their images are supported on five strict earlier selected nodes plus origin, and annihilate the three marked powers. Their non-origin rows are in the two-dimensional five-node marked nullspace, giving
\[
\begin{aligned}
 n_k/(k+1)&=a(n_k-n_{k-1})+b(n_{k+1}-n_k),\\
 n_{k+1}/(k+1)&=c(n_k-n_{k-1})+e(n_{k+1}-n_k)
                               &&(1\le k\le6).
\end{aligned}
\tag{7}
\]
These are exactly the two-row equations of the [old degree-six compatibility proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-complete/README.md) §2. Its determinant and initial-moment guards hold also on this smaller actual scalar support: if the coefficient matrix in (7) is singular, a nontrivial affine expression annihilates \(n_k,n_{k+1}\), \(k=1,\ldots,6\); Vandermonde on the four/five distinct nonzero scalar support labels would force that affine polynomial zero at all of them. This is impossible. Also \(n_0,\ldots,n_5\) cannot all vanish. The exact compatibility polynomial and adjacent-zero arguments in that proof require just these guards, not six scalar support nodes, so (7) gives
\[
                  (k+1-s)n_k=(k+1)n_{k-1},\qquad
                         1\le k\le7,\quad s\ne0,1 .
\tag{8}
\]
The last degree-seven moment follows from the two-row compatibility, not a scalar order condition of degree seven.

For both cases the recurrence \((k+1-s)n_k=(k+1)n_{k-1}\) is thus paid through degree six, also seven when \(N=6\). All integer resonances in the paid range are excluded by an actual support argument. If \(s\in\{2,\ldots,7\}\) (through 8 for \(N=6\)), the first \(s-1\) moments are zero by the recurrence at resonance and its backward equations. If that is at least the actual count \(l\in\{4,5\}\) of scalar support labels, this contradicts their initial Vandermonde. Otherwise \(2\le s\le l\). The surviving moments are proportional to \(p\mapsto(xp)^{(s)}(1)\) by the same recurrence, with nonzero proportionality because not all initial moments vanish. The monic hull \(V_l\) of the actual \(l\) scalar support labels and \(xV_l\) both have zero moment by their actual support; their degrees \(l,l+1\le6\) are paid. Thus adjacent derivatives \((xV_l)^{(s-1)}(1)=(xV_l)^{(s)}(1)=0\) by the product rule. But \(xV_l\) has \(l+1\) distinct real roots, since all scalar support labels are distinct and nonzero. Strict Rolle excludes a shared adjacent derivative root. This excludes all the resonances without allocating nonzero scalar weights to any extra. It follows \(n_0\ne0\) and
\[
                       m_k:=n_k/n_0=\frac{(2)_k}{(2-s)_k}
\tag{9}
\]
over the respective paid range. For \(N=5\), \(s=1\) is still allowed pending the reweight below; for \(N=6\) it was already excluded by compatibility.

### Actual exact scalar row from the two physical peers

Take the unique linear combination of their actual two rows of \(T\) with combined base one and head zero. The combination exists by their independent local trace, and (1) makes it exact for scalar primitives through degree six, annihilating \(g\mathcal P_2\). Its support ends at the first peer because both diagonals are zero and the pair is consecutive. It therefore gives exact \(x\,dx\) quadrature on the selected \(N\) inputs, with coefficients \(a_i\beta_i u_i\) where \(a_i\) are the actual combined taps. Its marked annihilation has nullspace
\[
                     a_i g_i=\frac{P_{N-4}(u_i)}{H_N'(u_i)}
\tag{10}
\]
for an affine polynomial if \(N=5\), quadratic if \(N=6\). This holds whether the peer combination is a difference of unequal heads at two unit bases, or the head-zero scalar row of a mixed pair. No mark is divided at the second peer. Thus the exact scalar tests \(x^{k+1}\) for \(0\le k\le5\) give the affine/quadratic reweight equations
\[
                  \sum_{j=0}^{N-4}\lambda_j m_{k+j}=\frac1{k+2}.
\tag{11}
\]
We have absorbed the nonzero initial mass \(n_0\) of (5) into the reweight coefficients.

For \(N=5\) the affine solve is the exact one checked in §3 of the previous pair moment proof: the first two rows have determinant \(2s/[(s-3)(s-2)^2]\ne0\), and the third row's residual after solving is \(-s(s+1)/[4(s-4)(s-3)]\). Since \(s\ne0\), it forces \(s=-1\) even when \(s=1\) had not yet been excluded.

For \(N=6\), the first three equations' coefficient determinant in (11) is exactly
\[
                \frac{24s^2(s-1)}
                    {(s-5)(s-4)^2(s-3)^3(s-2)^3}\ne0 .
\]
The solution's residual at the fourth equation (\(k=3\)) is
\[
                 -\frac{s(s-1)(s+1)}
                    {5(s-6)(s-5)(s-4)} .
\tag{12}
\]
All the displayed inversions are guarded by (8)–(9) and the nonresonance argument. Thus \(s=-1\) here too. The new replay verifies the determinant and residual by exact rational-function arithmetic, independently using a signed permutation/Schur determinant calculation in its second mode.

In either bank the true normalized moments through degree six are \(2/(k+2)\). Applying the exact terminal card (1) on all \(N\) selected live rows gives
\[
 \sum_{i=1}^N\frac{\beta_i u_i}{g_i H_N'(u_i)}D(d_*u_i)
                 =\frac1{d_*}\sum_i\frac{R_3(d_*u_i)}{H_N'(u_i)}
                 =0 .
\]
The last equality uses degree at most three at at least five distinct selected labels; it includes every head-only or zero-clock extra with actual card multiplier zero. By the exact normalized moments this says
\[
             \int_0^1 xD(d_*x)\,dx=0 .
\]
The already verified fixed terminal integral is \(F(d_*)/56\), where
\[
           F=3003x^6-10296x^5+13860x^4-9240x^3+3150x^2-504x+28
\]
is coprime to \(D\), as checked in §4 of the earlier pair moment proof. This contradicts (3), finishing every such same-clock pair. Neither the grade-eight space, the value of the mutual tap, nor any subsequent extras were needed.

## 3. Complete numerical chronology when there is at most one zero base

In the M6 tuple the result of §§3–4 of the two-clean rank-three dispatch, audited without the older grade-eight strip, leaves precisely:
* In the actual missing-refund cut bank, an uninterrupted literal origin and first four distinct nonzero proper live heads, then an own-fifth pair with both diagonals zero. The rank-two cut proof in §1 of the [old own-fifth pair proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-own-fifth-pair-complete/README.md) proves the actual diagonals and common new label without higher grade. The mixed pair was previously excluded by its exact cubic moments, but the argument in §2 above handles it as well.
* In the full-refund bank, either uninterrupted first five proper with an actual explicit copy at the fifth's own clock (both explicit and first four live), or first four uninterrupted live proper heads, a single distinct silent extra, then fifth and its own-clock explicit copy, both explicit. Their true same-clock and actual diagonal facts are the low-bank gate and subsequent zero-commutator argument of the preceding reduction. In the latter case local trace forces the silent extra's label different from that of the pair; otherwise three rows would share that label. It has nonzero head as a zero-base row or origin copy. The preceding [full-refund coupled proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-full-refund-complete/README.md) §1 also earns the live fifth if needed, but §2 above allows a dead first peer.

All these are exactly the \(r=4,5\) pair cases just excluded. Thus the complete numerical low-bank rank-three exclusion with at most one head-only residual is available here without a grade-eight premise. The proof is a statement about the actual causal array, with its earned interface; it does not rely on the omitted original tableau being a method of unchanged order after projection.

## 4. Two or more zero bases: the genuinely physical lower census

It remains to justify the exact multiple-residual census in the M6 tuple, where the old \(qF_4^2=0\) argument from the M5 double would be invalid.

Since \(F_4\subset U\) and at most one nonterminal weighted clean, the [common live rank dispatch](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-live-rank-dispatch/README.md) §3 makes every actual fourth admissible profile zero: \(d\odot f=0\) for \(f\in F_4\), \(d=qL(C)\), \(0\ne L\in\mathcal P_1\). The true ordinary-zero invariant characterization implies each such \(f\) is supported on the literal joint-zero axes and possibly the single dirty root fibre of a genuine affine \(L\). The actual cubic pure line under \(C(2)\) is generated by
\[
                         w=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3 .
\]
Let \(a\ne0\) be the first nonzero physical clock, and \(b\ne0,a\) the next distinct nonzero physical clock (exists by positive scalar exactness on the square of \(x(x-a)\)). On all physical rows before that second distinct debut at nonzero clock \(a\), the accessible nonzero clock labels are just \(a\). The true \(C(2)\) law gives \(w_i=a^3/6\ne0\) there, while \(w_i=0\) on each zero-clock row of that prefix, including any zero-clock row after a row at \(a\). Thus \(a\) has actual \(F_4\) support. At the actual debut at \(b\), suppose the whole \(F_4\) vanished. Then \(w_i=(Aw)_i=0\), since \(AF_3\subset F_4\). The latter zero forces its sum of actual taps into earlier \(a\)-rows zero, using their common nonzero value \(a^3/6\) and the other earlier zero values. The actual \(C(2)\) law and \(w_i=0\) now force the same diagonal both \(b/2\) and \(b/3\). This is impossible. Hence \(b\) also has actual \(F_4\) support.

So \(F_4\), of rank two, is supported at least at the two distinct nonzero physical labels. It cannot be supported only on the one possible nonliteral \(L\)-root fibre. This proves \(K\ne0\) directly, with no \(q\)-pairing on grade eight.

A numerical zero-base residual corresponds to an original ordinary-zero dirty block with raw signed sum zero; such a block contributes at least one independent nonliteral dimension of \(U\), and no two zero-base residuals can occur at the same clock by full trace. Since \(\dim U=3\) and \(K\ne0\), at least two residuals now force exactly two, each arising from a physical ordinary-zero pair with opposite nonzero raw signed weights, and exactly one literal joint-zero axis. Since \(F_4\) has rank two and its nonliteral support is at the unique \(L\)-root, that root is one of their labels, call it \(\rho\); write \(\sigma\ne\rho\) for the other residual clock. The exact census is
\[
   U=K+\mathbb R I_\rho+\mathbb R I_\sigma,\qquad
   \dim K=1,\qquad
   F_4=K+\mathbb R I_\rho,\quad f_5=4,\quad L(\rho)=0,\quad L(\sigma)\ne0 .
\tag{13}
\]
The \(I_\xi\)'s are actual indicators of their physical opposite-weight ordinary-zero pair, not pooled ordinary values. In particular \(\rho\) and the literal mask clock are distinct and nonzero by the earned two-support argument. No assumed grade-four invariance was needed before obtaining (13).

If there is full fifth refund, the actual moving mark is \(hR\) of degree at most one. The true grade-ten pairing \(d\cdot(I_\sigma\odot hR)=0\), with \(I_\sigma,hR\in F_5\), gives \(R(\sigma)=0\), since \(L(\sigma)\ne0\) and the actual local \(qh\)-sum is nonzero by its retained live head. Thus we may choose \(w=(C-\sigma I)g\) in (2). If refund is missing, the exact scalar part of the combined cut is
\[
                            \ell(p,0)=\gamma p(\sigma)
\tag{14}
\]
for a fixed scalar \(\gamma\): the only omitted invariant part not in \(F_4\) is the physical indicator \(I_\sigma\), whose scalar polynomial omitted coefficient is \(p(\sigma)\) by its two equal-clock constant values. The other two omitted directions lie in \(F_4\), so their true \(A\)-images have no escaping cubic head coefficient. The same applies to the chosen lift's omitted \(U\)-component. Accordingly \(\gamma=0\) kills every combined-cut cubic coefficient, and yields the full numerical bank (2) with mark \(w=(C-\sigma I)g\), even if the original invariant refund itself is missing. This is an actual numerical equality, not a claim of a new untwisted original grade-five lift.

## 5. Transfer the fully audited two-residual endpoint without its grade-eight parts

Now (13)–(14) and (1)–(2) are exactly the actual lower/local census of the [M5 complete two-residual proof](../dirk14-width-twenty-marked-full-eleven-m5-corefree-live-rank-three-complete/README.md). We audit the only dependency differences before using its two-residual arguments.

If \(\sigma=0\), use its clock-local causal elementary similarity adding the earlier literal origin to the zero-base residual at zero. The origin row is zero and the clocks agree, so lower triangularity, the original literal origin, terminal and all equations (1)–(2) or the combined cut are preserved in the numerical array. This converts that single zero base to a base-live origin copy without altering the other head-only block or its base-live dead-peer property. The complete at-most-one-residual *numerical* proof of §3 now applies. It uses no grade-eight premise, so the old grade-eight preservation statement in the M5 repair is not needed. We may therefore assume both residual clocks nonzero.

Section 2 of the M5 proof audits all earlier numerical chronologies when there are two zero bases. Its only use of the previous at-most-one-residual count was the role classification of the two possible extras before fifth. All later first-extra tests, distinct and mixed cases, same-clock fourth pair, and lower cut and fixed-quintic arguments use the actual selected rows and low banks; any grade-eight continuation it cites occurs after an explicit own-fifth pair, which §2 above has already excluded using those very selected rows. In particular the proof of the coupled silent-gap pair does not need any subsequent extras to be absent. Thus every preceding branch still transfers if the two possible extras before fifth are not both head-only. The at-most-three-extra cap follows from the actual sixteen retained nonterminal slots and the same thirteen signed-live base-live labels. The only new role is that both physical head-only residues occur before fifth, which is addressed separately by the old M5 proof's §§3–5.

For the nonzero missing-cut coefficient \(\gamma\ne0\), the actual two-extra rank analysis gives \(xV_4\) on the true scalar cut, where \(V_4\) is the four first proper hull. It also gives the true effective degree-six kernel with both extra-root factors: its effective head values at all first-four proper clocks are nonzero, so \(\sigma\) is not among those four clocks. Equation (14) would require \(\sigma V_4(\sigma)=0\), contrary to the actual nonzero distinct role. This uses only the earlier true cut and full cubic degree-six bank, not a larger grade-eight strip.

For the full numerical bank (either full refund, or missing with \(\gamma=0\)), the same exact old §§4–5 apply with \(w=(C-\sigma I)g\). Their two-extra scalar/marked kernel and quadratic scalar discrepancy derive, before assigning the roles, the fixed Jacobi quartic \(U_4\) for one of \(s=6,7,8,9\), actual fifth's absolute clock one, and effective head
\[
                     g_i(t_i-\rho)(t_i-\sigma)=G(t_i),
                     \qquad G=J(xU_4),
\]
at the first five proper clocks; both residual labels are distinct from every one of these. These comparisons are exactly (1)–(2) on zero-base selected rows with their two actual mark-root factors. Neither grade eight nor a \(q\)-moment of a pure square is used to find this polynomial. The old early-extra guard uses only the scalar probes \(xH_3,x^2H_3\), \(H_3=U_4/(x-a)\) at actual fourth clock \(a\), with effective head \(G/(x-v)\) for the other extra's label \(v\). Its guarded exact ideal \([1]\) rules out either extra before fourth and depends only on the other clock and actual fourth, not on a grade-eight advance.

If the first extra after fourth is silent at \(\sigma\), the old actual compensated commutator of the interpolant of \(w\) makes the visible second extra at \(\rho\) explicit and kills its distinct-clock tap to the explicit fifth. The two residual roots then make its quadratic primitive comparison proportional to \(G\) on five proper clocks; double origin and degree at most six force the polynomial identity, whose differentiated scalar interpolant is zero at the four donor clocks, contrary to their live \(w\)-values.

In the visible-first role (\(\rho\) then \(\sigma\)), the true anchored interpolation
\[
               p_w=x\,\operatorname{rem}_{U_4}\!\left(\frac{G/x}{x-\rho}\right)
\]
uses the actual guard \(U_4(\rho)\ne0\). The compensated input \(\beta p_w-w\) forces the first visible extra explicit by its zero earlier commutator, and obtains the exact quadratic primitive root there. Its previous four donor comparisons thus force
\[
                   \operatorname{rem}_{U_4}
                     \left(\frac{(x-\sigma)Jp_w}{G}\right)\in\mathcal P_1 .
\]
Here \(G\) is a unit modulo \(U_4\) by the actual nonzero first-four effective heads. The exact two coefficient checks of M5 §5 use precisely these formulas, with the actual distinct \(\rho,\sigma\) and \(\rho\ne1\) guards. Its cubic equation gives \(\sigma=((s-3)\rho+1)/(s-2)\); the quadratic equation then requires one of \(11/4,1/5,65/6,1\), respectively, times \((\rho-1)^2\) zero. These four checked nonzero factors contradict the true \(\rho\ne1\). Both original arithmetic modes verify the exact polynomial inversion and integration identities without reducing unknown real parameters modulo a prime.

This finishes both-residual-before-fifth as well. Combined with the preceding at-most-one-residual closure and the actual two-support argument, every C(2) rank-three corefree live M6-double cell is excluded. No unrestricted stage-floor change is asserted.

## Replay

The shared verifier checks the cited direct endpoint manifests. The new arithmetic is the exact six-node quadratic reweight determinant and residual, reproduced by symbolic inversion and signed permutation block determinant modes. The actual two-row moment compatibility, dead-head and live terminal tests, all fixed Jacobi checks and chronological deductions are the existing pinned evidence with the necessary support and grade guards stated above. There is no Lean-native whole-tableau certificate or unrestricted lower-bound increase.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
