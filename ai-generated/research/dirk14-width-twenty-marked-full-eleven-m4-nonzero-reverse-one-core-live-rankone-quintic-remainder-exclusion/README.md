# Full-eleven M4-double: complete exclusion of the invisible rank-one fifth plane \(\mathcal P_2\)

**Scoped theorem.** In the original real ordinary lower-triangular width-twenty order-fourteen rank tuple
\[
                (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20),
\]
with one reverse and one forward invariant core, live numerical \(q\)-pools and \(d\in U_r\), the rank-four fifth space \(F_5=U_f+h\mathcal P_2\) is impossible. The previous [zero-remainder proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-quintic-identity-exclusion/README.md) already excludes an identically zero terminal polynomial in this case; we exclude its nonzero remainder below.

The new argument establishes an exact ordinary/signed residue by a rational sum, then transfers the old width-nineteen shadow and reflected-ratio contradictions using the additional head degree at width twenty. It covers an actual affine cancellation root with a nonnormal head amplitude, including arbitrary multiplicity of its scalar numerator. The affine-common-factor fifth and rank-three fifth remain separate.

## 1. True class trace and exact clean residues

The pinned zero-remainder proof, §1, does not require the terminal remainder to vanish for its class-trace conclusion. Here \(F_4=U_f+\mathbb RhR\) with \(R\in\mathcal P_1\setminus0\), and \(h\) is a true grade-five mark since \(F_5=U_f+h\mathcal P_2\). Its square in \(E_{10}\) is annihilated by \(d\), the sole local reverse direction. Thus the actual \(E_{10}=\operatorname{Ann}d\) is the full class-constant space, with eight ordinary clean classes (positive Lobatto pools), one mask class, ten head-live classes at distinct numerical head labels, and one additional physical representative duplicating one of these classes. The mask indicator \(m\) spans \(U_f=F_3\) and has one clock \(t_m\); \(h=0\) on it. The literal origin is the original zero first row, the literal terminal has \(Ae_s=0,c_s=1\), and both are separate clean classes. At a shared clock the clean and live head remain distinct classes. The actual mask first representative is before the first proper clean: the first nonzero original clock has nonzero cubic defect by the true \(C(2)\) first-current formula, so belongs to the mask.

The genuine bands are
\[
\begin{gathered}
 F_6=U_f+h\mathcal P_4,\quad F_7=U_f+h\mathcal P_5,\quad
 E_8=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_6,\\
 M_3=\mathbb Rd,\quad M_4=\mathbb Rd+q\mathcal P_1,\quad
 M_5=\mathbb Rd+q\mathcal P_2,\quad M_6=\mathbb Rd+q\mathcal P_3,\quad
 M_7^0=\mathbb Rd+q\mathcal P_4 .
\end{gathered}
\tag{1}
\]
The original scalar moments are exact through degree thirteen and \(q\) kills scalar powers through ten. The actual profile from the fifth low-profile proof is
\[
 hR=T\quad\text{on all actual head-live rows},\quad
 \deg T=5,\qquad e_s=G(\mathbf c)+u_s+hS_5(C),\quad
 G=xD,\ D=L'_7/56,\quad\deg S_5\le5.
\]
The monic hull \(V\) of the ten head labels has degree ten. We assume the remaining terminal relation
\[
                          RG+S_5 T=\zeta V,\qquad \zeta\ne0.
\tag{2}
\]
We may scale \(h,R,S_5,\zeta\) consistently so \(R=1\) or \(R=x-\rho\); no other data or profile is changed.

For clarity derive the actual **clean class** signed pool, not the signed pool at a shared numerical clock. Write \(Q_x=[q]_x,\ H_x=[qh]_x\) for the full numerical pools, and \(\mathcal Q(z)=\sum_x Q_x/(z-x),\ \mathcal H(z)=\sum_x H_x/(z-x)\) for their rational sums. The head moments through degree eight and ten distinct live \(H_x\) give \(\mathcal H(z)=\eta/V(z),\ \eta\ne0\). Pairing the actual terminal identity locally gives \(G(x)Q_x+S_5(x)H_x=0\). Multiplying a rational sum by a polynomial of degree \(j\) and moving that polynomial inside its numerator changes it only by a polynomial of moments through degree \(j-1\). Those moments vanish for both present products. Thus
\[
                        G(z)\mathcal Q(z)=-S_5(z)\eta/V(z).
\]
The genuine grade-five contrast
\[
                      \Theta=T(\mathbf c)-hR(C)-T(t_m)m
\tag{3}
\]
is clean-only. Its local \(q\)-pool is \(TQ_x-RH_x\); the mask is \(q\)-silent. The same moment calculation and (2) give exactly
\[
             \sum_x\frac{[q\Theta]_x}{z-x}
               =T(z)\mathcal Q(z)-R(z)\eta/V(z)
               =-\eta\zeta/G(z).
\tag{4}
\]
At every one of the seven simple roots \(r\) of \(G\), the residue on the right is nonzero. The left uses only the actual clean class at \(r\), since all heads and the mask are zero on \(\Theta\). Therefore
\[
             T(r)\ne0,\qquad q_{\rm clean}(r)
                           =-\frac{\eta\zeta}{G'(r)T(r)} .
\tag{5}
\]
This holds also when a head shares the numerical clock \(r\), without a numerical division at any possibly canceled head value. In particular \(T(0)\) and all six proper samples are nonzero. In the affine case when \(R\mid T\), write \(T=R P_0,\deg P_0=4\). Every head away from \(\rho\) then has \(h=P_0\). There must be one head class at \(\rho\) with \(h_\rho\ne P_0(\rho)\); otherwise \(G+S_5P_0\) vanishes at ten distinct labels in degree at most nine, contradicting (2). Necessarily \(\rho\) is not a root of \(G\) by (5). We make no assumption that \(P_0(\rho)\ne0\).

In reverse physical order use \(y=1-c\), \(N\) the reversed transpose, \(\pi\) the class-sum map and \(E\) the zero insertion at earliest forward representatives (latest reverse representatives). Then \(N'=\pi N E\) is triangular, with retained bases \(\beta=\pi b,W=\pi q\); it is the transpose of the earliest-representative causal class matrix. The only omitted relation is \(d\); its advance in \(M_4\) projects to \(W\mathcal P_1\). The exact true reverse primitive laws therefore give scalar errors \(W\mathcal P_1\) through degree three, \(W\mathcal P_2,W\mathcal P_3,W\mathcal P_4\) through degrees four, five, six respectively, and
\[
                 N'W,\ N'(yW)\in W\mathcal P_2,\qquad
                         N'(y^2W)\in W\mathcal P_3 .
\tag{6}
\]
These are precisely the old reflected budgets, using \(q,yq\in M_4,\ y^2q\in M_5\). The mask has \(\beta=W=0\); the reverse origin (literal terminal) has \(\beta>0,W=0\). Each retained head class has \(\beta=0,W\ne0\) by its nonzero \(H_x\), and every proper clean has \(\beta>0,W\ne0\) by (5). Its diagonal is its actual earliest-forward-representative diagonal.

At the clean classes the true \(F_8,F_9\) sample lines are exactly those in the [old late-head lemma](../dirk14-m4-one-one-invisible-late-head-exclusion/README.md), §1: interpolate their eight clean values by a polynomial of degree at most seven. The origin anchors that polynomial at zero and the exact ordinary pairing through degree five, respectively four, makes it lie in
\[
 H_8=L_6+L_7,\qquad \operatorname{span}(H_8,H_9),\quad H_9=L_5-L_7.
\]
Here the notation for the first space means the line spanned by \(H_8\). The positive ordinary class masses and class-constant true values pay these tests, even for the duplicate physical row. At each proper \(D\)-root \(r\), \(H_8(r)=2r L_7(r)\ne0,\ 3H_9(r)=13(r-1)H_8(r)\). These exact identities and the fixed ordinary weight formula \(\beta_r=1/(56L_7(r)^2)\) are pinned in the old proofs. One proper clean zero kills the grade-eight clean line, and two distinct proper clean zeros kill both grade-nine lines.

## 2. A true grade-six single-head shadow, with the extra head degree

Take a head class \(\xi\) whose **first physical representative** is after the first proper forward clean \(a\). We construct a true \(\Phi\in E_6\), supported only on that head and the cleans, nonzero at the chosen head, with scalar model \(F=x(x-a)Q,\ \deg Q\le4,\ Q\ne0\), and
\[
                          T(r)=k(r-\xi)Q(r),\quad k\ne0
\tag{7}
\]
at each proper clean \(r\ne a\).

Put \(\Omega=V/(x-\xi)\), of degree nine. If \(R=1\), divide \(\Omega=T B+U\) with \(\deg B\le4,\deg U\le4\). Then \(G=\zeta(x-\xi)U+T V_2\) with \(\deg V_2\le2\) by (2), and \(Z=U(\mathbf c)+hB(C)-U(t_m)m\) is a genuine grade-six vector (all \(h\mathcal P_4\) are in \(F_6\)). It vanishes at every head except the selected one, where its value is \(\Omega(\xi)\ne0\).

If \(R=x-\rho\) is coprime to \(T\), first divide \(\Omega\) by \(T\), then change the quotient \(B\) of degree at most four by one constant to make \(\Omega-TB\) divisible by \(R\). This uses \(T(\rho)\ne0\). Put \(U=(\Omega-TB)/R\), of degree at most four. The head value of \(Z\) is \(\Omega/R\), since no live head can have label \(\rho\). Equation (2) and coprimality give \(G=\zeta(x-\xi)U+T V_2\) with \(\deg V_2\le2\) again.

In the actual anomaly case \(T=R P_0,\ h_\rho\ne P_0(\rho)\), suppose first \(\xi\ne\rho\). Write \(\Omega=R\Omega_0\); divide the degree-eight \(\Omega_0\) by the quartic \(P_0\). Change its quotient \(B\) by a constant so that
\[
 U=\Omega_0-P_0 B,\qquad
                 U(\rho)+h_\rho B(\rho)=0 .
\]
This is possible by the guarded anomaly \(h_\rho-P_0(\rho)\ne0\); \(\deg B,\deg U\le4\). Thus the same \(Z\) vanishes at all heads except the selected normal one, where its value \(\Omega_0(\xi)\ne0\). Cancel \(R\) in (2) to obtain
\[
        G-\zeta(x-\xi)U=P_0\big(\zeta(x-\xi)B-S_5\big).
\]
At the actual \(\rho\)-head, \(G+h_\rho S_5=U+h_\rho B=0\). Substituting gives \((h_\rho-P_0(\rho))(\zeta(\rho-\xi)B(\rho)-S_5(\rho))=0\), so the bracket is divisible by \(R\). Thus \(T=R P_0\), not just \(P_0\), divides the scalar difference, and again \(G=\zeta(x-\xi)U+T V_2\), \(\deg V_2\le2\). This argument permits \(P_0(\rho)=0\).

In all three cases subtract \((\alpha+\delta C)\Theta\) from \(Z\), choosing the two constants so its scalar model \(F=U-(\alpha+\delta x)T\) vanishes at zero and \(a\). This uses (5) and keeps the true grade at most six, and the chosen head's nonzero input unchanged. The residual relation becomes
\[
                         G=\zeta(x-\xi)F+\gamma x(x-a)T .
\tag{8}
\]
If \(\gamma=0\), then \(\xi\) is a proper fixed \(G\)-root other than \(0,a\) by the two anchors and squarefreeness. The actual \(\Phi\) vanishes through the first proper clean \(a\), so its true grade-seven primitive would require \(J[G/(x-\xi)](a)=0\), excluded by the fixed ordered unequal-center arithmetic of the old late-head lemma. Also \(F\ne0\), since otherwise (8) makes \(T\) vanish at other proper \(G\)-roots, contrary to (5). Divide \(F\) by \(x(x-a)\) and evaluate (8) at each proper root \(r\ne a\) to obtain (7).

If the selected head is itself the anomaly \(\xi=\rho\), the vector \(Z=P_0(\mathbf c)-h-P_0(t_m)m\) is genuine grade five because \(h\) is in \(F_5\). It vanishes at all other heads and has nonzero value at \(\rho\). Subtract \((\alpha+\delta C)\Theta\) as before. Its scalar model is \(F=P_0[1-(\alpha+\delta x)R]\). The bracket is nonzero, since \(R\) is genuinely affine and evaluates to zero at \(\rho\), and has the two roots zero and \(a\) by (5). Therefore \(Q\) is a nonzero multiple of \(P_0\), and \(T=R P_0\) gives (7). This selected-pole shadow is still genuine grade six; there is no spurious grade-four assumption on \(h\).

For every shadow thus obtained, \(F(0)=F(a)=0\), its actual values on mask and all other heads are zero, and at the proper cleans other than \(a\) both \(r-\xi\) and \(Q(r)\) are nonzero by (5),(7).

## 3. The actual fixed late-head tests transfer

Suppose the chosen head is after the second proper clean \(b_2\). The shadow \(\Phi\) is zero through \(a\) and strictly before \(b_2\). Its commutator \(K_A\Phi=(CA-AC-A^2)\Phi\in F_8\) vanishes at \(a\), killing the clean sample line. At the nonzero first-current input at \(b_2\) its value is minus the physical diagonal squared times the actual input, so that diagonal is zero. Consequently the genuine advances \(A\Phi,A(C\Phi)\) have zero values at \(a,b_2\), giving exactly the four equations of the old late-head lemma, in its model \(F=x(x-a)Q\):
\[
 JF(a)=JF(b_2)=0,\qquad
 J[xF](r)+\lambda H_8(r)=0\quad(r=a,b_2).
\tag{9}
\]
If the selected head is after the third proper clean \(c_3\), the analogous actual \((C-b_2)\Phi\in E_7\) has its commutator in \(F_9\), zero at the two preceding cleans, and refunds its \(c_3\) diagonal. The grade-eight primitive error has the same \(\lambda\) by subtracting the true grade-seven \(b_2A\Phi\); hence the same fifth equation is
\[
                     J[(x-b_2)F](c_3)+\lambda H_8(c_3)=0 .
\]
These statements concern the actual matrix, including any raw duplicate, whose true grade-eight/nine values are class-constant.

The reverse cuts of §4 of the old lemma have precisely their stated input here as well. For explicitness let \(y_i\) denote the proper reverse clocks in retained order, \(\xi_y=1-\xi\), and \(V_i=Q(1-y_i)G'(1-y_i)\beta_{1-y_i}\). The exact clean residue (5),(7) gives \((\beta/W)_i=\kappa(y_i-\xi_y)V_i\) with the same nonzero scalar scale, and all denominators nonzero.

* A head after the third forward clean occurs after the first three reverse proper cleans. The degree-four anchored nodal scalar \(p=y\prod_{i=1}^3(y-y_i)\) is zero through their actual prefix and that head. Its primitive error in \(W\mathcal P_2\) has the root \(\xi_y\), so division by that **polynomial factor** gives an affine fit to the three values \(V_i J_y p(y_i)\). Along with the five forward equations this is precisely the fixed six-by-six determinant test checked in the old lemma (all chronological orders of the six proper knots). It is impossible.
* For a head after the second forward clean, now choose the latest forward head, the first reverse head. It follows the first four reverse proper cleans and precedes the fifth. Let \(p(0)=0,\ p(y_i)=1/(\kappa V_i)\) at those first four; its degree is at most four. The inputs \(\beta p\) and \((y-\xi_y)W\) coincide on this whole actual prefix. Their true primitive errors have degree at most two in \(W\), by (6). Subtract their identical prefix outputs and divide the resulting multiplier by its root \(\xi_y\) to give the affine fit to \(V_i J_y p_*(y_i)\), with \(p_*(0)=0,\ p_*(y_i)=1/V_i\). This is exactly the old binary-quartic fit obstruction from the four forward equations (9): its fixed homogeneous Sylvester determinant is nonzero in all 720 orders, including either projective axis.

The original fixed determinant arithmetic is used only on these identical scalar equations and positive fixed grid weights. No unknown tableau parameter is specialized modulo a prime. Its grade/causality hypotheses have been re-earned above, with no requirement of nine head labels or a degree-four forward head cap. Thus every head first representative precedes the second proper forward clean.

## 4. The latest remaining head and the clean-only primitive comparison

If any head remains after the first proper clean \(a\), choose the latest forward head \(\xi\). It is before \(b_2\) by §3. Its shadow first nonzero physical input is at its own first representative: the earlier clean origin and \(a\) are anchored, all other heads and the mask are zero. Its true \(K_A\Phi\in F_8\) vanishes at \(a\), killing the scalar \(H_8\) component in (1). It also vanishes at the earlier first mask representative, killing its invariant component. Thus it is \(h\) times a polynomial of degree at most six. All nine other distinct head labels precede the selected first representative and give actual zeros of this multiplier by the triangular prefix. Hence \(K_A\Phi=0\) globally, with no need of a special physical duplicate placement or a contiguous block assumption. Its nonzero first-current input refunds the actual head diagonal. The true \(A\Phi\in E_7\) is then zero on every first head representative and mask, and every later copy by \(E_{10}\) class constancy. It is clean-only.

We record the general terminal comparison for this argument and the final case. If a true grade-six input with scalar model \(F\) has a clean-only advance, write its primitive scalar \(U=JF\), so the actual advance equals \(U(\mathbf c)+u+h Q_5(C)\) with \(\deg Q_5\le5\). On all ten actual heads \(U+h Q_5=0\); hence \(R U+T Q_5\) vanishes on their ten distinct labels in degree at most ten. Comparing it with (2) gives a real \(\ell\) with
\[
                       R(U-\ell G)+T(Q_5-\ell S_5)=0 .
\]
When \(R,T\) are coprime (or \(R=1\)), this gives \(U=\ell G+T V_2,\deg V_2\le2\). In the actual anomaly case \(T=R P_0\), cancel \(R\) in the polynomial identity and compare at the actual head \(\rho\) with the physical clean-only advance and terminal values:
\[
 (U-\ell G)(\rho)+P_0(\rho)(Q_5-\ell S_5)(\rho)=0,
 \qquad
 (U-\ell G)(\rho)+h_\rho(Q_5-\ell S_5)(\rho)=0 .
\]
The guarded nonzero anomaly makes the second factor zero at \(\rho\). Thus \(R\) divides \(Q_5-\ell S_5\) as a polynomial, and the full \(T=R P_0\) divides \(U-\ell G\), even if \(P_0(\rho)=0\). The degree at most seven of the scalar gives the same degree-two quotient. This is the exact terminal comparison without a division at an active root.

For the selected latest shadow, \(JF(0)=JF(a)=0\) by its anchor and its zero primitive at \(a\). Since \(T\) is nonzero at the two roots of \(G\), the quotient \(V_2\) is proportional to \(x(x-a)\). Eliminating this product by (8), or by \(T\propto(x-\xi)Q\) for the selected anomaly, gives the two-scalar Euler identity
\[
                  JF=\alpha G+\lambda(x-\xi)F,\qquad\alpha\lambda\ne0.
\tag{10}
\]
Indeed \(\lambda=0\) would give \(F=\alpha G'\) and \(F(0)=0,G'(0)=1\); \(\alpha=0\) would force \(F\) a single monomial about \(\xi\) by differentiation, impossible with its two distinct roots. As an actual physical clean-only equality this is \(A\Phi=\alpha e_s+\lambda(C-\xi)\Phi\). Now set \(\Psi=(C-\xi)\Phi\). From \(K_A\Phi=0,Ae_s=0,Ce_s=e_s\),
\[
                 (1+\lambda)A\Psi
                            =\alpha(1-\xi)e_s+\lambda(C-\xi)^2\Phi .
\tag{11}
\]
At the first physical \(b_2\)-row, \(\Phi_{b_2}=F(b_2)\ne0,\ b_2-\xi\ne0\) by (7); \(\Psi\) first becomes nonzero there. Thus \(\lambda\ne-1\), and that diagonal is \(\lambda(b_2-\xi)/(1+\lambda)\ne0\).

The true \(K_A\Psi\in F_9\) is clean-only, since all head and mask representatives precede \(b_2\) and later copies agree. Its value is zero at \(a\) and its physical pivot square at \(b_2\) is nonzero. Its proper clean values are therefore \(\chi(r-a)H_8(r)\), \(\chi\ne0\). Pair against just \(q,Cq\in M_4\) and use (5), \(H_8(r)=2rL_7(r)\), \(G'(r)=429r(r-a)K_a'(r)\), \(K_a=D/[429(x-a)]\). The two highest Lagrange coefficient tests give a quadratic interpolant of \(L_7/T\) on the other five proper knots. Using (7), this is
\[
                     (x-\xi)Q(x)B_2(x)\equiv L_7(x)\pmod{K_a(x)}
                      \qquad(\deg B_2\le2).
\tag{12}
\]
Equations (10),(12), with \(F=x(x-a)Q\), are exactly the hypotheses of the real simple-pole contradiction in the [old first-clean theorem](../dirk14-m4-one-one-first-clean-chronology/README.md), §§2–3: the polynomial identity \(T_3B=(1-x)K_a'+\omega K_a\) for \(JF=x^2(x-a)^2T_3\) gives four simple interior gap roots, of which at least one belongs simply to the quadratic \(B\); its Jacobi logarithmic-derivative equation forces \(\lambda=-1\). All denominator guards there are (7),(10),(12). This contradicts the physical \(b_2\)-row (11). No finite positive-resonance arithmetic is needed.

Therefore all ten head first representatives precede the first proper clean.

## 5. The common headless-tail contradiction closes the remainder

The true \(\Phi=C\Theta\in E_6\) has model \(xT\), is clean-only and anchored at zero, and has nonzero value \(aT(a)\) at the actual first proper clean. Its true \(A\Phi\) and \(K_A\Phi\) are all clean-only by the physical prefixes and class constancy (including any late duplicate). Apply the terminal comparison of §4 to \(U=J[xT]\). At zero \(U=G=0,T(0)\ne0\), so
\[
                    U=\ell G+xT B_1,\quad \deg B_1\le1,\qquad
                        A\Phi=\ell e_s+B_1(C)\Phi.
\tag{13}
\]
Its actual first proper diagonal is \(B_1(a)\).

If this diagonal is nonzero, the clean-only \(K_A\Phi\in F_8\) has nonzero first-current square and is a nonzero multiple of the clean line \(H_8\). Pairing against \(q,Cq,C^2q\in M_5=\operatorname{Ann}E_8\), with the actual residues (5), gives the three highest-coefficient tests of \(L_7/T\) on the six proper grid roots. Thus one \(B_2\in\mathcal P_2\) interpolates \(L_7/T\) there.

If the diagonal is zero, the clean-only \(K_A\Phi\) has zero scalar line at \(a\) and vanishes entirely. In (13), \(B_1\) cannot vanish identically (differentiate at zero and use \(G'(0)=1\)), so \(B_1=\lambda(x-a),\lambda\ne0\). The same physical commutator identity as (11), now for \(\Psi=(C-a)\Phi\), gives
\[
              (1+\lambda)A\Psi=\ell(1-a)e_s+\lambda(C-a)^2\Phi .
\]
At the first \(b_2\)-row this excludes \(\lambda=-1\) and gives its nonzero diagonal. The genuine clean-only \(K_A\Psi\in F_9\), zero at \(a\) and with that nonzero pivot square at \(b_2\), has proper clean values \(\chi(r-a)H_8(r)\). The two paid pairs \(q,Cq\in M_4\) now give the quadratic interpolant \(B_2\) of \(L_7/T\) on the five other proper roots. These are the first five proper reverse rows.

In both cases the exact residue (5) and fixed ordinary weights give \(W/\beta=\kappa p(y)\) on the first five proper reverse clean rows, with \(\kappa\ne0,\ p(y)=yB_2(1-y)\) of degree at most three, anchored at zero and nonzero at those five. All other inputs before and between these rows are the actual reverse origin or the silent mask; no heads intervene because of the proven first-clean chronology. The actual reverse budgets (6) are exactly those in the [old common reflected-ratio kernel](../dirk14-m4-one-one-early-heads-tail-kernel/README.md), §§3–4. They compare \(\beta p\) and \(W\) through those five rows and give \(J_y p=R_2p\) polynomially from five proper zeros and zero. Thus \(p\) is a monomial \(y^j\) up to scale, \(1\le j\le3\). The three global reads for \(Z=W-\kappa\beta y^j\) are
\[
                    N'(y^k Z)=y^{k+1}Z/(j+k+1),\quad k=0,1,2 .
\]
They apply on the actual retained entire array by true degree-five scalar and marked budgets. In the nonzero-diagonal case the ratio was obtained at all six proper cleans, so \(Z=0\) on the sixth too. In the zero-diagonal case its physical zero diagonal and the \(k=0\) identity force that sixth \(Z=0\). The retained diagonal is the actual earliest-forward-representative one, as established in §1.

The first reverse head has \(Z=W\ne0,\beta=0\) and all earlier inputs zero. If its clock \(y\ne0\), the \(k=0,1\) identities force different values of the same physical diagonal. If its clock is zero (a separate actual head, not the literal terminal), the second reverse head has nonzero clock and the \(k=1,2\) inputs kill the preceding zero-clock head, again forcing incompatible diagonals. The ten head labels guarantee those distinct entries; their precise count does not otherwise enter the kernel.

This proves the claimed nonzero-remainder exclusion, and together with the pinned identity case closes the entire invisible rank-one \(F_5=U_f+h\mathcal P_2\) rank-four fifth. Other fifth planes and other invariant ranks remain separate. No new unrestricted DIRK14 stage bound or native whole-tableau Lean certificate is asserted.

## Replay

The only arithmetic used is the previously checked fixed late-head determinants, Jacobi identities and reflected ratio kernel. Their exact direct parent manifests are pinned; no duplicate arithmetic script is necessary. The new residue, polynomial shadow with one extra head degree and actual physical chronology transfers are mathematical.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
