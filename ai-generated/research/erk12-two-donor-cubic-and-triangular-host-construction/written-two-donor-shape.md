# A constructive two-donor opening for the 20→13 fold

**Scope and purpose.** Keep the original nine-row forward block, quartic decoder \(D\), three literal contacts \(0,a=1/4,\rho=1/2\) and forward output support \(0,a\). Keep the original physical suffix order, raws 10,11 and raw13 at their old clocks (raw13 is one), and both raws 16/17 at the original \(\gamma\). Free \(p,s,u,v,r\) at raws 12,14,15,18,19. This moves two genuine masked donors, not another late-pair subchart. Below are necessary donor-shape equations on the distinct-site \(r\ne1\) chart and an exact conditional construction of the first two polynomial-host levels on its regular live part. No donor solution, full tableau or stage-count change is asserted. For the construction itself take zero forward release; the necessary gates allow arbitrary compatible stacked release.

## The donor shapes, with one linear elimination

Set \(K=X(X-a)(X-\rho)\), \(Jf(X)=\int_0^X f(t)\,dt\), and
\[
H_2=K(X-c_{10})(X-c_{11}),\quad
h_3=(X-p)H_2,\quad h_4=(X-1)h_3,\quad h_5=(X-s)h_4.
\]
All three actual unmarked source banks \(K\mathbb P_d\), \(d=3,4,5\), are paid through size \(d+4\) by the two literal unmarked low contrasts and consecutive genuine bushes. Use the previous division-free rank proof, whose physical cut depends on actual chronological slots, not the old donor values. The three projectors are \((X-s)(X-u)(X-\gamma),(X-u)(X-\gamma),X-\gamma\). With strictness they retain only actual raws 18/19 in \(P_d(C) B h_d(c)\). First powers through \(\deg P_d+1\) and second powers through \(\deg P_d\) have true host orders at most twelve. The original host-only erasure applies exactly to these tests. Their two-moment pairs \(V_d=(A_d,B_d)\), with \(A_d=\int P_d Jh_d,\ B_d=\int XP_d Jh_d\), are collinear when \(r\ne1\): either the later singleton's mass is zero and the output map already has rank at most one, or its nonzero \(\sigma_{19}=-w_{19}(1-r)\) makes the physical response lie in a common one-dimensional kernel.

All padded products below use literal moments on \([0,1]\). Write
\[
j_k=\int X^k(X-\gamma)Jh_4,\quad
a_k=\int X^k(X-\gamma)J(Xh_4),\quad
k_i=\int X^i(X-\gamma)Jh_3 .
\]
Use \(j_0,j_1,j_2\), \(a_0,a_1\) and \(k_0,\ldots,k_3\). All are affine in \(p\). Put \(U=(a_0,a_1)\), \(J_*=(j_0,j_1)\), \(W=(j_1,j_2)\), and \(K_i=(k_i,k_{i+1})\) for \(i=0,1,2\). Then
\[
V_5=U-sJ_*,\quad V_4=W-uJ_*,\quad
V_3=K_2-(s+u)K_1+suK_0.
\]
The two first vectors have the same slope vector, so there is **no \(su\) term** in their wedge. With \(\epsilon=\det(U,J_*)\), \(b=\det(J_*,W)\), \(c=\det(U,W)\), the exact first equation is \(c-sb-u\epsilon=0\). On \(\epsilon(p)\ne0\) set \(n=c-sb,\ u=n/\epsilon\). The old raw15/19 wedge's paid linear coefficient is \(-\epsilon(p_{\rm old})\ne0\), since setting \(s=s_{\rm old}\) does not change that slope. Thus the degree-at-most-two polynomial \(\epsilon(p)\) is genuinely nonzero; no blanket positivity of it is presumed. Also \(V_5\ne0\) on this chart. The other rank wedge becomes
\[
F(p,s)=\det\!\left(V_5,\;\epsilon(K_2-sK_1)+n(-K_1+sK_0)\right)=0 .
\]

## The scalar invariant before choosing the two final clocks

Let \(\Pi=X(X-a)(X-c_{10})(X-c_{11})(X-p)(X-1)(X-s)(X-u)(X-\gamma)\), of degree nine, and \(m_i^\Pi=\int X^i\Pi\). On eleven distinct labelled scalar sites, the scalar condition is
\[
m_2^\Pi-(v+r)m_1^\Pi+vr\,m_0^\Pi=0 .
\]
There is also a second necessary donor-shape equation, not a fit of any late coefficient. For \(h_5\) its only possible response labels are \(\gamma,v,r\). First moments through degree two determine the singleton weighted responses
\[
Y_v=(B_5-rA_5)/[(v-\gamma)(v-r)],\qquad
Y_r=(B_5-vA_5)/[(r-\gamma)(r-v)].
\]
On ordinary points, \(\sigma=q_0-w(I-C)\) has grouped \(K(x)\sigma(x)=\kappa/\Omega'(x)\), with \(\kappa\ne0\) by the actual last live raw19. Project \(\sigma(C-\gamma I)B h_5=0\), drop the repeat without dividing its mass, and use the scalar cardinal identity \(\mu_x K(x)\Omega'(x)=g_x(x-\rho)\) where \(g_v=m_1^\Pi-r m_0^\Pi,\ g_r=m_1^\Pi-v m_0^\Pi\). Multiplying the two distinct late denominators gives
\[
g_r(r-\rho)(B_5-rA_5)-g_v(v-\rho)(B_5-vA_5)=0 .
\]
Dividing the nonzero \(r-v\) and using the scalar condition eliminates late clocks and gives
\[
A_5(m_2^\Pi-\rho m_1^\Pi)-B_5(m_1^\Pi-\rho m_0^\Pi)=0 .
\]
Equivalently, by \(\Pi(X)(X-\rho)=h_5(X)(X-u)(X-\gamma)\), the second cleared equation is
\[
G(p,s)=\int (A_5 X-B_5)(X-\gamma)(\epsilon X-n)h_5(X)\,dX=0 .
\]
The displayed products in \(F,G\) have bidegree at most \((4,3)\) in \((p,s)\): \(V_5\) is affine in each, the \(j,a,k\) inputs are affine in \(p\), and \(b,c,\epsilon\) are quadratic at most. Every integral has integrand degree at most eleven. A nonzero fixed \(p_{\rm old}\) padded six-by-six Sylvester determinant would prove \({\rm Res}_s(F,G)\) is not identically zero and has \(p\)-degree at most 24. This is one shape screen, not individual pair enumeration or a generic bivariate resultant run.

**Separate boundary cases.** At \(\epsilon=0\) retain \(c-sb=0\): \(b\ne0\) determines \(s\) but not \(u\); \(b=0,c\ne0\) is inconsistent; if both vanish the first wedge is silent. Retain all three pairwise minors if \(V_5\) can vanish, and use the original host equations, not a divided expression. Distinctness is needed for the scalar cardinal reduction but not for the physical rank assertion. For the invariant, a single dead late mass makes the corresponding \(Y\) and \(g\) zero, supplying the same cleared equation directly; if both are dead both \(A_5,B_5\) vanish, impossible on \(\epsilon\ne0\). A dead fixed/pooled \(\gamma\) mass and either physical split endpoint are never divided by. If a suffix clock is at the third contact \(\rho\), then \(\kappa=0\) from its grouped read. With both late masses live the actual last raw19 must be that contact or its nonzero singleton \(\sigma\) gives a contradiction. If it is the contact, projection by \(C-\gamma I\) and the zero \(\sigma_v\) give \(Y_r=0\); then both terms of the cleared equation vanish. No division by \(K(\rho)\) occurs. Choose the off-contact, live regular part for the construction below.

The \(r=1\) branch is a separate scalar site count, not automatically forbidden when \(p,s\) vary. With fixed \(p,s,u\), the degree-ten nodal \(\Pi(X)(X-v)\) must have zero integral against \(1,X\). A live distinct \(v\) has \(m_0^\Pi\ne0\), so \(v=m_1^\Pi/m_0^\Pi\) and \(m_0^\Pi m_2^\Pi-(m_1^\Pi)^2=0\). The late rank argument at \(r=1\) still works if a late mass is zero, if \(v=r\), or if \(\sigma_{18}\ne0\); its live balanced-tap residual is genuinely separate. For distinct \(u,v\), live movers and no contact, the already proved shifted clock-one scalar identity also generalizes with the variable \(h_4\) here. Its signed determinant in the shifted \(h_4\) moments is now a condition of bidegree at most \((2,1)\) in \((p,s)\), not the previously evaluated fixed sign at \(p_{\rm old},s_{\rm old}\). Do not import that fixed veto into the moved-donor chart.

## A smaller leading shape screen from both h4 projections

On distinct, off-contact sites with live late movers, the \(h_4\) projected read of exponent one is also available, not only the projector of degree two that drops \(u\). This extra read can be consumed **before** choosing the late pair. Define the three-vectors
\[
\mathbf J=(j_0,j_1,j_2),\quad
L_i^{(1)}=\int X^i(X-\gamma)h_4,\quad
L_i^{(X)}=\int X^{i+1}(X-\gamma)h_4,\quad
\mathbf L(s)=\mathbf L^{(X)}-s\mathbf L^{(1)},\qquad i=0,1,2 .
\]
All integrands have degree at most eleven, and all three columns before the \(s\)-combination are affine in \(p\).

For the physical \(B h_4(c)\) write the four grouped weighted responses \(Y_u,Y_\gamma,Y_v,Y_r\); strictness kills earlier receivers. Put
\(\Theta_x=(x-\gamma)Y_x/[g_x(x-\rho)]\) for the live, off-contact singleton labels \(u,v,r\). In this paragraph require the prospective live singleton \(u\) as well (the ordinary cardinal \(g_u\) here is the integral of the eleven-site quotient at \(u\)). The two exact projected ordinary-\(\sigma\) reads with polynomials \(X-\gamma\) and \((X-u)(X-\gamma)\) give
\(\Theta_u+\Theta_v+\Theta_r=0\) and \((v-u)\Theta_v+(r-u)\Theta_r=0\). They use source size at most eight and total host order at most twelve. The latter and the genuine first moments give a common factor
\[
\alpha=\frac{B_4-rA_4}{g_v(v-\rho)}
      =\frac{B_4-vA_4}{g_r(r-\rho)} .
\]
Subtract and add the two lines to obtain \(A_4=\alpha(m_1^\Pi-\rho m_0^\Pi),\ B_4=\alpha(m_2^\Pi-\rho m_1^\Pi)\). These are \(A_4=\alpha(L_1(s)-u L_0(s)),\ B_4=\alpha(L_2(s)-u L_1(s))\). The \(X-\gamma\) projection also gives \(\Theta_u=\alpha/Q(u)\), \(Q=(X-v)(X-r)\). Its independent first-moment cardinal value is
\[
\Theta_u=\frac{\int (X-\gamma) Q\,Jh_4}{Q(u)g_u(u-\rho)} .
\]
The nonzero \(Q(u)\) is guarded by the distinct scalar labels. Since \(\int \Pi Q=0\),
\((u-\rho)g_u = \int [\Pi/(X-u)](X-\rho)Q
=\int (X-s)(X-\gamma)h_4 Q\).
Writing \(S=v+r,P_0=vr\), the additional identity is
\(j_2-Sj_1+P_0 j_0=\alpha(L_2-SL_1+P_0L_0)\).
Together with the preceding two identities, its difference is exactly \(Q(u)(j_0-\alpha L_0)\). Thus \(\mathbf J=\alpha\mathbf L(s)\). Conversely this equality pays both projected h4 identities at actual scalar quadrature, with no hidden divisions at \(m_0^\Pi=0\). The \(\alpha=0\) alternative forces \(A_4=B_4=j_0=0\), hence all three \(j_i=0\); conversely a zero \(\mathbf J\) makes this h4 test silent. That is an actual exceptional case, but it lies in \(\epsilon=0\) since \(J_*=(j_0,j_1)\). On \(\epsilon\ne0\), therefore, \(\mathbf J\ne0\) and \(\alpha\ne0\).

A leading necessary condition independent of \(s,u,v,r\) is therefore the **single cubic**
\[
\mathscr C(p)=\det(\mathbf J,\mathbf L^{(X)},\mathbf L^{(1)})=0 .
\]
At a regular root, solve \(\mathbf L^{(X)}=s\mathbf L^{(1)}+\lambda\mathbf J\) for \(s,\lambda=1/\alpha\ne0\) using an actual nonzero minor of the two known columns. If their columns are dependent, test membership separately and do not divide a zero minor. Then set \(u=n/\epsilon\) and check the true \(h_3\) wedge \(F\). This \(h_4\) condition is stronger than using only the degree-two \(h_4\) projection: it includes its lower projection, not just the relation for \(A_4,B_4\). Together with the \(V_4,V_5\) wedge it already implies \(G=0\) because \((m_1^\Pi-\rho m_0^\Pi,m_2^\Pi-\rho m_1^\Pi)=\lambda V_4\). This is a smaller first screen than the optional pairwise resultant and does not assert its root is admissible.

## A real scalar pencil and an exact first-host construction

Suppose an admissible real \((p,s)\) passes \(F,G\), with \(\epsilon\ne0\) and the nine fixed sites after setting \(u=n/\epsilon\) distinct and off the unweighted contact. Set \(S=v+r,\ P_0=vr\). The remaining scalar equation is the affine line \(m_2^\Pi-S m_1^\Pi+P_0 m_0^\Pi=0\). If \(m_0^\Pi\ne0\), large \(|S|\) makes the resulting discriminant \(S^2-4P_0\) positive. If \(m_0^\Pi=0\) and \(m_1^\Pi\ne0\), fix \(S=m_2^\Pi/m_1^\Pi\) and take sufficiently negative \(P_0\); both cardinal numerators are then \(m_1^\Pi\). If both coefficients are zero, either there is no scalar line or both moving masses are zero, outside the live construction. More generally their product is \((m_1^\Pi)^2-m_0^\Pi m_2^\Pi\) by the scalar equation. If nonzero, an identically fixed root is impossible, so finitely many forbidden parameter values remove all collisions and the third contact. Each fixed singleton's cardinal numerator is affine along this line. Its possible isolated zero is another finite deletion; an identically dead fixed singleton instead fails the fully live constructive subchart and remains a separate case. Both assignments of the distinct real roots are available for the next tests. Cardinal weights on the eleven sites integrate degree eleven by linear division by the monic degree-eleven nodal polynomial. This is scalar freedom **conditional on a successful donor shape**, not evidence that one exists.

Now additionally require every singleton suffix receiving weight to be nonzero and choose both physical \(\gamma\) weights nonzero with their given sum, even if this sum is zero. Take the literal attachment \(A_{S,F}=JD(c)-B D(c)\) and no release. The original forward decoder is exact through size five, so this maintains truthful low profiles and the intended clock row sums for any strict \(B\).

For true first hosts on normalized sources with all root children of size at most five, a convenient **sufficient constructive system** is all bivariate moments
\[
\sum_{i>j} Z_{ij}\,c_i^\ell c_j^k
=\int_0^1\!\int_0^X X^\ell K(t)t^k\,dt\,dX,\qquad
  k+\ell\le7,\qquad Z_{ij}=w_i B_{ij}K(c_j).
\]
All actual first-host discrepancy reads in scope belong to this polynomial bank: for a source size \(N\ge6\) its discrepancy is in \(K\mathbb P_{N-4}\) and \(\ell\le11-N\); lower discrepancies vanish by decoder exactness. The full triangle is a deliberate sufficient interpolation system; some high powers on the shortest sources need not be claimed separately as literal necessary tests.

There are exactly 36 collapsed off-diagonal strict pairs on the nine distinct labels. They are unisolvent for total bivariate degree at most seven: a polynomial vanishing on them has eight donor roots on the last recipient line, so that entire restriction vanishes and its recipient-line factor divides the polynomial. Divide and repeat with seven donor roots on the preceding line, then six, down to one. Hence the only vanishing polynomial is zero, and the 36×36 moment solve exists uniquely for the collapsed off-diagonal entries at any prescribed internal \((\gamma,\gamma)\) weight \(\eta=Z_{17,16}\), whose monomial contribution is subtracted. The physical repeat has six incoming edges that can be split between recipient rows and two outgoing edges that can be split between donor columns. Strictness permits every such split, since the repeat is consecutive. Thus there are exactly \(1+6+2=9\) real tap freedoms at fixed physical weights; the repeat weight split is a separate scalar freedom. Zero-pooled \(\gamma\) causes no problem in this construction if both physical weights are nonzero. A dead singleton instead requires its determined weighted row to be zero and is not covered by the free division \(B_{ij}=Z_{ij}/[w_i K(c_j)]\).

## The first remaining deeper host equations can also be staged

Use the genuine double hosts with inner exponent \(j\) and no outer leaf. For \(j=0,1,2,3\) their necessary and sufficient polynomial read in this unmarked bank is \(\sigma C^jB h(c)=0\) for \(h\in K\mathbb P_{6-j}\) (total host order at most twelve). At \(j=4\) use the actual size-six bank instead, not a fabricated third independent cofactor. This covers only these host placements, not every deeper or mixed true root.

The above interpolation gives a useful construction order. A change in internal \(\eta\) changes collapsed off-diagonal entries only on the recipient lines \(r,v,\gamma\): evaluation at \((\gamma,\gamma)\) in the reverse line-peeling interpolation uses those three lines and no earlier line, since after peeling them the remaining polynomial is divisible by \(Y-\gamma\). For any \(h\in K\mathbb P_5\) the three first moments \(0,1,2\) now force the **net** changes of the grouped responses (including the changed internal edge) on all three lines to vanish. The grouped \(\sigma\) is fixed by the first hosts and the strict last singleton. Thus the projected reads \(\sigma(C^j-\gamma^j I)B h(c)=0\) for \(j\ge1\) in the indicated banks depend only on the scalar pencil, not on the nine freedoms. This includes the degree-one \(h_4\) read consumed by the sharper donor screen above. For the remaining projected equations use the stated genuine banks (\(j=1,2,3\) on \(K\mathbb P_{6-j}\), and \(j=4\) on the genuine size-six bank), evaluated on the collapsed first-host solution. In particular the lower \(h_3\) projections that still see actual raw14 and raw15 were not paid by its two-tail wedge. These are extra scalar constraints; no identity turns all of them into the first two donor-shape equations or into the cubic screen, and one should not assume that a real late pencil survives them.

If all those projected equations pass, the unprojected \(j=0\) family reduces constructively as follows. Fix the individual \(\sigma_{17}\) by one outgoing split, adjustable independently of \(\eta\), and use incoming splits only later. The factor \(\sigma_{16}/w_{16}-\sigma_{17}/w_{17}\) may be chosen nonzero: it is affine nonconstant in this contrast unless the pooled weight at \(\gamma\) is zero, in which case it equals \((\sigma_{16}+\sigma_{17})/w_{16}\ne0\) by the grouped anchor. For \(h=K\prod_{i=10}^{15}(X-c_i)\), the one additional cofactor degree six, incoming splits cannot affect the response. Write \(q_\gamma=\prod_{i=10}^{15}(\gamma-c_i)\ne0\). That response has \(Y_\gamma=\eta q_\gamma\) solely at the second physical repeat row, and the first moments \(0,1\) fix \(Y_v,Y_r\) affine in \(\eta\). The exact slope of \(\sigma B h(c)\) in \(\eta\), at fixed \(\sigma_{17}\), is
\[
q_\gamma\left[\frac{\sigma_{17}}{w_{17}}
-\frac{r-\gamma}{r-v}\frac{\sigma_v}{w_v}
+\frac{v-\gamma}{r-v}\frac{\sigma_r}{w_r}\right].
\]
It is affine nonconstant in the same freely chosen contrast, so avoid its single zero as well and solve this one equation for \(\eta\). The six incoming splits now solve the six \(K\mathbb P_5\) reads by degree-five interpolation on the earlier actual clocks 10–15: changing the weighted incoming split at donor \(c_i\) changes the read by that split times \((\sigma_{16}/w_{16}-\sigma_{17}/w_{17})\,h(c_i)/K(c_i)\). They do not change the degree-six mask read. One neutral outgoing split remains. Thus successful scalar projected tests would produce exact selected first and second hosts, with no all-tree or order-twelve claim.

## One small held coefficient and nonidentity screen

The first held read is only the fixed specialization \(\mathscr C(p_{\rm old})\) from the paid \(h_4\) array. Multiply the \(\mathbf J\) column by 12 and use integer coefficients to avoid any integration division; compare cofactor and six-term determinant reads. A separated sign proves general nonidentity and excludes the original raw12 on the guarded shape chart, but neither earns exact cubic degree nor finds a real admissible root. Full coefficient generation can follow separately if warranted. Only one new fixed scalar integral is needed for the whole sharper shape stencil: \(M_0=\int H_2\). Check it by literal polynomial coefficient integration and by original quadrature (seven possible visits: old raws 12,13,14,15,16/17,18,19; the two early donors and both weighted forward sites are exact roots). The archived \(h_3(p_{\rm old})\) array \(m_0,\ldots,m_5\) then gives \(M_{k+1}=m_k+p_{\rm old} M_k\) through \(M_6\), where \(M_k=\int X^kH_2\). Hence the affine moment stencil for the variable \(h_4\) is
\[
m_k(h_4(p))=(M_{k+2}-M_{k+1})-p(M_{k+1}-M_k),\qquad 0\le k\le4 .
\]
Build the at most four coefficients of \(\mathscr C(p)\) with the three affine columns, no generic resultant. For a later coefficient read, intersect its specialization at \(p_{\rm old}\) with the separate paid \(h_4\) read. If the determinant sign separates there, it is a genuinely nonzero cubic-or-lower shape screen; only a separated leading coefficient earns degree exactly three. This also tests old raw12 directly without checking a movement pair or solving late roots. Otherwise report unseparated, not compatible donor shapes. The optional two-cubic resultant is a weaker fallback, not a prerequisite or a run.
