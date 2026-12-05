# Literal terminal stages and the corrected reverse band in the mixed fifteen-seed remainder

Work in the real [original rank-one fourth-surplus fifteen-seed chart](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md): strictly explicit order 16, width 26, \(f_8=10\), vanishing first reflected seed, \(\dim L_6=7\), with fifteen original quadratic seed sites at distinct clocks. Use the mixed localized correction \(\mathbf h\) whose support consists of two silent offseed sites \(t_1<t\), one living offseed site \(p\), and one seed site \(s\), all at the same clock. All four correction coefficients are nonzero. The [last-nonunit theorem](../erk16-real-rank-seven-last-nonunit-offseed-three-late-seeds/README.md) already excludes the divided form and gives \(p\) as the physically last living nonunit offseed site, \(s\) the first original seed after \(p\), and exactly two further original seeds. The original [five-late gate](../erk16-real-rank-seven-high-offseed-fifteen-one-live-five-late-seeds-excluded/README.md) gives \(t<p\).

Write \(N=A^{\mathsf T}\), \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), \(\mathbf y=\mathbf1-\mathbf c\), \(\mathbf d=2N(Y\mathbf b)-Y^2\mathbf b\), and \(D_j=\operatorname{span}(\mathbf d,Y\mathbf d,\ldots,Y^{j-1}\mathbf d)\). Thus the actual reflected flags satisfy \(L_j=D_j\) for \(j=1,2,3\), and \(L_j=D_j+\mathbb R\mathbf h\) for \(j=4,5,6\). The latter equalities follow from the actual fourth surplus, the fifteen distinct seed labels, the nested flag and \(\dim L_6=7\). We use the true inclusions \(NL_j\subseteq L_{j+1}\) in this range and the genuine vanishing first reflected seed \(N\mathbf b=Y\mathbf b\). None of the results below assert that a filtered seed band is an RK tableau.

## 1. Literal deletion of later silent offseed rows

The original literal last stage \(T\) has nonzero weight: otherwise its deletion, which changes no earlier row by strictness, would preserve all rooted order conditions and violate the [real floor of 26 stages](../erk16-real-stage-floor26/README.md). Then \((N\mathbf b)_T=0=y_Tb_T\) gives \(c_T=1\). In the four-live offseed case we first verify that the other three live offseed clocks are distinct and nonunit. Let \(J\) be the actual monic quintic fifth seed-trace generator. The true invisible fifth fit is \(b_iJ(c_i)=d_iP_0(c_i)\) on all seed sites with \(\deg P_0\le3\): the actual fifth lift and its first two marks have ordinary weighted vectors in \(P=D_6+\mathbb R\mathbf h\). The silent supported rows remove every \(\mathbf h\) coefficient, so the fifth fit and its second mark have degree at most five on the fifteen seed labels. Comparison there gives the degree-three bound for the fifth fit. The actual signed seed moments vanish through degree thirteen, since \(\mathbf y^{\odot r}\cdot\mathbf d=2\mathbf b^\mathsf T YA\mathbf y^{\odot r}-\mathbf b^\mathsf T\mathbf y^{\odot(r+2)}=0\) for \(r\le13\) by the ordinary rooted-order integrals (each is paid at size at most \(r+3\)). Therefore, for every polynomial \(Q\) of degree at most two, ordinary order sixteen gives
\[
 \int_0^1(1-X)J(X)^2Q(X)^2\,dX
   =\sum_{i\text{ offseed}}(1-c_i)b_iJ(c_i)^2Q(c_i)^2.
\]
The seeded part vanishes by pairing \(\mathbf d\) with \((1-X)P_0JQ^2\), of degree at most 13. The integral is strictly positive for every nonzero \(Q\). Fewer than three distinct nonunit living offseed clocks would admit a nonzero quadratic annihilating all such clocks. Thus with four physical living offseed sites, precisely three are nonunit and distinct, and precisely one is unit, the literal terminal. This count does not rule out a numerical unit clock at an original seed site.

Let \(b_*\) denote the **index**, not the weight, of the physically latest living nonunit offseed site outside the support of \(\mathbf h\). In this four-live case it exists by the preceding count, and lies before \(p\).

Suppose \(j>\max(t,b_*)\) is an original silent offseed site outside the support of \(\mathbf h\), with at most five original seed sites later than \(j\). The actual reverse moments
\[
             NC^k\mathbf d\in L_{k+2}\subseteq D_6+\mathbb R\mathbf h,
                       \qquad 0\le k\le4,
\]
all vanish at \(j\), since \(d_j=h_j=0\). There are at most five later, distinct seed clocks, each of nonzero \(d_i\). The Vandermonde equations force **every** literal later seeded tap \(a_{ij}=0\). This includes a numerical unit seed, even if its ordinary weight is nonzero.

If \(p>j\), the actual \(N\mathbf h\in L_5\) entry at \(j\) vanishes; its only remaining possible input is \(h_pa_{pj}\) because both supported silent rows are earlier and the seeded correction at \(s\) has zero tap. Hence \(a_{pj}=0\). If \(p<j\), that tap is already zero by strictness. Finally use \(N\mathbf b=Y\mathbf b\) at the silent index \(j\). All later nonzero ordinary-weight inputs except the literal terminal have just been ruled out: no other nonunit living offseed is later than \(b_*\), and only \(T\) is a unit living offseed. Thus \(b_Ta_{Tj}=0\), giving \(a_{Tj}=0\).

Delete simultaneously all original silent offseed sites outside the support that satisfy the stated threshold and five-later-seed condition. For any deleted column \(j\), every later nondeleted row is either a seed, a later supported stage \(p\), or the literal terminal: any later outside silent offseed site also meets the deletion criterion, by monotonicity of both the threshold and the number of later seeds. We have proved its taps into all retained later rows to be zero, and retained earlier rows already have zero taps by strictness.

Consequently literal restriction to the retained indices preserves **every rooted-tree order condition**, not merely the scalar or pure conditions used to find the deletion. Indeed, restriction preserves the leaf vector \(\mathbf1\); it preserves pointwise products, and on every vector \(\mathbf v\) the original identity \((A\mathbf v)|_{\mathrm{ret}}=A_{\mathrm{ret},\mathrm{ret}}(\mathbf v|_{\mathrm{ret}})\) follows from the established zero incidences. Induction on the rooted-tree defining operations proves that all weight-vector coordinates on retained stages are unchanged. The deleted ordinary weights are zero. The resulting tableau is real, strictly lower triangular and of order sixteen. A nonempty deletion contradicts the [established real floor of 26 stages](../erk16-real-stage-floor26/README.md). Hence no such deletion site exists.

In particular every original silent offseed site after \(p\), except the literal terminal which is not silent, would meet the deletion criterion. There are exactly three later seed sites, and no later nonunit living offseed site. Therefore in the four-live case the final five original physical stages, in one-based numbering, are
\[
                       p=22,\quad s=23,\quad i_2=24,\quad i_1=25,\quad T=26.
\]
Here \(i_1,i_2\) are the latest and second-latest original seed sites. A second useful consequence is conditional only on the original placement of the outside proper sites and last silent support: if both \(t\) and \(b_*\) precede the earliest of the final six original seeds, the final eight physical stages consist of those six seeds, \(p\), and \(T\). Their seed positions are \(19,20,21,23,24,25\). This is the case, for example, in the [moving zero ordinary-fit branch](../erk16-real-rank-seven-fifteen-mixed-zero-ordinary-fit-conic/README.md#4-the-original-left-and-right-stops-are-incompatible-with-zero-fit), which earns \(t<b_*\) and at least six original later seeds at \(b_*\). The general deletion result needs a unique original living unit offseed site; it does not conclude these same physical suffix indices at five living offseed sites.

## 2. An exact corrected band on twelve earlier seed clocks

This part works at either living count. Let \(x_1,x_2,u\) be the reflected clocks of the latest, second-latest and third-latest original seed rows, where \(u=y_s=y_p\ne0\). They are pairwise distinct. The prior reverse proof also gives \(x_1\ne0\). Set
\[
 \phi_2(X)=(X-x_1)(X-x_2),\qquad \Psi(X)=(X-u)\phi_2(X),\qquad
 \mathbf d'=\Psi(Y)\mathbf d .
\]
Precisely the three latest seed sites have been removed from the support: \(\mathbf d'\) has twelve earlier original nonzero entries, at twelve distinct clocks. Its signed moments vanish through degree 10 by the original degree-13 moments. Define
\[
 \beta=\frac{h_s}{d_s\phi_2(u)},\qquad
 \widetilde{\mathbf h}=\mathbf h-\beta\phi_2(Y)\mathbf d .
\]
The denominator and numerator in \(\beta\) are nonzero. The corrected vector belongs to the original \(L_4\), has the same offseed entries as \(\mathbf h\), and vanishes at all three late seed rows. In addition the following vector equality is literal:
\[
                          (Y-uI)\widetilde{\mathbf h}=-\beta\mathbf d'.
\]

The original \(N\mathbf d'\in L_5\), \(N(Y\mathbf d')\in L_6\), and \(N\widetilde{\mathbf h}\in L_5\) are each in an original band \(D_j+\mathbb R\mathbf h\), with the polynomial multiplier on \(\mathbf d\) of degree at most \(j-1\). Every input to these three reverse advances vanishes on every physical site after \(p\): the nonzero entries of \(\mathbf d'\) are all earlier, and the offseed support of \(\widetilde{\mathbf h}\) consists of \(t_1,t,p\). Therefore their actual entries at \(p\) and at the three latest seeds are zero, by strict triangularity. Since \(d_p=0\), \(h_p\ne0\), the coefficient of \(\mathbf h\) in each fit vanishes. Then the three distinct late seed clocks force each multiplier polynomial to be divisible by \(\Psi\). This gives the exact original identities
\[
   N\mathbf d'=P_1(Y)\mathbf d',\qquad
   N(Y\mathbf d')=P_2(Y)\mathbf d',\qquad
   N\widetilde{\mathbf h}=Q_1(Y)\mathbf d',
           \qquad \deg P_1,\deg Q_1\le1,\quad \deg P_2\le2 .
\]
If \(i_4\) is the fourth-latest original seed index and \(v=y_{i_4}\), then \(P_1(v)=0\): no later input of \(\mathbf d'\) is nonzero. In this filtered band \(u\) is disjoint from the twelve new seed clocks. It resembles a divided band, but **no** new ordinary reflected equations with \(\mathbf d'\) as quadratic seed have been inferred; in particular this is not another application of the last-nonunit theorem.

## 3. The fourth original seed has a forced nonzero tap into the living support

This statement is valid whenever the fourth-latest original seed \(i_4\) is after every living nonunit offseed site other than \(p\), at either living count. In particular this is true in the eight-stage physical suffix just proved. No degree-three global closure or extra ordinary fit is assumed.

Use the Newton notation of the [original three-seed calculation](../erk16-real-rank-seven-last-nonunit-offseed-three-late-seeds/README.md#3-three-later-seeds-force-a-clock-coincidence). On the original seed sites normalize the values \(w_i=-x_1y_i b_i/d_i\), so the first reverse value is one. Let \(L_j(m)\) be the top Newton coefficient of \(X^m w\) on the first \(j+1\) reverse seed rows. Write
\[
 H=L_1(0),\quad \ell=L_1(1)=1+x_2H,\quad
 k=L_2(0),\quad B=L_2(1),\quad M=L_2(2).
\]
The preceding exact three-seed result gives
\[
 uH=2\ell,\qquad H(u-2x_2)=2,\qquad k=-3H/u\ne0,\qquad
 B=2uk/3,\quad M=u^2k/2 .
\]
Let \(\sigma\) be the top coefficient of the interpolated output of the strictly causal seed-only operator on \(\phi_2\), restricted to the first four reverse seed rows. All lower-degree advances are the genuine affine and quadratic fits. The only additional possible offseed input in the three true ordinary reflected equations on these four rows occurs at the fourth, from \(p\). Every other later nonseed has \(Y\mathbf b=0\) by the chronological hypothesis; this includes any unit living sites. With \(\Phi_4(X)=\Psi(X)(X-v)\), the additional top coefficient in the equation with input \(Y^{m+1}\mathbf b\) equals \(\rho u^m\), where
\[
                  \rho=\frac{-x_1 u b_p a_{p,i_4}}{d_{i_4}\Phi_4'(v)}.
\]
All denominators here are nonzero, independently of whether \(v=0\). Taking the top coefficient after including that input in the actual primitive equations, for \(m=0,1,2\), gives
\[
         ((m+2)\sigma-1)L_2(m)-vL_3(m)=-(m+2)\rho u^m .
\]
This is the same degree-three Newton calculation as the earlier proof, except that the true added offseed input has been retained. In particular the polynomial residual has degree at most \(m\), so does not contribute. The Newton shifts \(L_3(m+1)=L_2(m)+vL_3(m)\) yield
\[
 \sigma(3B-2vk)=B+\rho(2v-3u),\qquad
 \sigma(4M-3vB)=M+\rho u(3v-4u).
\]
Cross elimination without division gives
\[
 0=(B+2vk)M-3vB^2+
      \rho\big[(2v-3u)(4M-3vB)-u(3v-4u)(3B-2vk)\big].
\]
Substitute \(B,M\) from above. The constant part is \(k^2u^2(u-v)/3\), the coefficient of \(\rho\) is \(2uk(u-v)^2\ne0\), and \(3B-2vk=2k(u-v)\ne0\). Thus
\[
 \rho=-\frac{uk}{6(u-v)},\qquad
 \sigma=\frac{u(7u-6v)}{12(u-v)^2},\qquad
 vL_3(0)=\frac{k(-u^2+8uv-6v^2)}{6(u-v)^2}.
\]
The last equality would give \(0=-k/6\) if \(v=0\). Hence the fourth-latest original seed is itself nonunit. Solving the definition of \(\rho\) and cancelling \(v-u\ne0\) gives the literal nonzero tap
\[
                     a_{p,i_4}=-\frac{k}{6x_1b_p}
                                  d_{i_4}(v-x_1)(v-x_2)\ne0.
\]
If \(t<i_4\) as in the eight-stage suffix of Section 1, then \(N\widetilde{\mathbf h}\) at \(i_4\) reads just \(h_pa_{p,i_4}\); its later corrected seed values are all zero. Consequently \(Q_1(v)\ne0\) while \(P_1(v)=0\). This confirms an actual extra input rather than just a formal corrected polynomial mode.

There is a further simple restriction if \(b_s=0\), for example when \(P_0=0\) because \(J(c_s)\ne0\). Put \(S=x_1+x_2\), \(R=x_1x_2\). The first-three Newton interpolant of \(w\) is then
\[
                     W_2(X)=k(X-u)(X+2u/3-S)
\]
The vanishing third value in the original Newton expansion \(1+H(u-x_1)+k\phi_2(u)=0\) gives \(3u^2-4uS+6R=0\), as in the [zero ordinary-fit conic](../erk16-real-rank-seven-fifteen-mixed-zero-ordinary-fit-conic/README.md#1-the-two-latest-seeded-weights-yield-a-conic). If the fourth seed were itself silent, then \(0=W_2(v)+L_3(0)\Psi(v)\). By the earned nonzero denominators \(v\), \(u-v\), and \(k\), this becomes
\[
 6v(u-v)^2(v+2u/3-S)+(-u^2+8uv-6v^2)(v^2-Sv+R)=0.
\]
Substitution of \(R=(4uS-3u^2)/6\) makes the left side \(u^2(-4Su+2Sv+3u^2)/6\). Hence \(Sv=3R\). If \(S=0\), the conic gives \(R=-u^2/2\ne0\), a contradiction. Thus a silent fourth seed in this case must have
\[
                             v=\frac{3x_1x_2}{x_1+x_2}.
\]
This is only a necessary condition at a possibly silent physical seed clock, not proof that it belongs to the ordinary weighted hull. No new unrestricted stage bound, full mixed-chart exclusion, or standalone Lean theorem is asserted.
