# A literal pure-axis deletion at the seventh-grade phase

**General deletion.** In a strict explicit order-\(N\) tableau, suppose \(d\ge2\), \(e_p\in F_d\) and a row \(r\) killing the genuine \(E_{d-1}\) is supported through physical \(p\), with \(r_p=1\). Delete \(p\) by literal restriction \(\pi\), reconstruct its read by solving \(r x=0\) from earlier retained reads, and write \(S\pi=I-e_pr,\ \pi S=I\). Then the strict tableau \(\pi AS,bS\) has order \(N\). No same-clock requirement and no multiplicative property of \(S\) are needed.

Indeed \(S\pi\) fixes every earlier grade and changes a grade \(\ge d\) column only by its genuine pure direction \(e_p\), preserving grade and scalar model. The restored reduced profile of a product is exactly \(S\pi(x\odot y)\) on the restored factors \(x,y\): it is **restriction** \(\pi\), not reconstruction \(S\), that preserves entrywise products. Its unary advance restores as \(S\pi A x\). Induction yields an actual original profile of the same true grade and model for every reduced rooted tree. Applying \(bS\) gives the original order. Strictness is by the earlier reconstruction, and \(r\mathbf1=0\) because \(\mathbf1\in E_{d-1}\).

**ERK12 rank-16 consequence.** In a real strict width-19 aligned ordinary order-12 tableau with the true terminal-axis lemma (\(W=L_5=\operatorname{Ann}E_6\) of rank five, \(f_6=7\)), suppose \(\dim E_7=16,\dim L_4=3\). Any raw \(p\) with \(L_4e_p=0\) must be an independent chronological \(E_6\)-read: there is no row \(r\in W\) with \(r_p\ne0\) and \(r_j=0\) for \(j>p\).

For \(p=1\) the claim follows from \(\mathbf1\in E_6\). Otherwise \(E_7=\operatorname{Ann}L_4\) gives \(e_p\in E_7\). Its scalar model has zero origin read and five ordinary moments, hence belongs to the two-dimensional **true** grade-seven alias space of the terminal-alias lemma. Subtract that scalar realization to get \(e_p\in F_7\). The forbidden row \(r\) would now give the strict deletion above with \(d=7\), contradicting the real width-18 floor. The conclusion uses the actual pure axis, not merely a moment-zero numerical column assigned a grade.

For the one-escape late localized form \(W=hP_3(C)+\mathbb R\sigma,\ L_4=hP_2(C)\), let \(p\) be latest actual \(\sigma\)-support. Then \((b_p,h_p)\ne(0,0)\), by choosing the actual row \(r=\sigma/\sigma_p\). More generally the same test applies to any earlier candidate \(p\) where a row \(\sigma+hQ(C)\) has support through \(p\) and reads \(p\) nontrivially. This removes the raw/h-silent late phase, but leaves raw \(h\)-active and living latest-support cases. No projection into the rank-fifteen argument is used.


## Two clock escapes: the exact sixth bank and its local fibres

Keep real strict width-19 ordinary ERK12 with \(bA=bY\), \(Y=I-C\), \(\beta=bY\), \(h=2\beta A-\beta Y\), and the whole \(F_5\) raw of rank five, with \(V=F_5+CF_5\) of rank six in \(F_6\) of rank seven. The actual \(L_2,L_3,L_4\) are \(hP_0,hP_1,hP_2\), and \(W=L_5=hP_3+\mathbb R s_0=\operatorname{Ann}E_6\) has rank five and \(\dim(W+WY)=7\). This is the **two-escape** sixth bank; no particular forward flag is needed here or in the next five-label count. The original four-core consumers below retain \(F_5=U+\mathbb Rw\), invariant \(U\) of rank four and their stated chronological hypotheses.

The literal terminal \(T=e_{19}\) lives at clock one by the real width-18 floor and alignment. Every true backward seed and mark kills it since \(AT=YT=0\). Thus \(T\in E_6\). Its anchor and six ordinary moments give the [unique scalar model](erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) \(42b_{19}F(X)\), \(F(X)=XD_5(X)\), \(D_5=132X^5-330X^4+300X^3-120X^2+20X-1\): \(bC^jT=b_{19}\) and \(\int_0^1 42X^{j+1}D_5(X)\,dX=1\) for \(0\le j\le5\). The degree is exactly six, so \(T\notin E_5\). Both \(W+WY\) and \(L_6\) kill \(E_5+\mathbb RT\), by \(YE_5\subset E_6\), the true \(6+5=11\) pairing, and terminal inertness. This annihilator has rank \(19-(11+1)=7\), proving
\[
 L_6=W+WY=\operatorname{Ann}(E_5+\mathbb RT),\qquad
 \{z\in E_6:Yz\in E_6\}=(W+WY)^\perp=E_5+\mathbb RT .
\]
In particular the pure clock preimage \(\{z\in F_6:Yz\in F_6\}\) is \(F_5\), since \(F_6\cap(E_5+\mathbb RT)=F_5\) by true scalar separation. An origin-anchored local \(z\in E_6\) at forward clock \(x\ne1\) is in \(F_5\) unless \(x\) is a proper \(D_5\)-root: write \(z=z_5+\lambda T\); applying \(C-x\) gives the exact model identity \((X-x)P=-42\lambda(1-x)b_{19}F\), where \(P\) models \(z_5\). At \(x=0\) use \(P(0)=0\) and \(D_5(0)\ne0\). At unit the identity gives \(z\in F_5+\mathbb RT\).

There are at least five distinct labels with an individual nonzero \(h\)-read. Three would make \(L_4\) invariant, contrary to the [actual lagged gain at grade four](erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality); four would give an invariant \(hP_3\subset W\) of rank four, leaving only one escape. The clock preimages \(W_j=\{r:rY^i\in W,\ 0\le i\le j\}\) satisfy \(W_1=hP_2=L_4\): the map \(W\to(W+WY)/W\), \(r\mapsto rY+W\), has rank two and kills \(hP_2\). Then \(W_2=hP_1,\ W_3=hP_0,\ W_4=0\) by interpolation on at least five active labels. In particular \(W\) has no nonzero local row, and \(E_7=E_6+YE_6=\operatorname{Ann}L_4\) by the genuine seventh inclusion and cap.

Choose a true \(F_6\) spill \(\eta\notin V\). On a single reflected clock \(x\), \(P_6(c)+V\) has exactly the local reads of \(E_5\): scalar polynomials reduce to constants, and marking \(F_5\) just scales its local reads. Thus \(E_6|_x=(E_5+\mathbb RT)|_x+\mathbb R\eta|_x\). Since \(W\) has no local row, the local \(L_6\) space at \(x\) is at most a line; normalize any such row \(r_x\) by \(r_x\eta=1\). If there are \(k\) such clocks, their span \(K_6\) has
\[
                 \dim(K_6\cap W_j)=\max(k-j-1,0).
\]
Indeed each mark of \(\sum_x a_xr_x\) kills \(P_6(c)+V\) separately, so membership in \(W_j\) is exactly \(\sum_x a_xx^i=0\) for \(0\le i\le j\). Thus \(k\le5\); if \(k\ge3\), a nonzero row of \(K_6\cap W_{k-2}\) has \(h\)-multiplier of degree at most \(5-k\) and is zero on all active labels outside those \(k\) clocks. Hence there are exactly five active labels. Conversely at five labels \(hP_4\subset L_6\) contains all five local \(h\)-rows by Lagrange interpolation. At six or more labels **\(k\le2\)**.

Put \(\tau=F(c)-T/(42b_{19})\). Any local line \(r_x\) kills \(\tau\) (scalar evaluations and \(T\)) and \(V\) (locality and \(F_5\)), but not \(\eta\). Thus a nonzero local line implies \(\tau\in V\). In the original four-core case this gives \(F(c)=T/(42b_{19})+u+wQ_1(c)\), \(u\in U,\deg Q_1\le1\). In particular a nonraw \(\tau\) makes \(K_6=0\). The contrast between two same-clock preterminal living sites, or between a living zero and literal origin even if the latter is raw, belongs to \(K_6\): \(F_5\) vanishes on these reads and \(T\) is later. If \(F_6\) is wholly raw, such a contrast would already be in \(W\). If \(\tau\) is wholly raw, ordinary quadrature has the seven effective Lobatto labels and sole living unit \(19\) with weight \(1/42\). Each label is detected by the nonnegative polynomial \(X(1-X)(D_5/(X-r))^2\) at a proper root or an endpoint test \((1-X)D_5^2,XD_5^2\). Hence the physical living count is at most \(7+k-\mathbf1_{\{b_1=0\}}\); all raw \(\tau\) cases are not thereby excluded.

**Original inlet.** The [one-spill suffix theorem](erk12-nineteen-five-pure-localized-spill/README.md#5-a-physical-prefix-sees-every-pure-in-the-aligned-genuine-spill-case) gives \(\beta_{18}\ne0\) and right \(W\)-pivots at 15–18, since \(W\) has ranks \(1,2,3,4\) on the corresponding suffixes including invisible \(T\). A clock-local \(v\) starting at any such pivot \(p\) with \(hv=\beta v=0\) is impossible: \(L_4v=0\) gives \(v\in E_7\); choose \(r\in W\) supported through \(p\) with \(rv=1\) and apply the [paid refund](../PROOF-CORE.md#refund-a-strict-unit-column-by-paid-contexts) at \(j=5,k=3\). The edit is strict because \(Av\) starts after \(p\).

Scan 17 then 16. A silent \(h\)-read or an active repeat with a later nonterminal site gives a local \(h\)-neutral \(v\) starting there. The true \(hAv=hYAv=0\) clears its taps into the later distinct active sites, and \(\beta_{19}=0\) then gives \(\beta Av=0\). The identity defining \(h\) forces \(\beta v=0\) (automatic at unit), the forbidden refund. Thus 16–18 are distinct and active. If 15 adds a fourth distinct active clock, the [three-cost weighted veto](erk12-nineteen-five-pure-distinct-active-exit/README.md#1-the-weighted-three-cost-obstruction) applies on \(\beta\), omitting inert weighted terminal 19. Otherwise there is a local \(h\)-neutral \(v\) at 15, with \(\beta v\ne0\) by the refund. The genuine [inlet moment calculation](#exact-physical-inlet-at-15) uses only these \(hP_j\) rooms at this step: the two primitive ratios give \(Y_{15}=Y_{16}=a\ne0\), \(A_{16,15}\ne0\), and \(Dv=0\) for \(D=AY-YA-A^2\). At least one member lives. If \(\tau\) is nonraw the pair is exactly mixed, and its living clock cannot be numerical zero because that would repeat literal origin. Thus the nonraw case requires a nonendpoint pole, with no ordering assumption on its clock.

Finally, write \(W=hP_3+\mathbb Rs\), so \(sv\ne0\) by the pivot at 15. A local \(\ell_x=hP+sQ\in L_6\) at \(x\ne a\) has \(Q(a)=0\) by its read on \(v\) and \(P(a)=0\) by physical 16. Thus \(\ell_x=(Y-a)r\), \(r\in W\) supported on exactly \(a,x\). Then \((Y-x)r\in L_6\) supplies a second local line at \(a\). At six or more active labels these are the only two, and \(r\notin hP_3\), giving a genuine two-clock accessory. If there is just one local line it must be at \(a\). Whenever a local line exists, \(L_6+L_6Y\) has rank eight: \((Y-x)\ell_x=0\) is a nontrivial dependence among the nominal \(hP_5,sP_2\) generators, and rank seven would make \(E_5+\mathbb RT\) invariant, contradicting \(YF_5\not\subset F_5\) by the pure clock preimage. These statements do not require \(\tau\) to be nonraw.

## Exactly five active second-adjoint labels: a tight raw-head count

Keep the actual wholly raw rank-six clock spread above with five individually active \(h\)-labels, not necessarily a four-core flag. The five \(h_x\) are genuine local \(L_6\)-rows by Lagrange interpolation, so \(\tau\in V\) is raw and the ordinary rule has the seven effective Lobatto labels.

Let \(B_i=\{v:C^jv\in F_5,\ 0\le j\le i\}\). The drop to \(B_{i+1}\) is at most one by \(C^{i+1}B_i\subset V\). The first equality makes \(B_i\) invariant; denote this core by \(U\). For \(d=5-\dim U\), take \(w\in B_{d-1}\setminus U\). Then \(F_5=U+\langle w,Cw,\ldots,C^{d-1}w\rangle\): a highest-power dependence modulo \(U\), marked to power \(d\), would give \(C^dw\in F_5\). But \(C^dw\notin F_5\) and is **genuine \(F_6\)**, since \(C^{d-1}w\in F_5\).

Write \(\mathcal R\) for anchored raw axes (exclude literal origin), \(g=19-\ell-\varepsilon\) for their number, \(\ell\) for physical living sites, and \(\varepsilon=\mathbf1_{\{b_1=0\}}\). Count \(r\) labels with \(h_x|_{\mathcal R}\ne0\). Each clock component \(w^x\) is \(h_x\)-neutral. If every \(\delta_x=s_0w^x\) vanished, each \(w^x\) would kill \(W+WY\) by locality; its six distinct preterminal effective living zeros and terminal zero would remove its scalar and terminal parts in \(E_5+\mathbb RT\). Thus it would be local pure fifth and in \(U\), a contradiction. The \(d+1\) genuine marks \(s_0C^jw=0\) through \(j=d\) give \(N=\#\{x:\delta_x\ne0\}\ge d+2\). On each anchored raw quotient fibre modulo \(U_x\), a nonzero \(h_x\)-read costs one dimension and a nonzero \(\delta_x\) costs another: it is witnessed by a nonzero class in the kernel of that \(h_x\)-read. Both rows kill \(U_x\) by invariance.

Every missing anchored \(h\)-label uses at least two nonanchored preterminal sites, since its local row kills the constant and \(T\). These distinct fibres spend separate surplus sites over the seven effective living labels; an ineffective fibre would spend at least two. Hence \(5-r\le\ell+\varepsilon-7\), and
\[
          r+d+2\ \le\ r+N\ \le\ g-(5-d)
          =14+d-\ell-\varepsilon\ \le\ r+d+2 .
\]
Equality is fibrewise: \(g=7+r,\ N=d+2\), and \(w\) modulo \(U\) has exactly those \(d+2\) head labels (each other quotient fibre is zero or detected by \(h_x\)). Thus \(U+wP_{d+1}(C)\) is invariant of rank seven. On \(\mathcal R\) the true row rank is \(\min(r,4)+1\), as the \(h\)-marks have that Vandermonde rank and \(\delta_x\) witnesses the independent accessory. An anchored raw \(E_6\)-column is pure: its six ordinary moments kill the degree-six model up to the shifted Legendre polynomial, and its origin anchor kills that multiple. Therefore \(\dim(F_6\cap\mathcal R)=6+\max(r-4,0)\), so \(F_6\) is wholly raw exactly when \(r=5\). In the original four-core case this gives the same three head labels and invariant \(U+wP_2\).

At the actual numerical-zero inlet one of physical 15/16 lives at zero and repeats literal origin, whether or not origin lives. There cannot be two living members: that would give two independent contrasts on one clock. The actual raw member is \(h\)-active by the right-pivot refund. But equality above makes each repeated nonanchored fibre one of the missing anchored \(h\)-labels. The raw late member is anchored at this very label, a contradiction. This five-label exclusion only needs the true rank-six spread, not the length-two flag; the remaining five-label pole is proper.

## A proper inlet with no local line forces a sixth terminal spill

Keep the [actual two-escape bank and original right pivots](#two-clock-escapes-the-exact-sixth-bank-and-its-local-fibres), the whole \(F_5\) raw with rank-six spread \(V=F_5+CF_5\), and the proper physical 15/16 inlet at forward \(\alpha=1-a\notin\{0,1\}\). Suppose there is no local \(L_6\) line at this pole. Then the actual terminal pure satisfies \(\tau\notin V\), hence \(F_6=V+\mathbb R\tau\). Neither raw nor nonraw \(\tau\) is asserted.

The literal terminal is inert and in \(E_6=W^\perp\), with the model \(42b_{19}F_0\) above, \(F_0=XD_5\). At the pole the actual \(E_5+\mathbb RT\) restriction fills its fibre because there is no local annihilating row. There is exactly one living member of that fibre: the inlet's \(\beta v_0\ne0\) gives one, and two preterminal living reads would give a local contrast. The raw member \(r\) of 15/16 is \(h\)-active, directly for raw16 and by \(hv_0=0,\ h_{16}\ne0,\ \beta v_0\ne0\) for raw15. Since \(T\) misses this fibre and the living coordinate detects the scalar constant, the full raw restriction comes from \(F_5\). Use the preceding rank-six chain \(F_5=U+wP_{d-1}(C)\). Its raw fibre is \(U_\alpha+\mathbb R w^\alpha\), with one-dimensional quotient by \(U_\alpha\) represented by the actual \(e_r\), since the local \(h\)-read kills \(U_\alpha\) but reads \(e_r\).

If \(\tau=u+Q(C)w\in V\), \(\deg Q\le d\), it is wholly raw. The living read gives the simple proper root \(F_0(\alpha)=0\). Thus \(\tau^\alpha=0\) on the whole fibre, giving \(Q(\alpha)=0,\ u^\alpha=0\) since \(w^\alpha\notin U_\alpha\). Let \(u'=\sum_{x\ne\alpha}u^x/(x-\alpha)\), a true element of the clock-invariant pure \(U\). Then
\[
 z=\left(\frac{F_0(X)}{X-\alpha}\right)(C)\mathbf1
    -\frac{T}{42b_{19}(1-\alpha)}-u'
    -\left(\frac{Q(X)}{X-\alpha}\right)(C)w
       \in E_5+\mathbb RT .
\]
The scalar has degree five and the head polynomial has degree at most \(d-1\). The original equality gives \((C-\alpha)z=0\), and its living read is \(F_0'(\alpha)\ne0\). Subtract a true \(U_\alpha\) element to leave its raw part a multiple of \(e_r\), even if the fibre has earlier raw sites. This nonzero column on literal 15/16 kills \(W\), in particular \(h\). Hence it is a multiple of \(v_0\), since \(h_{16}\ne0\). The original right \(W\)-pivot reads \(v_0\) nontrivially through 15, a contradiction.

## Proper nonlocal terminal spill: an early living read is necessary

Keep the [proper terminal-spill inlet](#a-proper-inlet-with-no-local-line-forces-a-sixth-terminal-spill), no local \(L_6\) line at any clock, the wholly raw length-two flag \(F_5=U+wP_1(C)\) with rank-three invariant \(U\), nine physical living sites and living literal origin. A nonorigin living read must occur among the first four retained nonorigin stages.

**Recover the physical axes.** The [relative quartic-rank argument](#the-length-two-three-core-is-detected-through-physical-9) (its two strict primitive residuals and low-grade flags) needs only the length-two flag, two distinct nonzero seeded clocks, and no duplicate padded rows to give \(F_4=U+\mathbb Rw\). Here the living reads supply the seeded clocks; repeated preterminal living clocks would give a local \(L_6\) contrast.

For each true clock component \(u^x\in U\), the paid \(h\odot u^x\in L_6\) (absolute \(2+4+5=11\)) is local, so zero. Hence \(h\odot U=0\) pointwise. At the mixed inlet the full \(E_5+\mathbb RT\) fibre and sole living read make the raw quotient by \(U_\alpha\) one-dimensional, represented by the actual active raw member; \(h w^\alpha\ne0\). Six true \(hC^j w=0\), \(0\le j\le5\), require at least seven nonzero head pools by Vandermonde. There are ten actual raw coordinates. Since \(h\odot U=0\) and \(\dim U=3\), there are at most seven active raw coordinates. Thus exactly seven survive at distinct numerical labels and have \(w_i\ne0\), and \(U\) consists of the other three literal raw axes. The prefix lemma below applies to these actual axes and head reads.

**Actual prefix lemma.** In the actual real strict stage order, let \(U\subset F_4\) consist of literal pure axes, let \(w\in F_4\) be a true pure fourth column, and let the actual \(F_5=U+wP_1(C)\). Keep the literal origin, at which \(w=0\). The first four retained nonorigin stages (those outside the \(U\)-axes) cannot have four distinct numerical clocks and nonzero \(w\) at each. This uses only true fourth inputs and their fifth primitive defects.

Before the fit, account for a possible numerical-zero read among the first three. If it occurs, the other two have distinct nonzero clocks \(x_1,x_2\). For the two genuine fourth scalar inputs \(X^j(X-x_1)(X-x_2)\), \(j=1,2\), use literal \(U\)-corrections to clear the interspersed axes. Those inputs vanish before each of the first three retained reads. Their genuine fifth primitive defects yield affine fits of the primitive value divided by the nonzero \(w\) at all three reads. The two rows of primitive values at \(x_1,x_2\) have determinant \(x_1^3x_2^3(x_1-x_2)^3/120\) up to orientation. The two affine fits are therefore independent; they cannot both vanish at numerical zero. Thus the first three retained nonorigin clocks are nonzero.

Normalize by the first clock \(\rho\ne0\) to abscissas \(1,r,s,d\), and scale \(w\) to read one at the first site. In this variable \(Jq(X)=\int_0^X q\), and a real input of scalar model \(q(X)\) advances to scalar model \(\rho Jq(X)\). The common nonzero \(\rho\) can be divided out of the actual defects, without asserting order in a projected or rescaled tableau. Write \(w(x)\) for the literal head read at each of these distinct clocks.

On \(1,r,s\) the true primitive fits just used, now with \(G_j=J[X^j(X-1)(X-r)]\), \(j=1,2\), give the cross product
\[
 \frac1{120}(-r^3s^2(r-s)^2H,\ s^2(s-1)^2K,\ -r^3(r-1)^3),\quad
 H=2rs-3r-4s+5,\quad K=5r^2-4rs-3r+2s .
\]
This is proportional to the null row \((1/[w(x)\Phi'(x)])_{x=1,r,s}\), \(\Phi=(X-1)(X-r)(X-s)\); it kills both \((w(x))_x\) and \((xw(x))_x\) by Lagrange interpolation. All three entries are nonzero, so \(H,K\ne0\) and
\[
 w(r)=-\frac{r^3(r-s)H}{(s-1)K},\qquad w(s)=-\frac{s^2(r-s)H}{(r-1)^2}.
\]
Let \(p\) be the unique degree-at-most-two interpolant of these first three head reads, not a hypothesis on later head values.

Put \(m=rs\), \(f=J[X\Phi]\) and \(g=J[p(0)\Phi+mp]\). The true fourth input with model \(X\Phi\) vanishes at the origin and the first three heads; its degree is exactly four. For \(g\) use the genuine fourth input
\[
     (p(0)\Phi+mp)(C/\rho)\mathbf1-mw+u,\qquad u\in U .
\]
Its model is zero at the literal origin since \(\Phi(0)=-m\), and the first three head reads cancel by definition of \(p\). In both inputs choose the literal \(U\)-correction to clear all intervening axes. Strictness makes both advances zero through the fourth retained read. Their actual \(F_5\) remainders divided by the nonzero head give affine functions \(\ell_f,\ell_g\) with \(f(x)=w(x)\ell_f(x)\), \(g(x)=w(x)\ell_g(x)\) on \(1,r,s,d\). In particular for \(h=f,g\),
\[
 \ell_h(X)=h(1)+(X-1)\frac{h(r)/w(r)-h(1)}{r-1}.
\]
This compensation needs no global polynomial for \(w\) and makes no case split according to its extension at zero.

The exact first-three equation is
\[
 g(s)-w(s)\ell_g(s)=
 \frac{2rs^3(r-s)^2(s-1)}{(r-1)^2K}
       \bigl[s\Delta+r^2+r\bigr],\qquad \Delta=r^2-4r+1 .
\]
All prefactors are nonzero. If \(\Delta=0\), the bracket would force \(r=0\) or \(-1\), neither a root of \(\Delta\). Thus \(s=-r(r+1)/\Delta\), and distinct nonzero \(1,r,s\) exclude \(r=2,1/2,-1\) (giving \(s=r,1,0\), respectively). The exact two-fit determinant is now
\[
 f\ell_g-g\ell_f=-\frac{r^2(r+1)}{10(r-2)(2r-1)}\,X^2\Phi(X)(X-s),
 \qquad
 \ell_g(0)=\frac{r^3(r+1)^2(r^2-r+1)}{4(r-2)(2r-1)\Delta^2}\ne0.
\]
All denominators were guarded, and \(r^2-r+1>0\) over the reals. The determinant vanishes at the fourth head \(d\). As \(d\notin\{1,r,s\}\), we get \(d=0\), but \(g(0)=w(d)\ell_g(0)\ne0\) contradicts the zero anchor of \(g\). The [shared SymPy replay](erk12-seventh-phase-six-label-lobatto.py) with `--proper-nonlocal-four-early-heads` checks these identities directly over \(\mathbb Q\).

The historical [five-head low-degree check](https://github.com/dzhang314/RKResearch/blob/ca77ce14cbb716e9f540e5258259f2363584521f/ai-generated/research/erk12-seventh-phase-six-label-lobatto.py#L2237) is superseded in this high-census phase. No lower living census, raw literal origin or other forward flag is excluded.


## Proper nonlocal terminal spill: earning the first-living prefix

Keep the actual high-census proper nonlocal phase above: real strict width nineteen and ordinary order twelve, alignment, the wholly raw length-two \(F_5\), the original proper mixed inlet, no local \(L_6\) line, and nine physical living sites including literal origin and terminal. The preceding rank argument gives three literal raw core axes \(U\) and seven distinct retained active raw heads. The following chooses the actual prefix; it does not exclude later raw9/raw10 cases.

**Locate the first living row.** A core axis \(e_p\) later than the second active raw head has \(Ae_p\in F_5\) and both earlier distinct nonzero head reads zero. Its affine head term is therefore zero. All such late axes form an actual raw \(A\)-invariant block, since each advance is in \(U\) and strictly later than its source. Deleting the block leaves a strict tableau and preserves every original retained rooted profile: the coordinate restriction intertwines \(A\), the unit input and coordinatewise products and removes only zero weights. The real order-twelve width-eighteen floor forbids any such axis.

At the first nonorigin living row the actual scalar polynomial integration is exact through degree four by wholly raw \(F_5\), and the core taps are zero because their actual advances are fifth pure. If there were at most one earlier retained raw head, the squared hull of its at most two donor labels (including literal origin) would give zero but have nonzero integral to the nonzero living clock. Hence at least two retained raw heads precede the first living row. All three literal axes occur before the second head, and the preceding actual four-head veto permits at most three. Thus the first nonorigin living stage is physical 7 or 8. The two-head obstruction below covers physical 7.

**Earn the measured physical-8 Lobatto prefix.** In the three-head case use the preceding two true fourth inputs, normalized at the first raw clock \(\rho\), with earlier labels \(1,r,s\), initial interpolant \(p\), and \(s=-r(r+1)/\Delta\). Their input reads are zero before living8, so their actual primitives \(f,g\) must both vanish there by wholly raw \(F_5\). The same determinant therefore permits only normalized \(0,1,r,s\) at this first living read, and 0 is a forbidden living repeat of the origin. At 1 and \(r\), the guarded primitive numerator pairs are
\[
 (5r^3-6r^2+4r-1,\ r^3-14r^2+8r-1),\quad
 (r^3-4r^2+6r-5,\ r^3-8r^2+14r-1).
\]
The exact resultants \(-128,128\) exclude both. Hence the row reads \(s\), the same numerical clock as raw7. The numerator of \(f(s)\) is proportional, by nonzero known factors, to \((r^2-3r+1)(5r^2-14r+5)\); the latter also occurs in the actual \(p(s)=w(s)\ne0\) with nonzero outside factors. Thus \(r^2-3r+1=0\), and \(s=1+r\).

In the scale \(z=c_8=\rho s\), the actual raw labels are \(x=1/s,y=r/s,1\), with \(x+y=1,xy=1/5\) and actual head readings proportional to \(x,-y,5(y-x)\). The actual scalar taps at physical8 on \(0,x,y,1\) must be \(z(1,5,5,1)/12\) by the degree-three cardinals. They integrate through degree five and kill both \(w,Cw\) under \(A\) at that living read. The literal core advances there are zero. Thus \(A E_5\) has its exact scalar reads there, and the other positive-grade product generators of sixth grade do too because the earlier pure spaces are wholly raw. So the actual living8 read annihilates \(F_6\). Its true \(\tau\)-read is \(F_0(z)\), hence \(z\) is a proper \(D_5\)-root. This earns the precise measured three-head prefix of the later sections. The [same early-head replay](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-three-head-debut` verifies the endpoint exclusions, normalization and row moments; the preceding four-head selector is unchanged.

## Proper nonlocal terminal spill: the two-head first living row is impossible

Keep the preceding high-census real strict phase with its actual literal core axes and distinct retained raw head labels. Suppose exactly two retained raw heads precede the first nonorigin living row \(j\). Write \(z=c_j\ne0\) (the no-local test forbids a living zero peer), and use clocks normalized by \(z\). At \(j\), the genuine fifth defect of \(Aq(C/z)\mathbf1\) vanishes for every \(\deg q\le4\), and every core-axis tap is zero since \(Ae_p\in F_5\) is raw. The only donors are literal origin and the two earlier raw heads. A squared hull of degree at most four rules out at most two distinct donor clocks by its nonzero integral. Testing the hull \(X(X-x)(X-y)\) and its first mark therefore gives \(x+y=6/5,\ xy=3/10\) for the two raw labels; neither is 0 or 1. Each raw tap divided by \(z\) is positive by the square of its quadratic cardinal. As \(Aw\) vanishes at \(j\), the actual heads \(w_x,w_y\) have opposite signs.

Put \(B=X^2(X-1)^2\). Both derivatives \(B'\), \((XB)'\) have degree at most four, vanish at 0 and 1, and integrate to zero at 1. For either derivative \(q\), the actual row at \(j\) gives a zero weighted sum of its two raw values, so that pair is a scalar multiple of \((w_x,w_y)\). Subtract this multiple of \(w\) and clear the literal \(U\)-axes. The resulting two actual \(E_4\) columns vanish up to the next retained read \(k\) (not including \(k\)), so strictness makes their advances zero through \(k\). Subtract their scalar primitive models \(zB,zXB\) from the advances to obtain true \(F_5\) defects, and divide by the nonzero clock scale.

If \(k\) lives, wholly raw \(F_5\) gives \(B(c_k/z)=0\), a forbidden peer of the living origin or \(j\). If \(k\) is raw, these fifth defects give affines \(L,M\) with \(B(t)=w_t L(t)\), \(tB(t)=w_t M(t)\) at \(t=x,y,c_k/z\). Since \(B(x),B(y)>0\) and the heads have opposite signs, \(L'\ne0\). The two earlier reads give \(M-XL=-L'(X-x)(X-y)\). Its zero at the new nonzero head contradicts the distinct retained raw labels. This leaves the three-head first-living case open and gives no unrestricted stage-count conclusion.


## Proper nonlocal terminal spill: two raw taps after living 9 are impossible

**Scope.** Keep the preceding exact real nonlocal nine-living/living-origin phase. Use the **measured three-head Lobatto prefix**: first nonorigin living at physical 8, at a proper root \(z=c_8\) of \(D_5\); the earlier raw heads (the last at 7) have normalized clocks \(x,y,1\), \(x+y=1,\ xy=1/5\), and head reads \(x,-y,5(y-x)\) after rescaling. The three literal core axes are earlier. We exclude living physical 9 with **both 11 and 12 raw**, for every such \(z\). The initial prefix and the other tap inventories are not conclusions of this section.

**Earn the forward cuts.** In this paragraph \(X=C/z\), \(J\) is integration from zero in the normalized variable, \(\delta=y-x,\ h_*=1/2,\ B=X^2(X-1)^2,\ F=F_0(zX)\). Actual scalar advances are \(zJ\). The genuine fourth input with model \(q_f=X(X-1)(X^2-X+1/5)\), cleared on the literal core, vanishes through 8. Its primitive \(f=B(2X-1)/10\) thus vanishes at living9; forbidden living peers at 0 and 1 give the normalized clock \(h_*\). Its true fifth defect has affine head \(\ell_f=\delta(X-1)/50\), determined at the two earlier raw reads. A second cleared fourth input \(v_g\), of model \(X(10X^2-12X+3)/\delta\) minus the true head \(w\) and a core correction, vanishes through 7 and reads \(1/\delta\) at 8. At living9 its scalar primitive reads \(1/(32\delta)\), hence \(A_{9,8}=z/32\). For the physical forward \(D=AC-CA+A^2\), both \(Dv_f,Dv_g\in F_6\) vanish through 8; \(Dv_f\) vanishes also through 9 and \((Dv_g)_9=(z-z/2)A_{9,8}/\delta\ne0\). The true \(F_6\) kernel through 8 is at most a line because \(U+wP_2(C)\) is detected by the literal axes and three raw heads. Thus \(Dv_f=0\) actually.

The true fifth scalar input \(q_5=X(X-1)(X-h_*)(X^2-X+1/5)\), corrected on \(U\), vanishes through 9. Its genuine sixth defect after division by \(z\) has \(\tau\)-coefficient \(k=1/[1920F(h_*)]\), paid by living9; \(Jq_5=B(10X^2-10X+3)/60\). The residual head quadratic \(T_2\) interpolates \((Jq_5-kF)/w\) at the three earlier raws. If 10 lives, \(Dv_f=0\) forces \(A_{10,9}=0\) by distinctness and \(v_{f,9}\ne0\), so \(f\) would give a forbidden repeat of 0, 1 or \(h_*\). If raw10 repeats \(h_*\), its nonzero head would require \(T_2(h_*)=0\), whereas the two earlier Lobatto heads give \(T_2(h_*)=-5k[F(x)-F(y)]/4\ne0\). The shared replay verifies this guard for every \(z\). Thus \(A_{10,9}=0\), and the paid fifth fit gives \(w_{10}=W_*(d_0)\) at its normalized clock \(d_0\), where \(W_*=(10/\delta)X^2(X-1)(X-h_*)\). Put \(\bar F+b_*(X-h_*)=\operatorname{rem}_{5X^2-5X+1} F\), and
\[
 Q_*=(500\bar F-320F(h_*))(X-h_*)^2+25b_*(X-h_*)+16F(h_*).
\]
The exact raw10 fit \(Jq_5-kF=W_*T_2\) reduces to \(B Q_*-F=0\). The replay factors this as \(X(X-1)(X-h_*)(5X^2-5X+1)[U(z)X+2z]\), \(U=-450z^4+780z^3-440z^2+88z-5\). The first five clocks are forbidden by the nonzero distinct head and the already earned half guard; thus \(d_0=-2z/U(z)\).

**Actual seventh detection and the earlier raw pair.** The entire \(F_7\) living trace is spanned by \(\tau,C\tau,JF_0(C)\). Here the six paid \(bC^j\tau=0\) moments force all seven living \(\tau\)-reads other than origin and 8 nonzero at distinct clocks: an additional zero or a repeated terminal unit leaves at most six pools, whose vanishing would require too many distinct proper \(D_5\)-roots. The actual pure alias \(JF_0(C)\) follows from \(AF_0(C)\mathbf1=A\tau\) and is nonzero at \(z\); the five paid seventh moments and the zero anchor bound this trace by three. Also the true \(E_7=E_6+CE_6=P_7(C)\mathbf1+U+wP_3(C)+\mathbb RT\), so a wholly raw seventh column is in \(U+wP_3(C)\) by its eight distinct preterminal living zeros and terminal zero.

The true fifth column \(v=5Av_f/z\), of scalar model \(X^2(X-1)^2(X-h_*)\), vanishes through 10. Its advance divided by \(z\) is \(-[H_6-wH_2]/6\) on the nonterminal retainers, with \(H_6=[X(1-X)]^3-F/[64F(h_*)]\) and \(H_2\) its quadratic head interpolant on \(x,y,1,d_0\), paid at living9. Hence at raw11, with clock \(r\), \(H_6(r)=w_rH_2(r)\). The replay verifies \(H_2(0)H_2(h_*)\ne0\), so neither is an alias. The polynomial \(H_6-W_*H_2\) is a nonzero multiple of the six-root hull of \(0,x,y,1,h_*,d_0\); thus \(w_r\ne W_*(r)\). Let \(S_3\) interpolate \((X-h_*)F/w\) on the four earlier raws. The true seventh column \((C/z-h_*I)\tau-S_3(C/z)w+u\), with its literal core correction, clears through10 and reads \(64F(h_*)(\delta/10)r(r-1)^2(w_r-W_*(r))\ne0\) at raw11. This follows from \(S_3+64F(h_*)(X-h_*)H_2=-64F(h_*)(\delta/10)X(X-1)^2\) by its four earlier raw values. The \(F_7\) kernel through10 is at most a line (two independent living reads and four distinct raw heads plus the core), so through11 detects \(F_7\). Therefore \(D(Av_f)=0\): it is true pure seventh and zero through11. Since \(Av_f\) starts nonzero at raw11 by \(w_r\ne W_*(r)\), distinct raw12 gives the literal \(A_{12,11}=0\).

Now both \(v\) and its true sixth mark \(Xv\) advance to zero at raw11/12. For \(p_2=X^3(X-1)^2(X-h_*)\), put \(N=Jp_2-\gamma JF-\lambda F\), with \(\gamma,\lambda\) set by the actual living8/9 reads of the seventh defect. Let \(R\) interpolate \(N/w\) at \(x,y,1,d_0\). Equality of the same trace coefficient at the two new raw reads requires equality of
\[
              \frac{N H_2-H_6 R}{(X-h_*)F H_2-H_6 S_3}.
\]
The nonzero denominator follows from the same paid seventh cut at each new raw; \(H_2\) has no common root with their allowed \(H_6\)-zeros. Exact cancellation gives a constant plus \(L/X+M/(X-1)\). In reflected clocks, the scaled quadratic \(K(X)=k_2X^2+k_1X+k_0\) of the actual raw pair satisfies
\[
 (L+M)k_0+(L+M-zL)k_1+(L+M-2zL+z^2L)k_2=0.                 \tag{1}
\]

**True weighted tail.** Switch to reflected clocks \(Y=I-C\). Both raw11/12 force all 13,14,17,18,19 living since the mixed inlet spends the only other raw. Set \(a=Y_{15}=Y_{16},u=Y_{17},t=Y_{18},c=Y_{14},d=Y_{13}\); the five distinct proper living suffix clocks are \(a,u,t,c,d\). Put \(s=1-z,e=1-z/2,D_*=D_5/(X-s)\). Normalize \(\sigma\) by subtracting \(hP_3\) to be raw-silent: the seven barycentric head pools and the three \(\sigma C^j w\) moments make the raw ratios cubic. The scalar moments then make \(\sigma\) barycentric on the eight preterminal living labels. The five paid \(\beta C^j\tau\) moments on the six nonzero preterminal pools give \(\beta D_*=\chi\sigma\) off earlier living origin/8, with \(\chi\ne0\).

The [original weighted calibration](https://github.com/dzhang314/RKResearch/blob/506de17a9e04f08a8de71b261048d97f28c8eecc/ai-generated/research/erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic), from the actual inlet moments, gives
\[
 V=(Y-a)[\beta(Y-a/2)+h(1-a/(2t))],\quad
 VA=\beta X(X-a)^2/4+h(Y-a)R_1,\quad
 VAA=\beta M_0+hR_3+\lambda\sigma,
 \qquad M_0=X^2(6X^2-15aX+10a^2)/120
\]
(with densities read at \(Y\)). In particular \(R_1(0)/R_1(a)=-ut/[(a-u)(a-t)]\), both nonzero. At fresh living14 strict \(VA=0\) gives \(h_{14},V_{14}\ne0\) (the calibrated quadratic \(4(X-a/2)R_1-X(X-a)(1-a/(2t))\) has roots \(u,t\) and nonzero at \(a\)). With \(\mathcal D=-D\), the actual inlet \(\mathcal D v_0=0,\ hv_0=0,\sigma v_0\ne0\) removes the accessory of \(V\mathcal D\in W\); four roots \(a,u,t,c\) give \(V\mathcal D=0\). Its distinct read at 13 gives \(A_{14,13}=0\). Thus \(VA\) vanishes at all five suffix living measures; \(VAA\) vanishes there and also at raw11/12 by \(A_{12,11}=0\). The active raw pole and raw taps give \(R_3=(X-a)K\). This is nonzero: otherwise \(M_0-M_0(a)D_*/D_*(a)\) vanishes on five distinct clocks but has degree four and nonzero value at zero.

It follows at these five suffix clocks that
\[
 B_5=4D_*(a)R_1M_0-4R_1M_0(a)D_*-D_*(a)X(X-a)^2K
\]
vanishes; its nonzero value at zero makes it a degree-five hull multiple. Its three ordinary moments against \(X(1-X)(X-s)(X-e)P_2\) vanish by the actual living rule. The term \(R_1D_*\) integrates to zero in all three tests by Jacobi orthogonality of \(D_5\) under \(X(1-X)\), since the remaining multiplier is \((X-e)R_1P_2\). Dividing by nonzero \(D_*(a)\) gives three homogeneous moment equations on \(R_1,K\). Together with (1) the exact four-by-five coefficient matrix has cofactor gcd one, so the actual pair is its single projective cofactor line. Form the quartic \(Q=B_5/(X-a)\) from that line, removing its guarded coefficient content \(a^2\); its four roots are the actual offpole suffix labels.

The inlet requires \(R_1(0)a^2-R_1(0)a(u+t)+(R_1(0)+R_1(a))ut=0\). Also \(VY\mathcal D\in L_6\) stops through12; its affine accessory and h-polynomial factor at \(a\) by the inlet and raw pole. On the four suffix lives the h-cubic after this division interpolates a multiple of \(T=\operatorname{rem}_Q[R_1D_*/(X(X-a))]\). On distinct raw11/12 the true two-tap identity is \(VY\mathcal D=(Y-c)(Y-d)VA\) at those reads, since \(A_{14,13}=A_{12,11}=0\). Thus \(\operatorname{rem}_K[(X-c)(X-d)R_1]\) and \(\operatorname{rem}_K T\) have determinant zero, allowing zero proportionality. This is the second actual pair condition, on the complementary pair \(c,d\).

**One shared exact replay.** For a quartet \(Q\) with leading \(q_4\), the intrinsic pair norm \(q_4^3\prod_{i<j}(A+B(r_i+r_j)+C r_i r_j)\) is an exact polynomial in its coefficients (71 terms). Apply it separately to the two true pair tests. At \(z=1/2\) use \(\mathbb Q\); at the other roots use the quartic field of \(D_5/(2X-1)\), Eisenstein after the shift by \(1/2\). The first norm has degree 72 in \(a\); exact division by the guarded factors \(a^6 R_1(0)^3R_1(a)^3\) leaves degree 27. At the split prime 113 this degree is preserved at all five possible \(z\)-residues, so an actual algebraic pole is integral at a place above 113. In that degree-27 quotient \(q_4\), the raw quadratic leading, \(Q(0)\) and \(Q(a)\) are all units. The second pair norm is a unit there: use \(T\) up to the guarded scale \(Q(0)Q(a)\) by multiplying \(R_1D_*\) by \((Q(X)-Q(0))/X\) and \((Q(X)-Q(a))/(X-a)\) before the remainder. The [shared exact mode](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-both-raw` checks these characteristic-zero and all five split-place assertions. Hence the measured living9/both-raw11/12 orientation is impossible. The mixed taps, raw9, and the unrestricted interval are not changed.


## Proper nonlocal terminal spill: mixed taps with distinct checkpoints

Keep the measured living9 phase of the preceding section, with its actual unique raw10 and the four earlier raw head reads. Suppose exactly one of 11/12 lives and that the 13/14 clocks are distinct. In this mixed inventory exactly one of 13,14,17 is raw; call its reflected clock \(q\). We treat first the **distinct 11/12** orientation.

**Paid mixed read.** The preceding seventh kernel column has living trace \((X-1/2)\tau\), nonzero at living11 if that read lives, and its same nonzero raw test applies if 11 is raw. Thus the actual prefix through 11 detects \(F_7\), so \(D(Av_f)=0\). The column \(Av_f\) itself starts nonzero at 11: on a raw, \(w\ne W_*\), and on a living read its scalar is a nonzero multiple of \(X^2(X-1)^2(X-1/2)\) by distinct living clocks. Distinct 11/12 therefore give the literal \(A_{12,11}=0\). For their normalized living clock \(l\) and raw clock \(r\), the true fifth probe gives \(l\) as a root of the cubic left by removing \(0,1,1/2\) from \(H_6\). The sixth mark of that probe has the same true seventh trace coefficient at both reads. On the raw side it is the preceding rational quadratic ratio \((A_2 r^2+B_2 r+C_2)/[r(r-1)]\); on the living side it is \(v_l=N(l)/[(l-1/2)F(l)]\), \(N=Jp_2-\gamma JF-\lambda F\), \(p_2=X^3(X-1)^2(X-1/2)\), where \(\gamma,\lambda\) are set by the actual living 8/9 reads. Unlike the raw ratio, the latter uses no head division. Thus \((A_2-v_l)r^2+(B_2+v_l)r+C_2=0\).

**Three smaller tail moments.** The same actual \(V,VA,VAA\) apply. Strictness gives \((VA)_{14}=0\). This cannot be a repeat of either offpole tail label at 17/18: the raw and living zero-\(VA\) ratios are incompatible by the nonzero living scalar density, and same-status repeats are forbidden. At the pole both statuses already occur. A living quiet offpole is impossible by the same density, and a retained raw head is active. For this fresh active 14 the calibrated \(D_2\) gives \(X V_{14}=-h_{14}D_2(X)\) at its clock; the protected unit and tail-root guards give \(V_{14}\ne0\). The inlet kills the accessory in \(V\mathcal D\in W\); its four distinct clock zeros at the pole and 14/17/18 give \(V\mathcal D=0\). Distinct 13/14 now give \(A_{14,13}=0\), and the same zero-read test makes their offpole labels distinct from the later tail. These cuts allow a suffix raw at reflected zero (physical 17). In particular the zero \(VA\)-read at \(q\) gives \(R_1=\rho(X-q)\), \(\rho\ne0\). The actual \(VAA\) reads at the raw pole, suffix raw and earlier reflected raw \(x=1-zr\) give \(R_3=k(X-a)(X-q)(X-x)\); the earlier row uses \(A_{12,11}=0\). Cancel \(X-q\) on the four distinct suffix living reads. The paid relation \(\beta D_*=\chi\sigma\) from the preceding six-pool test still applies: there are still six nonzero preterminal living pools, now including the early mixed living read. Eliminating the accessory at living pole \(a\), their hull is proportional to
\[
 4M_0-4M_0(a)D_*/D_*(a)-\mu X(X-a)(X-x).
\]
It is not the zero polynomial by its value at zero. With earlier reflected measures \(1,s,e,e_2=1-zl\), the three ordinary moments cancel the \(D_*\) term against \(X(1-X)(X-s)(X-e)(X-e_2)P_2\), again by Jacobi orthogonality; the residual multiplier is \((X-e)(X-e_2)P_2\) of degree four.

Write \(I_j\) for the moments of that density. Put \(A_j=(6I_{j+4}-15aI_{j+3}+10a^2I_{j+2})/30,\ B_j=I_{j+3}-aI_{j+2},\ C_j=I_{j+2}-aI_{j+1}\) for \(j=0,1,2\); here \(A_j,B_j,C_j\) are moment columns. The exact tail equations are \(A=\mu(B-xC)\). The determinant \(H=\det[A,B,C]\) has degree at most three in \(a\) because its two highest-degree columns are proportional. For each pair \(i<j\), let \(N_{ij}=A_iB_j-A_jB_i,\ D_{ij}=A_iC_j-A_jC_i\). The real relation \(xD_{ij}=N_{ij}\) gives the raw-ratio equation after homogenizing \(r=(D_{ij}-N_{ij})/(zD_{ij})\); explicitly substitute these numerator/denominator polynomials into the homogeneous quadratic. This remains necessary on \(D_{ij}=N_{ij}=0\), and does not divide the raw or reduce its coefficients.

The [shared exact mode](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-distinct-mixed` checks the legal split place 113. The paid cubic for \(l\) retains degree three, its genuine ratio denominators are units, and in each of its eight residue factor fields \(H\) retains degree three and has gcd one with the three homogenized equations. Thus \(z,l,a\) may be reduced at the place, and the distinct mixed/distinct-checkpoint inventory is impossible. No unrestricted interval change is claimed.


**Reverse equal mixed taps, still with distinct checkpoints.** If 11 is raw and 12 lives at the same normalized \(l\), do **not** use an \(A_{12,11}=0\) cut. For the actual fifth probe \(v\) with scalar \(X^2(X-1)^2(X-1/2)\), the only possible new donor at living12 is raw11, so \(A(Xv)_{12}=l(Av)_{12}\) and \((Av)_{12}/z=-H_6(l)/6\). Compare its seventh primitive with the paid raw11 ratio. In the preceding notation put \(L=X(X-1)\), let \(Q_{\rm raw}\) be the quadratic numerator of that ratio, and let \(R,S_3\) be the preceding four-raw interpolants, in the same common scale as \(H_2\). After the common scale the necessary polynomial in \(l\) is
\[
        [\,L(R+XH_2/6)-Q_{\rm raw}S_3\,]/H_2.
\]
This exact quotient is cubic: the explicit \(X-1\) factor divides, and the other factor of \(H_2\) divides by the cross-multiplied shared ratio (it is coprime to the removed raw hull). At the actual raw head \(H_2(l)\ne0\). The raw \(H_6/H_2\) fit gives its actual head value. The tail proof above still pays distinct 13/14 and the sole suffix raw \(q\), but now \(R_3=(X-a)(X-q)(kX+\ell)\): we do not use an early raw root. After cancelling \(X-q\) at the four living tail reads, the same three-moment determinant holds, with \(A=bB+cC\) instead of the earlier restricted combination. The checked unit first-two-row minor reconstructs the actual suffix quartic hull by substituting these two coefficients in the tail polynomial. No unknown retap or tableau coefficient is reduced.

Use one actual degree-eight relation. The clock preimage \(W_2=L_3=hP_1\) gives \(E_8=E_6+CE_6+C^2E_6=P_8(C)\mathbf1+U+wP_4(C)+\mathbb RT\) of rank 17. Its sole relation among the 18 displayed symbols has nonzero scalar part (a zero scalar would force the head polynomial zero on seven distinct retained raws). Its scalar is the eight-preterminal-living hull \(S\), known up to scale from the earlier living reads and the just-reconstructed quartet. The literal zero anchor is included; the terminal direction is separate. The true \(h\odot w\in L_6\), with raw-silent accessory, gives the degree-four head polynomial \(P\) on the raws. It is fixed by the five actual early reads, including the earlier equal tap with its paid head. On the raws the genuine relation therefore says \(S+QP=GR\), \(G\) the seven-head hull and \(R\) affine. The six known raw labels (five early and the mixed pole) form \(G_6\); the only unknown suffix raw contributes one factor to \(G\). Thus the coefficient columns of \(S,G_6,XG_6,X^2G_6\bmod P\) have determinant zero, eliminating that unknown label.

The [same exact provider](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-reverse-equal` checks the reverse cubic degree, all interpolation guards and both signed initial orders at 181. In all eleven factor fields per sign, the pole determinant retains degree three and is coprime both to the reconstruction minor and to the actual \(E_8\) determinant. This also excludes raw11 followed by same-clock living12 **when 13/14 are distinct**. These sections do not cover equal checkpoints or the other equal orientation.

## Proper nonlocal terminal spill: the remaining mixed taps after living 9

Keep real strict width nineteen, ordinary order twelve and alignment \(bA=b(I-C)\), nine physical living sites including literal origin and terminal, a proper mixed inlet at physical 15/16, no local \(L_6\) line, true sixth terminal spill, and the wholly raw length-two \(F_5=U+wP_1(C)\) with three literal core axes. Use the same measured three-head Lobatto prefix: first nonorigin living site is physical 8 at a proper \(D_5\)-root \(z\), preceded by its three actual raw Lobatto heads, and physical 9 also lives. The preceding cuts then give its half clock and the unique offhalf raw10. First take exactly one living read among physical 11/12. The true fifth \(v=5Av_f/z\) clears through 10 and the seventh detection gives \(Dv=0\) in either status at physical 11. Thus distinct early clocks give \(A_{12,11}=0\), but no such inference will be made on an equal pair.

**The other equal early order.** Suppose living11 and raw12 share normalized \(l\). The true clear of \(v\) gives \(H_6(l)=0\), so \(l\) is a root of the paid cubic. At raw12 there is only one possible donor to \(Av\) or \(A(Xv)\), the actual living11 read at \(l\); their values are therefore in ratio \(1:l\), without assuming any retap size. The true sixth formula gives \((Av)_{12}/z=w_{12}H_2(l)/6\). The seventh coefficient \(\beta_2=N(l)/[(l-1/2)F(l)]\) is paid at living11, so the marked advance at raw12 is \(w_{12}[-R(l)+\beta_2 S_3(l)]\) after division by \(z\). Cancel the nonzero raw head. The actual necessary condition is
\[
        lH_2(l)/6+R(l)-\beta_2S_3(l)=0 .
\]
The same common scale \(\delta/10\) on \(H_2,R,S_3\) makes all coefficients rational in \(z\). The shared exact check gives resultant residues \(36,2,4,2,90\) with the degree-three cubic at 113, using its genuine unit denominators. This veto does not require distinct checkpoints.

**Equal 13/14.** The census leaves exactly one raw among 13,14,17, so repeating 13/14 must be mixed and 17 lives. Let \(q_f=c_{13}=c_{14}\) and \(a_f=c_{15}=c_{16}\) be the two forward clocks and \(u_f=c_{17},t_f=c_{18}\). All four are distinct, since each has an actual living read. After 14 there are four distinct living reads (one pole member and 17,18,19) and only one raw, the \(h\)-active pole member.

* If 11/12 are distinct, \(Av\in E_6\) clears through 12 by the actual \(A_{12,11}=0\). The four genuine \(hP_3(C)\) equations isolate its possible pools at \(q_f,a_f,u_f,t_f\) (\(h_{19}=0\)); the original \(h_{17},h_{18}\ne0\) imply \((Av)_{17}=(Av)_{18}=0\). Thus the six forward labels \(0,z,z/2,c_{\rm early\,live},u_f,t_f\) are all roots of \(H_6(X/z)\) by the true sixth formula. Put \(P_2=(X-q_f)(X-a_f)\). The ordinary rule integrates \((1-X)H_6(X/z)P_2\) and its first two marks to zero, since all nine living reads are zeros and the degrees are at most eleven. The \(F_0\) term drops by \(42\int_0^1 X^j F_0(X)\,dX=1\) for \(0\le j\le5\): the remaining multiplier before \(1-X\) has degree at most four. The monic \(P_2\) would be in the kernel of the three-by-three matrix \((I_{i+j})_{i,j=0}^2\) with \(I_j=\int_0^1 X^{j+3}(1-X)(z-X)^3\,dX\). Its exact degree-nine determinant numerator is coprime to \(D_5\) (and a unit at the same five split residues).
* If 11/12 are equal, call their forward clock \(\ell\). For any actual stage row \(i\), collect \(\Gamma_i(x)=\sum_{k<i:\,c_k=x}D_{ik}v_k\). Then \((DC^jv)_i=\sum_x x^j\Gamma_i(x)\). If \(m\) identities with \(0\le j<m\) have been paid, every row with at most \(m\) possible donor labels has its next mark zero by Vandermonde. In the strict orientation \(D_{i,i-1}=(c_{i-1}-c_i)A_{i,i-1}\), so an adjacent equal-clock link contributes nothing to this count. Also \(D:E_j\to F_{j+2}\) since \(J(Xp)-XJp+J^2p=0\). Starting with \(Dv=0\), \(DCv\in F_8\) clears through 14 because only \(\ell\) can contribute there (the 14/13 link is zero). Its four paid \(bC^j\) moments kill the four later living reads, then actual \(h\in L_2\) kills its sole \(h\)-active raw read. Next \(DC^2v\in F_9\) clears through 16 with only \(\ell,q_f\) (the 16/15 link is zero); three moments kill living 17–19. Now \(DC^3v\in F_{10}\) clears through 17 with \(\ell,q_f,a_f\), and \(DC^4v\in F_{11}\) through 18 with \(\ell,q_f,a_f,u_f\); their two and one moments, respectively, kill the remaining living reads. At 19 the five actual identities separate the five donor labels, including the singleton 18. Hence \(D_{19,18}v_{18}=0\). But \(v_{18}\ne0\) by its fifth scalar model on a living row, and \(D_{19,18}=(c_{18}-c_{19})A_{19,18}\ne0\) by \(\beta_{18}=b_{19}A_{19,18}\ne0\). Neither equal-pair retap was set to zero.

Both physical orders of either mixed pair were included. Together with the preceding distinct-checkpoint section, these cuts exclude the entire mixed 11/12 census in this exact measured living9 phase. The [shared replay](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-living9-final` checks the new exact arithmetic without changing the earlier modes.


**Both early taps living.** The seventh detection and distinctness give the same literal \(A_{12,11}=0\). Both normalized living clocks \(l_1,l_2\) are roots of the paid cubic and see zero advance of \(v\) and of its genuine sixth mark \(Xv\). The common seventh coefficient requires the same value of \(N/[(X-1/2)F]\) at both. Let \(V(X)=A X^2+B X+C\) be the representative of that ratio modulo the cubic. The real secant gives \(l_1+l_2=-B/A\); the third root is then the negative quadratic-to-leading ratio of the cubic plus \(B/A\). At the same split place, the five exact \(A\) values \(11,50,101,50,49\) are units, and the cubic (with the shared \(H_6\) normalization) evaluates at this alleged third root to \(17,5,103,73,48\), all nonzero. Multiplying by \(F(1/2)\) recovers the five values in the unnormalized cubic, an equality also checked in the replay. This uses real clock distinctness before reduction and no distinctness of the two residues.

The earlier both-raw theorem, the mixed census, and this both-living veto exclude **the measured living9 orientation** of the stated proper nonlocal three-head phase. Raw9, a different prefix or forward flag, and unrestricted width nineteen remain outside.

## Proper nonlocal terminal spill: distinct living 10 after raw 9 transfers to living 9

Keep the exact measured three-head prefix through physical 8 of the preceding sections, but let 9 be raw. Use the same true fourth input \(v_f\) and normalized clock \(X=C/z\). The actual fifth defect on the new raw clock \(d=c_9/z\) gives \(w_9=W_*(d)\): strictness makes \(Av_f\) zero through 9 and the affine head is \(\ell_f=\delta(X-1)/50\). Distinct raw labels and the nonzero head exclude \(0,x,y,1,1/2\), hence \((v_f)_9=q_f(d)\ne0\).

For the actual fourth \(v_g=q_g(C/z)\mathbf1-w+u_g\), \(q_g=X(10X^2-12X+3)/\delta\), the core clear gives zero through 7 and \(1/\delta\) at living8. The three known raw reads pay the fifth defect head \((1-X)/2\), since \(Jq_g=X^2(X-1)(5X-3)/(2\delta)\). Therefore
\[
 (Av_g)_9/z=Jq_g(d)-W_*(d)(1-d)/2=5d\,q_f(d)/\delta\ne0 .
\]
Its sole possible donor is physical 8, so \(A_{9,8}\ne0\). The actual \(D=AC-CA+A^2\) sends both \(v_f,v_g\) into \(F_6\) with zeros through 8. The kernel through 8 is at most a line because the core and first three raw heads detect \(U+wP_2\). On that line \(Dv_g\) reads \((z-c_9)A_{9,8}/\delta\ne0\) at 9, while \(Dv_f\) is zero there. Thus \(Dv_f=0\).

If 10 lives at a **different** clock, the actual adjacent equation \(0=(Dv_f)_{10}=(c_9-c_{10})A_{10,9}q_f(d)\) forces \(A_{10,9}=0\). Its true fifth read then gives \(f(c_{10}/z)=0\); neither the living zero nor \(z\) can repeat, so \(c_{10}=z/2\). Transpose literal stages 9 and 10 in both row and column and transpose their weights. Both directed entries between the two are zero, so the tableau is still strict. Coordinate permutations preserve actual rooted profiles, pure rooms, and clock fibres. The first eight sites, the literal core axes and the three original head readings of the transported \(w\), the first living sixth-silent row, and the full 15–19 inlet and right suffix are unchanged. Thus the new actual tableau satisfies the measured living9 premises just excluded. This argument excludes raw9 followed by distinct living10 only; it leaves the equal-clock living10 and raw10 orders open.

## Proper nonlocal terminal spill: the measured same-clock living 10 is impossible

Use the measured real strict width-19 aligned ordinary order-12 phase and proper inlet of the preceding sections, with nine physical living sites (literal origin and terminal included), no local \(L_6\) line, true terminal spill, and wholly raw length-two \(F_5\) with three literal axes. Keep the actual three-head Lobatto prefix through the first nonorigin living8 at \(z=c_8\), but take **raw9 followed by same-clock living10** at \(zd\). We exclude this exact orientation.

**The true fifth and both cubic models.** Write \(X=C/z,\ h_*=1/2,\ F=F_0(zX),\ Q=5X^2-5X+1,\ q_f=X(X-1)Q/5\). The paid raw9 head is \(W_*(d)\ne0\), so \(d\notin\{0,x,y,1,h_*\}\). The actual fifth \(r=(X-d)v_f\) clears through 10 without setting the equal-clock tap to zero. Put \(p_1=(X-d)q_f,\ H=Jp_1-\kappa F\). The true sixth defect at living10 gives \(\kappa=Jp_1(d)/F(d)\), with \(Jp_1(d)=d^3(1-d)^3/30\ne0\). The zero advance at the same raw9 gives a root \(d\) of the head quadratic \(T_2\); raw7 gives its root 1. Comparing the other two paid ratios at \(x,y\) uses \(w_x(x-1)=-w_y(y-1)=-1/5\): the weighted sum \((y-d)Jp_1(x)+(x-d)Jp_1(y)=(h_*-d)/1875\) equals \(\kappa[2(h_*-d)\bar F-b_*/10]\), where \(\bar F+b_*(X-h_*)=\mathrm{rem}_Q F\). Hence \(d\) satisfies the exact cubic
\[
 E=\frac{4(X-h_*)F+X^3(X-1)^3[25 b_*+500\bar F(X-h_*)]}{X(X-1)Q}.
\]
All removed factors are nonzero at the candidate. Any additional living read with \(Ar=0\) is a root of the second cubic \(G_3=H/[X(X-1)(X-d)]\), by the true sixth trace and distinct living reads.

**One actual seventh ratio, including raw 11.** Put \(N=J(Xp_1)-\gamma JF-\lambda F\), with \(\gamma,\lambda\) set by zeros at living8/10. The true seventh trace of \(A(Xr)/z\) is \(N-\eta(X-d)F\) on the living reads, and the raw correction uses the interpolants \(R_3,S_3\) of \(N/w,(X-d)F/w\) on the four old raws \(x,y,1,d\). Scale \(T_2,R_3,S_3\) by \(10/\delta\) and take out their common \((X-1)(X-d)\); the residuals are respectively a constant and two linears,
\[
 K=1/3-500\kappa\bar F,\quad
 R_\ell=\operatorname{rem}_{Q}\frac{N}{X^2(X-1)^2(X-h_*)(X-d)},\quad
 S_\ell=25b_*+500\bar F(X-h_*).
\]
These are just the two known raw fits at \(x,y\). Define \(G_0=X(X-1)(X-d)Q\), \(U_2=(KN-HR_\ell)/G_0,\ W_2=[K(X-d)F-HS_\ell]/G_0\), both exact quadratics or lower. The prime 113 replay checks \(K\ne0\), degree two retained for \(W_2\) and gcd one with \(U_2\) in all six \(d\)-fields. Thus no actual raw common root can escape by nonintegrality.

The true seventh kernel through 10 is at most the line \((X-d)\tau-wS_3+u\): living8 kills \(JF_0\), living10 kills one affine \(\tau\) coefficient, and the four old raw labels and core detect its wholly raw part. At a living11 the line reads nonzero by the same distinct-living \(\tau\)-census. At a raw11 both advances are zero by strictness, giving \(H=wT_2,\ U_2=\eta W_2\) at its clock, which is not 0 (the actual \(T_2(0)\ne0\) and \(H(0)=0\)). Its line read is \(G_0W_2/K\ne0\). Therefore \(Dr=0\) by real prefix detection, and \(r_{11}\ne0\) by the distinct raw labels or \(\gcd(G_3,q_f)=1\) for a living read. For distinct 11/12 the literal \(A_{12,11}=0\). On later zero advances the same \(\eta\) equals \(V=N/[(X-d)F]\) at a living read and \(U_2/W_2\) at a raw read.

**Both early living or mixed.** If both 11/12 live, their distinct roots of \(G_3\) give equal values of the quadratic representative of \(V\bmod G_3\), since the actual advances of the fifth and its mark are zero at both reads. The sum of the pair (and hence the alleged third root) is determined by the real secant. All six degree-three and leading-unit guards hold, and the exact cubic evaluations at the alleged third roots are nonzero. If living11 is followed by same-clock raw12, its only new donor gives \(lK-R_\ell(l)+V(l)S_\ell(l)=0\) at \(G_3(l)=0\); its six gcds are one. Neither equal-clock retap is assumed zero.

For distinct mixed early clocks, equal 13/14 must be a mixed checkpoint, with 17/18 living. The actual \(Ar\in E_6\) clears through 12, and \(hP_3\) kills its four possible pools (checkpoint, inlet, 17,18; \(h_{19}=0\)). Thus the six living forward labels \(0,z,zd,c_{\rm early\,live},c_{17},c_{18}\) are roots of \(H(X/z)\); the two missing proper living nodes are the checkpoint and pole. As before, ordinary moments of their monic quadratic times \((1-X)H(X/z)\) cancel the \(F_0\) term. The resulting determinant with moments of \((1-X)Jp_1(X/z)\) is a unit. For distinct checkpoints use the preceding [actual three-moment tail](#proper-nonlocal-terminal-spill-mixed-taps-with-distinct-checkpoints) with earlier reflected living labels \(1,1-z,1-zd,1-zl\). It still gives \(\det[A,B,C]=0,\ x_0D_{ij}=N_{ij}\) for the earlier reflected raw \(x_0\). Substitute the homogeneous coordinates \((D_{ij}-N_{ij},z D_{ij})\) into \(U_2-V(l)W_2\), without dividing any minor. The cubic-in-pole leading unit and these three constraints' rank-nine ideal in the two-cubic quotient eliminate either physical order.

For **raw11 followed by same-clock living12**, the actual sole-donor relation gives \(A(Xr)_{12}/z=lH(l)\). Eliminating the raw11 trace as above yields the cubic \(W_2(X)(XK-R_\ell)+U_2 S_\ell\) at \(l\). If 13/14 repeat, \(hP_4 r=0\) isolates the five pools of its support; the singleton 17/18 read zero in the true \(r\). Their normalized clocks must be \(x,y\), not \(0,1,d\) which already live. The three ordinary moments of the unknown checkpoint/pole quadratic times \((1-Y)X'(X'-1)(X'-d)(X'-l)Q(X')\), with physical forward variable \(Y\) and \(X'=Y/z\), give a Hankel determinant coprime to the reverse cubic. With distinct checkpoints, the same three-moment tail gives its actual suffix quartet via the checked Cramer minor \(\Delta\), with \(R_3\) in the weighted row only vanishing at pole and suffix raw (no early raw root). The genuine \(E_8\) relation then provides the same four-column remainder test as before, using raw early heads \(x,y,1,d,l\) to interpolate \(P=(\delta/10)w\) (value at \(l\) is \(H(l)/[K(l-1)(l-d)]\)), and the known raw six-hull with the pole adjoined. Multiplication by \(\Delta\) times that determinant has rank nine in each reverse-cubic/pole-cubic quotient. This does not reduce the unknown remaining raw clock.

**Both early raw.** Both later taps are distinct, so both genuine advances vanish and their paid quadratic ratio is the same. On the raw heads \(P=(\delta/10)w\) is the single polynomial of degree at most four from \(h\odot w\in L_6\) and raw-silent \(\sigma\). The fit to \(Ar\) gives \(P=XG_3/K\) at \(x,y\) and both new raws. Their pair hull \(K_{\rm raw}=X^2-SX+P_0\) therefore gives \(P-XG_3/K=\lambda QK_{\rm raw}\). The two actual values \(P(1)=1/10,\ P(d)=d^2(d-1)(d-h_*)\) give one linear equation on \(S,P_0\); the cross-multiplied ratio \(U_2/W_2\) divided by the nonzero real clock difference gives the other. The six determinants and the head leading are units. Transfer \(K_{\rm raw}\) to its monic reflected version. The [actual weighted both-raw tail](#proper-nonlocal-terminal-spill-two-raw-taps-after-living-9) uses earlier reflected lives \(1,1-z,1-zd\): both adjacent zero taps are paid, and the \(VAA\) h-cubic is a nonzero multiple of \((X-a)K_{\rm raw}^{\rm refl}\). Three Jacobi moments now form a three-by-three homogeneous determinant in the two affine coefficients and that scalar multiple. Its degree-six leading is retained. The first-two-row minor \(\Delta\) reconstructs the five-living suffix hull up to scale. In the actual \(E_8\) relation the normalized degree-four head is already known, and the six old raw labels \(x,y,1,d\) and the recovered pair leave only the pole factor unknown. The resulting four-column remainder \(J\) has degree ten at each of the six residue fields, and the gcd of the pole determinant with \(\Delta J\) is one. No individual raw root needs to be reduced.

The [shared exact mode](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-equal-live10` checks all these guards in one split place, with no distinctness of reduced roots required. Both-live, both-raw, mixed distinct in either physical order, and each mixed equal order exhaust the measured same-clock living10 inventory. Together with the literal swap this excludes **living10 after raw9** in this measured phase. Raw10 and unrestricted real width nineteen remain outside this result.

## Proper nonlocal terminal spill: two raw reads at 9/10 and the next both-living case

Keep the measured real strict width-19 aligned ordinary order-12 proper nonlocal chart above, with the actual wholly raw length-two flag and literal core, nine living sites including the literal origin and terminal, and the proper mixed 15/16 inlet. Use the earned three-head Lobatto prefix through first nonorigin living8 at \(z\). This section assumes **both 9 and 10 raw**. It earns the actual next-read cutoff and excludes **both 11/12 living**. Mixed 11/12 remain outside this result. The [paid-pencil continuation](ERK12-BOTH-RAW-MIXED-PAID-PENCIL.md) excludes both distinct and both equal-clock mixed physical orders.

**A real cutoff after the two raw reads.** At raw9 the genuine \(Dv_f=0\) comparison already proved above does not assume the status of 10. The raw labels \(d,e\) at 9/10 are distinct, so \(A_{10,9}=0\) and both heads are the paid \(W_*\); \(d,e\notin\{0,x,y,1,1/2\}\). In normalized \(X=C/z\) use \(h_*=1/2,\ F=F_0(zX),\ B=X^2(X-1)^2,\ Q=5X^2-5X+1\). The actual \(v=5Av_f/z\) models \(p_1=B(X-h_*)\) and clears through 10. Its sixth advance is \(Av/z=H-wT_2\), \(H=Jp_1-\kappa F\), \(Jp_1=X^3(X-1)^3/6\), and \(T_2\) has factor \(X-1\) by the raw7 read. If \(\kappa=0\), the four paid head comparisons at \(x,y,d,e\) give \((X-h_*)T_2/(X-1)=(\delta/60)X(X-1)\) as quadratics, impossible at \(h_*\). Thus \(H-W_*T_2\) has exactly the six distinct known zeros \(0,1,x,y,d,e\) (its derivative at zero is \(\kappa z\ne0\)).

A true seventh kernel column through 10 has no \(JF_0\) coefficient by living8. Its remaining trace \(L\tau\) and raw cubic \(S_3\) satisfy
\[
 (X-h_*)[\kappa S_3+L T_2]=(\delta/60)L X(X-1)^2
\]
at the four earlier active labels and raw7 at 1, hence identically. This uses the true \(H=wT_2\) and \(w=W_*\) at those four actual raws. Thus \(L(h_*)=0\) and the kernel is at most one line (the wholly raw bank is detected by the core and the earlier raw heads). With \(L=X-h_*\) its read at living11 is nonzero: \(h_*\) would be a seventh zero of \(H-W_*T_2\), and the actual \(\tau_{11}\ne0\). At nonzero raw11 its read is \(\delta\,t(t-1)^2[W_*(t)-w_t]/(60\kappa)\ne0\), by that same true raw fit.

If raw11 has numerical zero, its actual zero advance and nonzero head give \(T_2(0)=0\). Write \(\bar F+b_*(X-h_*)=\operatorname{rem}_Q F\); the earlier two raw fits yield
\[
 (10/\delta)T_2=(X-1)[-25\kappa b_*+(-2/3-500\kappa\bar F)(X-h_*)] .
\]
Thus \(\kappa=-1/[75(10\bar F-b_*)]\). Put \(\Phi=(H-W_*T_2)/[X(X-1)Q]\), the true quadratic factor for \(d,e\). The marked \(Xv\) also has zero advance at raw11. Its primitive \(N=J(Xp_1)-[J(Xp_1)(1)/JF(1)]JF\) uses living8, and the true raw cubic \(R_3\) in \(N=L F+wR_3\) has both roots 0,1, paid by raw11 and raw7. Eliminate \(F\) at \(x,y,d,e\) using \(H=wT_2\). Dividing by \(X(X-1)\) and canceling \(X-h_*\) against \(W_*\) gives
\[
 \frac{\kappa\delta}{10}\frac{N}{X^3(X-1)^2}
   =\frac{\delta}{60}L(X-1)+(X-h_*)\frac{\kappa R_3-L T_2}{X(X-1)}
\]
on the four distinct real labels. The right side is quadratic at most. Yet the actual cubic coefficient of \(N/[X^3(X-1)^2]\bmod Q\Phi\) is a unit in each of the five p113 reductions. All degrees and inverse guards are checked. So raw11 cannot be numerical zero. This proves actual \(F_7\) detection through 11 in either status, \(Dv=0\), and \(v_{11}\ne0\) (the known scalar fit on a live, or \(5\ell_f(t)[W_*(t)-w_t]\ne0\) on a raw). Thus distinct 11/12 give \(A_{12,11}=0\).

**Both 11 and 12 living.** The two distinct new lives see zero advances of \(v,Xv\). If 13/14 repeat, the raw count makes that pair mixed. The actual \(Av\in E_6\) and \(hP_3\) isolate the four possible later pools after12, so its singleton living17/18 reads vanish. The six roots of \(H\) are now paid by living \(0,1,11,12,17,18\) in normalized scope. The same [three ordinary Hankel moments](#proper-nonlocal-terminal-spill-the-remaining-mixed-taps-after-living-9) on their hull times terminal factor and unknown pole/checkpoint quadratic cancel \(\kappa F_0\), and give exactly the previously checked nonsingular matrix of weight \(X^3(1-X)(z-X)^3\) in forward coordinates. Thus equal checkpoints are excluded.

For distinct checkpoints, retain \(N\) above; \(N,N'\) vanish at 0,1 so \(n=N/B\) is cubic. At the four old raw heads the true marked fits give the polynomial identity
\[
 (\kappa\delta/10)n=(\delta/60)L X(X-1)+(X-h_*)\frac{\kappa R_3-L T_2}{X-1},
\]
where here only \(R_3(1)=0\) is needed. Hence the actual affine coefficient has \(L(h_*)=-24\kappa n(h_*)\): no living half-clock is required. Let \(W=[6n+24n(h_*)X(X-1)]/(X-h_*)=u_2X^2+u_1X+u_0\). On either living zero of \(H\), its slope divided by \(\kappa\) is \(W/[X(X-1)]\). Equality at the two distinct live roots implies \(P_l=f(1-S_l)\) for their product/sum and \(f=u_0/(u_2+u_1)\). Their quadratic quotient then has \(X(X-1)=(S_l-1)(X+f)\), with \(S_l\ne1\) since neither root is 0. Since \(H/[X(X-1)]=B/6-\kappa F/[X(X-1)]\), the remainder determinant of \((X+f)^2,F/[X(X-1)]\) modulo their quadratic vanishes. It is affine in \(S_l\); its coefficients on \(X^j,\ j=0,\ldots,4\), are
\[
 S_l+2f,\ -f(S_l+f-1),\ f^2(S_l-2),\
 -f^2(fS_l-f+1),\ -f^2(2fS_l+S_l-2f).
\]
The unit leading and linear remainder solve \(S_l,P_l,\kappa\) in the known \(z\)-field. The earlier raw pair \(d,e\) has monic hull from \(\Phi\). The actual scaled degree-four head polynomial \(P=(\delta/10)w\) on the raw heads is \(X^2(X-1)(X-h_*)+Q\Phi/[10\Phi(1)]\): the first term matches \(x,y,d,e\), and the actual scaled head at 1 is \(1/10\).

Apply the [distinct-checkpoint true moment cut](#proper-nonlocal-terminal-spill-mixed-taps-with-distinct-checkpoints) with its two earlier live factors now this known living pair in reflected clocks. Here no early raw root of \(VAA\) is used; the true suffix cubic roots are just pole and the one suffix raw, as in the earlier reverse-equal use. The three actual Jacobi moments give the degree-three pole determinant and its first-two-row Cramer reconstruction of the suffix quartet after the checked minor. The true \(E_8\) scalar hull is the product of \(X(X-1)(X^2-S_l X+P_l)\) with that reflected quartet in forward coordinates. Its remainder modulo the actual \(P\) must belong to the span of \(G_6,XG_6,X^2G_6\), where \(G_6=Q(X)(X-1)\Phi(X)(X-(1-a)/z)\) is the six known raw factors; only the one unknown suffix raw remains. The actual four-column determinant has gcd one, together with the Cramer minor, against the degree-three pole polynomial at all five p113 reductions. The exact leading and denominator guards are checked by the [same replay](erk12-seventh-phase-six-label-lobatto.py) `--proper-nonlocal-lobatto-both-raw-early`, which also checks the numerical-zero read. No early mixed order is inferred.

## Coverage of the living-origin proper nonlocal nine-living phase

The stated real strict width-19 aligned ordinary order-12 phase is impossible with **nine physical living sites, including literal origin and terminal**, the original proper mixed 15/16 inlet, no local \(L_6\) line and the wholly raw length-two \(F_5=U+wP_1(C)\) of rank five in the actual rank-six spread. The true early bridge gives the three literal core axes, seven retained distinct raw heads and the first nonorigin living at physical 8 with its measured Lobatto prefix. If 9 lives, the both-raw, both-living and all mixed \(11/12\) cuts above apply. If 9 is raw and 10 lives, its distinct clock transfers by the paid adjacent swap and its equal clock is separately excluded. If 9 and 10 are both raw, 11 and 12 cannot both be raw: the three axes, three raw heads before 8, four raw 9–12 and the raw inlet member would already give eleven raw stages. Both living 11/12 are excluded above, and the paid-pencil continuation covers both mixed physical orders, each with distinct or equal clocks. No lower living census, raw literal origin, different flag or unrestricted width-19 theorem follows.

## Two clock escapes: the terminal pure has a nonzero head if it belongs to the clock spread

Return to the original four-core two-escape phase, **without** the five-label assumption. Suppose \(\tau\in U\). From \(Cw\notin F_5\) and \(CF_4\subset F_5\) we have \(F_4\subset U\); the genuine low invariant-intermediate gains give \(f_3=2,f_4=3\) as in the [original calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md). Here \(F_2\ne0\) since the second row would otherwise duplicate literal origin, a stall at grade three or four would make the preceding pure room invariant, and \(F_4=U\) would give an invariant room with only one next direction.

Use only the [genuine four-core Hermite quotient](ERK12-FOUR-CORE-HERMITE-GATE.md): remove the earliest independent reads of \(U\) on each clock via its chronological projection \(\pi\), insert zeros at the pivots by \(S\), and put \(B=\pi AS\), \(\epsilon=\pi\mathbf1,\ \omega=\pi w\). A local annihilator of \(\pi E_6\) would pull back through \(\pi\) to a nonzero local row in \(W\), since \(\pi\) is onto and commutes with the clock. Both literal origin (seed one) and \(T\) survive with their original reads. The original \(\tau\in U\) gives \(\epsilon F(c)=\pi T/(42b_{19})\), so each nonzero seeded nonzero preterminal clock is a proper \(D_5\)-root. There are at least six distinct seeded labels since the six scalar \(P_5\) classes inject modulo \(U\).

For \(Q\in XP_4\), the true sixth residual is \(\mathcal T(Q)=\epsilon JQ(c)-B\epsilon Q(c)\): the inserted lift differs from the original by \(U\subset F_5\). At the first three distinct seeded nonzero labels \(1,r,s\), normalized by the first, the \(P\in X^2P_4\) with \(P'(1)=P'(r)=0\) give a basis \(\mathcal T(P')\) of \(\pi F_6\) by the Hermite value test. At the first possible bad retained read in those first three positions, all these residuals still have seeded scalar values by strictness. A zero seed, a zero clock or a repeat would give a local coordinate row or a same-clock contrast killing \(\pi E_6\). Hence those are the first three actual retained positions, and calibration fixes the first two head ratios \(1,k\), \(k=r^3(6r^2-15r+10)\). The genuine [Hermite commutation](ERK12-FOUR-CORE-HERMITE-GATE.md#two-exact-ranks-force-the-gate) gives
\[
 v=\epsilon G(c)-\omega=B\epsilon G'(c),\qquad Cv=B(C\epsilon G'(c)+v),\qquad
 G=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2 .
\]
It uses just grade-six lifts. The critical \(s=1/2\) is excluded by the fixed proper-node test below, so \(G'(s)\ne0\).

If the fourth retained clock \(d\ne s\), the two identities force \(B_{4,3}=0\). Then the basis residuals again read as seeded scalars there, forcing a fourth distinct seeded proper clock by the same local test. The gate gives \(k(s-1)(d-1)+r^2(s-r)(d-r)=0\). If \(d=s\), the same local test instead forces \(B_{4,3}\ne0\), even if the fourth seed is zero. The true sixth residual \(\epsilon JG(c)-Bv=\mathcal T(G)+B\omega\) reads \(\epsilon JG\) through four. Its basis representative \(\mathcal T(P')\) has \(P=JG\) on \(0,1,r,s\); comparison at the fourth gives \(B_{4,3}\epsilon_3 P'(s)=0\), hence \(P'(s)=0\). For \(Q_4=X(X-1)(X-r)(X-s)\), the sum of residues of \(P/Q_4^2\) is zero. Matching values and applying the same residue identity to \(JG\) gives
\[
                  \sum_{Q_4(i)=0}\frac{G(i)}{Q_4'(i)^2}=0 .
\]

These are the existing [exact split-place tests](erk12-seventh-phase-six-label-lobatto.py), with no new arithmetic. The five proper roots stay distinct, nonzero and integral over 181 (the leading coefficient is a unit and the reduction splits squarefree). In physical clocks \(a,b,c_*,d_0\), the critical test is \(2c_*-a\); multiplying the distinct secant by \(a^7/b^2\) gives the replay's \(\operatorname{secant}(a,b,c_*,d_0)\). For the repeated test put \(\Phi(t)=-24t^3+(30b+45a)t^2-(60ab+20a^2)t+30a^2b\). The three nonorigin summands are \(a\Phi(t)/[(t-t')(t-t'')]^2\) on \(a,b,c_*\), giving the replay's cyclic numerator after clearing the nonzero squared Vandermonde and \(a\). The exact products are \(10,108,145\) respectively, all nonzero modulo 181. Thus \(\tau\notin U\): whenever \(\tau\in V\), its affine head \(Q_1\) is nonzero. No other nonzero-head or nonraw-terminal branch is excluded here.

## Numerical-zero two-local phase: neither living 18 nor living 17 is the second host

**Scope.** Keep the two-escape phase, wholly raw \(F_5=U+\mathbb Rw\) with its calibrated invariant four-core detected through physical 6, \(n_h\ge6\), two actual local \(L_6\)-lines, and the numerical-zero 15/16 inlet. Apply the [actual signed concentration](#exactly-five-active-labels-the-first-living-zero-cannot-follow-a-raw-literal-origin) to the seven nonzero Lobatto pools; it preserves order, the flags and the local clock spaces. Physical 18 is living proper. Physical 16 is the sole living zero: otherwise the inlet's three measured \(\beta Y^jAv\) moments are supported on at most 17 and 18. One score fails their variance test, and two proper scores satisfy the impossible \(3-4(Y_{17}+Y_{18})+6Y_{17}Y_{18}=0\bmod5\), where proper roots reduce to 3. Physical 15 is raw and \(h\)-active by the original pivot refund. We exclude the reflected clock \(s\) of **either physical 18 or a living physical 17** as the other host. The next two sections treat proper and nonproper raw 17. The later sections treat both backward-new hosts.

### The true cutoff and two crossed reads

Put \(a=1\), \(u_0=Y_{17}\), \(t_0=Y_{18}\), and let \(r\) be the one of \(u_0,t_0\) other than \(s\). Write \(r_a=e_{16}^*-e_1^*\) and normalize the local \(r_s\) so \(W=hP_3+\mathbb R(r_a-r_s)\), \(L_6=hP_4+\langle r_a,r_s\rangle\). From the nonzero head marker \(F_0(C)=T+u^{\rm pure}+wQ_1(C)\), \(F_0=XD_5\), take \(S=\bigoplus_x\langle\mathbf1_x,U_x,T_x\rangle\). The head adds a feature at the numerical zero: otherwise the local codimension one would put \(e_{15}\) in \(U\) (its zero-fibre restriction has zero reads at 1 and 16), contrary to \(h_{15}\ne0\). Thus \(Q_1(0)=0\) and the head adds no feature elsewhere. The two local lines give \(\dim S=19-2-1=16\). If all \(H_x=h_x\mathbf1_x\) vanish, the marker and \(hw=0\) give \(h_xw_x=0\) at every clock, making every active \(h_x\) a local \(L_6\)-line. The paid \(hC^j\mathbf1=0\) through \(j=9\) therefore gives at least eleven nonzero pools; \(\dim S/(U+\mathbb RT)=11\) gives exactly eleven and saturates each extra scalar class.

In fact \(h\odot U=0\). For \(f\in F_3\), \(h\odot f\in W\) is paid by \(2+3+6=11\), and its clock pools vanish by invariance of \(U\) and \(hU=0\). The eleven pools remove its cubic \(h\)-part, and the literal-origin read removes \(r_a-r_s\). Extend by the clock hull of \(F_3\), which is \(U\): \(F_3+CF_3=F_4\), and the [grade-four debit](ERK12-ZERO-DEBUT-PIVOTS.md#exhausting-the-forward-heads) precludes invariance of either smaller room. Thus after physical 6 each offhost nonterminal coordinate is the only one outside \(U_x+\mathbb RT_x\) and is individually \(h\)-active. At \(a\) all raw axes except 1 and 15 lie in \(U_a\). At \(s\) the sole living site has \(h_*\ne0\), \(H_s\ne0\), and \(U_s=\ker(r_s|_{\rm raw})\) on its raw coordinates. An individually active raw \(s\)-peer makes that raw functional supported on just that coordinate. No literal \(U\)-axis can occur past its detected prefix.

Use the [true weighted calibration](erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic) through absolute cost five, where the two comparison rows do not need a single-clock accessory. The cost-three row \(V\) stops at 14, and
\[
 U_A=VA=\beta L(Y)+h(Y-1)R(Y),\quad
 U_AA=\beta M(Y)+hR_3(Y)+\lambda(r_a-r_s),\qquad
 L(y)=y(y-1)^2/4,\quad M(y)=yQ_0(y),\quad Q_0(y)=y(6y^2-15y+10)/120 .
\]
Here \(R=R_1\) is affine, \(R_3\) has degree at most three, \(R_3(1)=0\) by raw 15, and \(\lambda\ne0\) by testing the inlet \(v\) with \(hv=Dv=0,\ \beta v\ne0\), where \(D=AY-YA-A^2\). The calibration gives
\[
 4R(t_0)=t_0-1,\qquad 4R(u_0)=-\frac{(2t_0-1)u_0(u_0-1)}{t_0(1-2u_0)},\qquad
 \frac{R'(1)}{R(1)}=1+\frac{u_0t_0}{(1-u_0)(1-t_0)}.
\]
At the living host \(U_A=0\) gives \(R(s)\ne0\). A raw \(s\)-peer with \(U_A=U_AA=0\) would first have \(h_i=0\), then \(r_{s,i}=0\), a forbidden late \(U\)-axis. So 14 is a fresh active \(c\) by strictness. The paid \(VD\in W\) loses its accessory by \(Dv=0\) and vanishes at the four active clocks \(1,u_0,t_0,c\), so \(VD=0\). At 13 a \(c\)-repeat is unavailable and \(VD\) gives \(V_{14}A_{14,13}=0\); the same zero \(U_A,U_AA\)-reads exclude a raw \(s\)-peer. Thus 13 is the next new active \(d\).

Put \(N=(X-1)R_3-4RQ_0\). For four distinct \(N\)-roots its log derivative at 1 is \(R'(1)/R(1)-2\), since \(R_3(1)=0\), \(N(1)\ne0\), and \(Q_0'(1)=-2Q_0(1)\). An accessory-free raw cutoff root is the unique root of \(R\); its reciprocal cancels, leaving positive proper reciprocals equal to \(-2\). Thus \(\rho=(r_s)_*\ne0\): otherwise the accessory-free cutoff reads \(u_0,t_0,c,d\) give four roots by eliminating \(\beta/h\) without dividing the clock, and if all live, the sum reduces to \(4/3\) over five but the calibrated derivative to zero. These reductions use \(D_5\bmod5=2(X-3)^5\), with unit leading coefficient.

Let \(B_s^*\) be the cardinal at \(s\) on \(1,u_0,t_0,c,d\). The sole \(L_6\)-line supported through 12 is \(Z=r_s-\rho\,hB_s^*(Y)/h_*\): the five labels give rank five for \(hP_4\) and \(r_a\) supplies the separate 15/16 read. At 11/12 the \(Z\)-reads are nonzero, by the cardinal at new offhost clocks, by \(r_s\) at silent raw peers, and by \(Z_i=-\rho H_s/h_*\) at an active raw peer. Both \(VYD,(VA)D\in L_6\) since \(D:E_5\to F_7\) has zero scalar model and the left contexts cost four. Strictness and \(V_{14}A_{14,13}=0\) put both in the prefix line; the second already vanishes at 12. Thus \(VYD=\kappa Z\), \((VA)D=0\).

At 12 only the weighted taps \(P=V_{14}A_{14,12},Q=V_{13}A_{13,12}\) contribute, and \(VD=0\) gives \((Y_{12}-c)P+(Y_{12}-d)Q=0\). Taking its \(c,d\)-marked sum gives \((VYD)_{12}=(Y_{12}-c)(Y_{12}-d)U_{A,12}\). If \(\kappa=0\), both \(U_A,U_AA\) vanish at 12. A raw \(s\)-peer is impossible, and an offhost would give a fourth accessory-free \(N\)-root alongside \(r,c,d\). Any raw root cancels as before. If all live, they exhaust the proper nodes with \(s\) omitted; the derivative gives \(20-1/(1-s)=-1+u_0t_0/[(1-u_0)(1-t_0)]\), forcing \(s=20(1-u_0)(1-t_0)\), impossible modulo five. Thus \(U_{A,12}\ne0\), and \((VA)D=0\) gives \(A_{12,11}=0\) (a raw \(s\) at 12 would be \(h\)-active and unique; offhost repeats are impossible). The same two-tap identity holds at 11. Both contributions into rows 13/14 are nonzero from each column 11/12, so \(V_{14}\ne0\) and \(A_{14,13}=0\). Both \(U_AA\)-reads are zero.

### One scalar selector for both hosts

Set \(t=s,u=r\) only in the scalar selector. For a living-17 host rescale \(R,R_3\) and the crossed coefficient by the actual unit \(t_0(1-2u_0)/(u_0(1-2t_0))\). Both original nodes live, \(u_0,t_0\ne1/2\) by the calibration, and the unit exchanges the two affine calibration values exactly. In both cases \(4R(t)=t-1,\ 4R(u)=-(2t-1)u(u-1)/[t(1-2u)]\). No physical permutation is used.

The crossed read at an offhost \(x\) before the optional scalar rescaling is \(U_A/h=\chi(x-1)(x-u)\), from the cardinal above. After the common normalization, a living offhost \(x\) gives \(N(x)=-4\chi(x-u)Q_0(x)\) (a marked read). A raw \(t\)-peer \(i\) gives the same **pooled** marked equation at \(t\): the cross read gives \(\chi(t-u)=(h_i/H_t)R(t)\), and the two actual \(U_AA\)-reads (at the raw peer and living host) cancel the accessory on the complete fibre. Two raw host peers cannot occur. A raw offhost \(e\) gives \(R_3(e)=0,\ \chi=R(e)/(e-u)\). The unmarked cutoff \(u,c,d\) has \(N=0\), and a raw one is a root of both \(R,R_3\). Two raw offhost crossed clocks force \(R(u)=0\) by equal affine ratios, so \(u\) is raw, \(R_3\) vanishes at four clocks, and a living \(c\) or \(d\) contradicts its zero \(U_AA\)-read because \(\beta M\ne0\).

Put \(P(X)=120Q_0(X)\) and
\[
 B(X)=t(1-2u)(t-1)(X-u)-(2t-1)u(u-1)(t-X).
\]
When \(u\) lives, \(u,t\) are proper nonmidpoints and \(B=4t(1-2u)(t-u)R\). Complementary \(t,u\) make \(1/2\) the root of \(R\): an old raw \(c/d\) cannot repeat that required living pool, and two living \(c,d\) cannot include that root by their zero \(U_A\)-reads.

* **Two marks.** Write \(R_3=(X-1)H\). Each proper measured row satisfies \(30(x-1)^2H(x)=P(x)[R(x)-\delta\chi(x-u)]\), \(\delta=1\) at the marked pair. For an old raw \(u\), \(H=RH_1\) with \(H_1\) affine; cancel \(x-u\) at the four proper sites. The rows are \([A,xA,-P(x),\delta P(x)]\), \(A=30(x-1)^2\). For an old raw \(c/d\), use \(H_1\) with rows \([AB(x),xAB(x),-P(x)B(x),\delta P(x)(x-u)]\). Without an old raw, two living crossed sites would spend six proper clocks; the marked pair is pooled \(t\) and new living \(y\). Use rows \([A,xA,x^2A,-P(x)B(x),\delta P(x)(x-u)]\), with complementary \(t,u\) requiring \(y=1/2\). These direct linear kernels have a coordinate 1 even under degree drops.
* **Raw offhost \(e\) and a mark \(x\).** Here \(x=t\) for a pooled raw peer and \(x=y\) for actual living \(y\). If \(u\) is raw, \(\chi=R'\) forces \(h_i/H_t=1\) in the pooled case or \(\beta_y L(y)=0\) in the living case. Otherwise \(R_3=(X-1)(X-e)H\), \(H\) affine. Put \(\phi=P/(X-1)^2\); the unmarked \(u\) and marked \(x\) give \(30H=R(u)L_{ux}/(u-e)\), with \(L_{ux}\) the affine interpolant of \(\phi\), by the exact identity \(R(x)-R(e)(x-u)/(e-u)=R(u)(e-x)/(e-u)\). An old raw \(c/d\) makes \(H,R\) share its root, yielding \(\phi(u)B(x)=\phi(x)B(u)\). Otherwise each \(v=c,d\) gives \(B(u)L_{ux}(v)(v-e)-B(v)\phi(v)(u-e)=0\). This is a two-row kernel on \((1,e)\), cleared using only the distinct proper labels and their nonzero differences from 1. The scalar \(B\) always uses \(t,u\), even with actual \(x=y\).

The [shared exact mode](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-numeric-living-host`, checks these direct scalars and determinants:

| Roles tested | Prime | Count / nonzero product |
|---|---:|---:|
| Two marks, old raw \(u\) | 43 | 30 / 3 |
| Two living marks, old raw \(c/d\) | 43 | 24 / 4 |
| Pooled \(t\) and living mark, old raw \(c/d\) | 113 | 48 / 44 |
| Pooled \(t\) and living mark, no old raw | 113 | 28 / 41 |
| Raw \(e\) plus pooled \(t\), old raw \(c/d\) or none | 113 | 16 / 74, 28 / 51 |
| Raw \(e\) plus living \(y\), old raw \(c/d\) or none | 113 | 24 / 36, 28 / 77 |

At both unit-leading split places the five proper roots remain distinct, preserving midpoint and complement gates. Only coefficient rows are reduced, never the raw candidate or unknown model coefficient; no degree-at-infinity assumption is taken. This exhausts 11/12 and excludes both stated living second hosts, with no change to the unrestricted stage interval.

## Proper raw 17: the midpoint uses the same crossed selector

**Scope.** Keep the guarded concentrated numerical-zero two-local phase in the preceding living-host proof, but let physical 17 be **raw** at the proper reflected clock \(s=Y_{17}\), the alleged second host. Then this chart is also excluded. The nonproper raw-17 clocks and the two backward-new host positions are not covered.

The original three paid inlet moments give \(\beta_{17}/h_{17}=K(2Y_{18}-1)\) with \(K\ne0\), whence \(r=Y_{18}=1/2\) for a raw 17. Thus \(V=\beta(Y-1)(Y-\tfrac12)\), \(R_1(s)=0\) from the actual cutoff, and \(R_1\) is proportional to \(X-s\) since \(R_1(r)\ne0\). There is a unique living site at \(s\), earlier than physical 17. In the same tight ledger \(U_s=\ker(r_s|_{\rm raw})\), and \(h\odot U=0,\ h_{17}\ne0\) make \(r_s\)'s raw component supported on literal 17 alone. Its other component is the opposite coefficient at the unique living site (and \(H_s\ne0\)). Apart from raw 17 the only \(s\)-site past 6 is therefore that living site.

The living \(s\)-site cannot be 14: its \(U_A\)-read would be \(\beta L(s)\ne0\), contradicting strictness. So 14 is a fresh active \(c\), giving \(VD=0\) as before. At 13 the weighted read forces \(U_{A,13}=0\) (a same-clock repeat of \(c\) unavailable), so it cannot be the living \(s\)-site either. Thus 13 is the next active \(d\). Both \(c,d\) live, since a raw offhost zero \(U_A\)-read would give a second root of \(R_1\). In particular \(V_{14},V_{13}\ne0\) and \(A_{14,13}=0\).

The actual one-dimensional sixth-adjoint prefix line is the same \(Z=r_s-(r_s)_{17}hB_s^*(Y)/h_{17}\), with cardinal at \(s\) against \(1,r,c,d\). At a potential living \(s\)-site in 11/12 its read is \(-(r_s)_{17}H_s/h_{17}\ne0\); at another site use the ordinary new offhost cardinal. Therefore the two paid rows give \(VYD=\kappa Z,\ (VA)D=0\) and the true cross calculation at 12. If \(\kappa=0\), the zero \(U_A,U_AA\)-reads at 12 cannot be the living \(s\)-site or another raw offhost. Its new proper clock \(e\) gives four accessory-free roots \(r,c,d,e\) of \(N=(X-1)R_3-4R_1Q_0\). Since the omitted proper node is \(s\), the logarithmic derivative is \(20-1/(1-s)=1/(1-s)-2\), forcing \(s=10/11\), impossible modulo five for a proper root. Hence the true \(U_{A,12}\ne0\) gives \(A_{12,11}=0\) by \((VA)D=0\) and distinct crossed clocks. The same crossed equation holds at 11 and both \(U_AA\)-reads vanish.

The selector's center is \(s\), anchor \(r=1/2\), and \(B=X-s\), absorbing the nonzero scale of \(R_1\) in the unknown marked coefficient. **If the living \(s\)-site is one of 11/12**, its marked equation is the *pool* at \(s\): sum the \(U_A,U_AA\) reads at it and raw 17. The former has zero read at raw 17 and satisfies the cross relation at the living site; the latter vanishes on both actual sites, so the accessory cancels by its zero pool. This gives exactly the marked equation \(N(s)=-4\chi(s-r)Q_0(s)\) of the shared selector (up to the harmless common affine scale). All other living crossed sites are ordinary literal marked reads. A raw offhost crossed site has \(\chi=R_1(e)/(e-r)\), \(R_3(e)=0\).

Two raw offhost sites would force \(R_1(r)=0\), impossible. If both crossed sites live, one must be the \(s\)-site by the five proper living slots; write \(y\) for the other. Use the existing quadratic \(H=R_3/(X-1)\) test with measured \((r,c,d,s,y)\), last two marked. If one crossed site is raw offhost \(e\), the other is living at \(x=s\) or at another proper \(x=y\). In both cases use the existing two-row secant test at \(c,d\), interpolating \(\phi\) through \(r,x\), with actual affine \(B=X-s\) in place of the formerly calibrated \(B\). Neither raw clock nor any unknown coefficient is divided at a residue place. At the old \(113\) split place these are three sets of **12** roles: choose the proper nonmidpoint \(s\); then choose the ordered living \(y\) from the other three for the both-living and the \(x=y\) cases, or choose the unordered \(c,d\) from the other three for \(x=s\). Their unchanged matrix code gives respectively the exact nonzero products \(23,5,30\bmod113\).

Run the same [shared replay](erk12-seventh-phase-six-label-lobatto.py) with `--two-escape-numeric-proper-raw17`; the original living-host mode is unchanged. This exhausts the proper raw-17 midpoint branch. The next section treats nonproper raw 17; the two backward-new host locations remain open.

## Nonproper raw 17: the reconstructed head hull vetoes the last physical late host

**Scope.** In the same guarded concentrated numerical-zero two-local phase, let physical 17 be raw at the second host \(u=Y_{17}\), not a proper Lobatto node. Allow \(u=0\) (the reflected terminal clock). We exclude this branch using the actual first two head reads, without assuming a comparison-stage permutation.

### Actual tail frames

The same three paid inlet moments give \(t=Y_{18}=1/2\) and \(V=\beta(Y-1)(Y-t)\), even if \(u=0\). The weighted calibration above now gives \(R=k_0(X-u)\), \(R(t)=-1/8\). The scalar class at \(u\) is nonzero modulo \(U+\mathbb RT\) by \(h\odot U=0\) and \(h_{17}\ne0\); saturation of the eleven effective pools therefore gives \(H_u\ne0\). On the raw \(u\)-fibre (omitting \(T\) if \(u=0\)), the one local line and one scalar class give \(U_u=\ker h_u\cap\ker r_u\). At most two coordinates are individually \(h\)-active, since \(h\odot U=0\). An earlier raw \(u\)-peer at a zero \(U_AA\)-read would, if \(h\)-silent, also have \(r_{u,i}=0\), a forbidden late literal \(U\)-axis. With two active coordinates, both functionals are supported on those two, and the two zero \(U_AA\)-reads at \(u\) force equal \(r_u/h\) ratios, impossible since \(r_u\mathbf1=0,\ H_u\ne0\) and \(r_u\ne0\).

Thus 14 is a fresh active \(c\), giving \(VD=0\) by the four active clocks as above. At 13 this gives \(U_{A,13}=0\) (no offhost repeat); its zero \(U_AA\)-read also excludes another \(u\). So 13 is fresh \(d\). Both live, since a raw offhost zero \(U_A\)-read would give a second affine \(R\)-root; \(V_{14},V_{13}\ne0\) and \(A_{14,13}=0\). If \(\rho=r_{u,17}=0\), the four unmarked \(N\)-roots \(u,t,c,d\) would give, after canceling the \(R\)-root \(u\), positive proper reciprocals summing to \(-2\). Hence \(\rho\ne0\). The same sole sixth prefix line is \(Z=r_u-\rho h B_u^*(Y)/h_{17}\), cardinal at \(u\) against \(1,t,c,d\). At 11/12 its reads are nonzero: use the new offhost cardinal, \(r_u\) at a silent \(u\)-peer, or \(-\rho H_u/h_{17}\) at a second active \(u\)-site. The two paid rows again give \(VYD=\kappa Z,\ (VA)D=0\).

Write \(P=120Q_0=X(6X^2-15X+10)\), \(\phi=P/(X-1)^2\), \(N=(X-1)R_3-4RQ_0\). When \(\kappa\ne0\), the actual cross read at 12 has \(U_{A,12}\ne0\), so cannot be a raw \(u\)-peer. The distinct 11/12 clocks and \((VA)D=0\) give \(A_{12,11}=0\), and the next cross read rules out a raw \(u\)-peer at 11 as well. Both \(U_AA\)-reads are zero, and the other three proper sites \(t,c,d\) are unmarked with \(N=0\). At a crossed living \(y\) the actual mark is \(N(y)=-4\chi(y-t)Q_0(y)\); a crossed raw offhost \(e\) gives \(R_3(e)=0,\ \chi=R(e)/(e-t)\). Two such raw sites would force \(R(t)=0\).

* **Two marked proper sites \(y,z\).** Let \(I\) be quadratic interpolation at \(t,c,d\), \(B=I((X-t)\phi)\), \(A_0=I(\phi)\). Since \(30R_3/(X-1)=I(\phi R)\), each \(v=y,z\) gives
  \[
    [B(v)-\phi(v)(v-t)]k_0+\phi(v)(v-t)\chi=[A_0(v)-\phi(v)]/8 .
  \]
  Solve this unit system and recover \(u=t+1/(8k_0)\).
* **One marked proper \(y\), one raw \(e\).** With \(L_{ty}\) the affine interpolant of \(\phi\) at \(t,y\), the same secant as above gives \(30R_3/[(X-1)(X-e)]=R(t)L_{ty}/(t-e)\). The actual \(v=c,d\) rows give
  \[
     \phi(v)/(u-t)-L_{ty}(v)/(e-t)=[\phi(v)-L_{ty}(v)]/(v-t).
  \]
  Solve for the two reciprocals; \(\chi/k_0=(e-u)/(e-t)\). The fifth proper node is unmeasured here.
* **\(\kappa=0\).** The zero \(U_A,U_AA\) at 12 exclude both a raw \(u\)-peer and a second raw offhost root, so 12 is a fourth proper \(N\)-root. Let \(g\ne t\) be the omitted proper node and \(E(X)=\prod_{q\ne g}(X-q)/(1-q)\) over the four other proper nodes. The logarithmic derivative gives \(1/(1-u)-2=20-1/(1-g)\), so \(u=(20-21g)/(21-22g)\). Then \(N=-4R(1)Q_0(1)E\) and
  \[
     P_{\rm raw}=\frac{(X-u)P-(1-u)E}{(X-1)^2}
  \]
  is an exact quadratic quotient by the same derivative. Since \(U_A\) stops at 11, \(U_AA\) vanishes there. If 11 lives it is \(g\); otherwise it is raw offhost \(e\) (no further numerical-zero raw slot), with \(R_3(e)=0\) and \(P_{\rm raw}(e)=0\).

### The genuine head pair and its foreign-clock hull

The eleven nonzero \(h\)-pools exhaust the scalar classes: numerical zero at \(Y=1\), all five proper living sites, and five foreign labels including \(u\). Each proper site is the only active coordinate of its offhost fibre. Write the monic reflected foreign hull \((X-u)P_4(X)\); the paid moments \(hC^j\mathbf1=0\) for \(0\le j\le9\) give, by the one-dimensional Vandermonde kernel,
\[
 H_y=\frac{\Lambda}{(y-1)(y-u)P_4(y)\Pi_5'(y)},\qquad
 \Pi_5=D_5/132,\quad \Lambda\ne0
\]
at every proper \(y\). With \(\mathcal L_6\) the shifted Legendre polynomial, \(y(1-y)\Pi_5'(y)=-\mathcal L_6(y)/132\) there by its differential equation. The ordinary Lobatto weight is \(b_y=1/(42\mathcal L_6(y)^2)\): for \(K=X(X-1)D_5\), the degree-six Lagrange formula gives \(\int_0^1(K(X)-K(y))/(X-y)\,dX/K'(y)\), and the claimed value follows by exact remainder modulo \(D_5(y)\).

Here \(H_y=h_y\). The actual \(U_A/h\)-read gives \(H_y=\beta_y y(y-1)/(4[\delta\chi(y-t)-R(y)])\), \(\beta_y=b_y y\), with \(\delta=1\) for a mark and 0 otherwise. Substitution gives the values of \(P_4\) up to a nonzero common scale:
\[
       S_y=\frac{\mathcal L_6(y)}{y(1-y)}
                   \left[1-\frac{\delta\chi(y-t)}{k_0(y-u)}\right].
\]
Interpolate these five values in the two-living case, or four such values and \(P_4(e)=0\) in the mixed case; \(e\ne u\) is foreign by the offhost scalar class. With \(\kappa=0\), use unmarked \(S_q\) at the four nodes \(q\ne g\). Living 11 gives \(H_gR_3(g)=-\beta_gM(g)\), hence the remaining value \(S_g=\mathcal L_6(g)[1-(1-u)E(g)/(P(g)(g-u))]/[g(1-g)]\). For raw 11 instead use \(E_0(e)L_3(X)-L_3(e)E_0(X)\), with \(E_0=\prod_{q\ne g}(X-q)\) and \(L_3(q)=S_q\) the cubic interpolant. This gives the four values up to the unit \(E_0(e)\ne0\) and the required foreign root \(e\), keeping the whole quadratic \(P_{\rm raw}(e)=0\).

For the genuine first-two calibration, use the same chronological \(U\)-quotient \(\pi,B,\epsilon,\omega\) as in the nonzero-head proof. No clock-local row can annihilate \(\pi E_6\), since the clock-respecting pullback would be nonzero and local in \(W\). The seven scalar classes \(P_6\) inject modulo \(U\), so choose the first three **distinct seeded nonzero** clocks \(a,b,c_*\). On all reads through the third, the true Hermite residuals \(\mathcal T(P')\), \(\deg P\le6,\ X^2\mid P,\ P'(a)=P'(b)=0\), read as \(\epsilon P\) by strictness: each earlier nonzero seed is at \(0,a,b\). Their three values are independent by the Hermite root multiplicities \(2+2+2+1>6\), so these are a basis of \(\pi F_6\). A zero seed, zero-clock repeat or repeat of a visible label in that prefix would give a forbidden local annihilator, using that every projected scalar column also has seeded scalar reads. Thus \(a,b\) are the first two actual retained reads after origin. Here \(F_4\subset U\) by \(CF_4\subset F_5,\ Cw\notin F_5\); the same invariant lag gives \(f_3=2,f_4=3\) and literal duplicate rows are forbidden by the width-18 floor. The [actual calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md) gives head ratios \(1,k\) with \(k=(b/a)^3(6(b/a)^2-15b/a+10)\ne0\). The marker \(Q_1=qC,\ q\ne0\), then gives \(\omega/\epsilon=D_5(C)/q\) at those reads, both foreign.

It follows that the monic forward hull \(F\) proportional to \((1-X-u)P_4(1-X)\) vanishes at the distinct \(a,b\), and the actual head equation is \(a^5D_5(b)-b^3(6b^2-15ab+10a^2)D_5(a)=0\). In the [same runner](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-numeric-nonproper-raw17` checks the six two-living, twelve mixed, four zero-\(\kappa\) living-11 and four zero-\(\kappa\) raw-11 roles, with the five distinct proper reductions \(7,21,57,93,107\bmod113\). Solving, interpolation and leading coefficients are units in each role. In the raw-11 case the leading coefficient of \(P_{\rm raw}\) is a unit, and that of the hull is inverted by its nonzero norm in \(A=\mathbb F_{113}[e]/(P_{\rm raw})\); otherwise \(A=\mathbb F_{113}\). Thus all recovered coordinates are integral at an extension of the same split place.

In \(A[X]/(F)\) take the padded degree-\((4,4)\) resultant in \(Z\) of the exact polynomial quotients
\[
 \frac{F(Z)-F(X)}{Z-X},\qquad
 \frac{X^5D_5(Z)-Z^3(6Z^2-15XZ+10X^2)D_5(X)}{Z-X}.
\]
The physical distinct pair must kill both before reduction, so reductions that coincide are not discarded. The multiplication determinants of this resultant have respective nonzero products \(95,65,72,44\bmod113\), forbidding the pair in every role, including the full quadratic coefficient algebra. This excludes raw 17 at nonproper \(u\), completing the physical 17/18 exclusions **only in this guarded numerical-zero two-local phase**. The following sections treat the two backward-new hosts.


## First backward-new numerical-zero host: rows 14/13 cannot be distinct

**Scope.** Keep the guarded concentrated numerical-zero two-local phase above, with the second host now the first new active reflected clock after \(1,Y_{17},Y_{18}\) in actual backward order. It is physical 14 as verified below. We exclude distinct physical 14/13 clocks, whether 17 lives or is raw. The repeat is treated next; the second-backward-new host is treated separately below.

### Earn the actual crossed reads

Write \(s=Y_{14}\), \(\beta=bY,\ h=2\beta A-\beta Y,\ D=AY-YA-A^2\), and \(r_a=e_{16}^*-e_1^*\). Normalize \(r_s\) by \(W=hP_3+\mathbb R(r_a-r_s)\), \(L_6=hP_4+\langle r_a,r_s\rangle\). By the original numerical-zero ledger, \(h\odot U=0\), all eleven effective \(h\)-pools exhaust the scalar classes, and no literal \(U\)-axis occurs after physical 6. Every nonterminal offhost stage after 6 is at the only non-\(U\) coordinate of its fibre and individually active; there are no further such coordinates at \(a\) after 6 apart from 15/16. At \(s\), an active coordinate gives a nonzero scalar class and hence \(H_s=h_s\mathbf 1_s\ne0\). If \(s\) is nonproper, its raw fibre after removing the inert terminal (when \(s=0\)) has \(U_s=\ker h_s\cap\ker r_s\); at most two raw coordinates are active by \(h\odot U=0\). If \(s\) is proper, there is one living site and \(U_s\) is the raw kernel of \(r_s\). A single active raw \(h\)-coordinate in this latter case makes \(r_s|_{\rm raw}\) supported on that coordinate, since it spans the raw annihilator of \(U_s\).

The true first and second primitives are
\[
 V=(Y-1)[\beta(Y-\tfrac12)+\mu h],\qquad
 U_A=VA=\beta L+h(Y-1)R,\qquad U_AA=\beta M+hR_3+\lambda(r_a-r_s),
\]
where \(L=X(X-1)^2/4,\ M=XQ_0,\ P=120Q_0=X(6X^2-15X+10)\), \(R\) is affine, \(R_3\) at most cubic with \(R_3(1)=0\), and \(\lambda\ne0\) by the paid inlet test. The row \(V\) stops at 14. The three true inlet moments give \(\beta_{17}/h_{17}=K(2t-1),\,\beta_{18}/h_{18}=K(2u-1)\), \(K\ne0\), and \(\mu=-K(2u-1)(2t-1)/2\). In particular, if 17 is raw, \(t=1/2\) even when \(u=0\); if it lives, both \(u,t\) are proper nonmidpoints. The true calibration also gives
\[
 4R(t)=t-1,\quad
 4R(u)=-\frac{(2t-1)u(u-1)}{t(1-2u)},\quad
 R'(1)/R(1)=1+\frac{ut}{(1-u)(1-t)}.
\]
For \(D_2=4(X-\tfrac12)R-\mu X(X-1)\), the two true zero \(V,U_A\)-reads at \(u,t\) give \(D_2=\Delta(X-u)(X-t)\), \(\Delta\ne0\): test \(1/2\) when \(\mu\ne0\), otherwise use \(R(t)\ne0\). At any active off-pole zero \(U_A\)-read with new clock \(x\ne u,t\), the actual identity \(xV_x=-h_xD_2(x)\) shows \(x\ne0\) and \(V_x\ne0\). Raw reads are not thereby silent in \(V\) when \(\mu\ne0\).

By strictness \(U_A=U_AA=0\) at physical 14. This site cannot be another \(a,u,t\) by the fibre ledger. It cannot be a silent new site: an offhost site is active, a silent raw host site also has \(r_s=0\) from the second primitive, hence is a forbidden literal \(U\)-axis, and a silent living host site gives \(\beta L\ne0\) since its clock is proper. This makes \(s\) the first backward-new label at physical 14 with \(h_{14},V_{14}\ne0\).

The genuinely paid \(VD\in W\) loses the accessory by testing the inlet \(v\), since \(Dv=0,\ hv=0,\ (r_a-r_s)v\ne0\). Its cubic multiplier vanishes at the four active clocks \(1,u,t,s\) by support. Thus \(VD=0\). If \(d=Y_{13}\ne s\), it is a fresh active offhost by the ledger, and the strict \(VD_{13}\)-read gives \(A_{14,13}=0\). Hence \(U_{A,13}=0\) and \(V_{13}\ne0\), and \(U_AA\) vanishes through the suffix starting at 12. A raw zero \(U_A\)-read at any of \(u,s,d\) forces \(R\) to vanish at that clock, so at most one of those three reads is raw. A raw offhost cannot have a proper clock: the required living coordinate already occupies its unique non-\(U\) slot.

Put \(N=(X-1)R_3-4RQ_0\), a polynomial of degree at most four. We will use one veto repeatedly: four distinct unmarked \(N\)-roots, each a genuine zero \(U_A,U_AA\)-read with no second-primitive accessory, are impossible. Indeed \(N(1)\ne0\), \(N'(1)/N(1)=R'(1)/R(1)-2\). If one root is raw, cancel the unique raw \(R\)-root in that derivative, leaving positive proper reciprocals summing to \(-2\). Otherwise all four are proper and \(u,t\) live in the uses here: reductions at five give \(4/3\) on the root side and \(-1+ut/[(1-u)(1-t)]=0\) on the calibration side. This uses \(D_5\bmod5=2(X-3)^5\), so all proper labels are integral with \(1-x\) a unit. The identity \(N(x)=0\) at an unmarked read is obtained from the two weighted primitives without dividing \(x\) (in particular a raw reflected unit is allowed).

If \(\rho=r_{s,14}=0\), the zero reads at \(u,t,s,d\) give that forbidden unmarked quadruple. Thus \(\rho\ne0\). The unique \(L_6\)-line supported through 12 is
\[
 Z=r_s-\rho h B_s^*(Y)/h_{14},\qquad
 B_s^*(X)=\frac{(X-1)(X-u)(X-t)(X-d)}{(s-1)(s-u)(s-t)(s-d)} .
\]
Indeed the five \(h\)-labels of the suffix \(13,\ldots,18\) and the independent \(a\)-contrast give rank six; \(r_s\) is read there only at 14. At any actual 11/12 site at a new offhost clock this line has nonzero read; for a silent raw \(s\)-peer use its nonzero \(r_s\)-read, and for an active peer use \(Z_i=-\rho H_s/h_{14}\) (both \(h_s,r_s\) are supported on the two active or mixed sites in that case). In the proper mixed case with raw 14 the same formula holds at its sole living \(s\)-peer even if that living \(h\)-read is zero.

Both \(VYD,U_AD\in L_6\) by the paid \(4+7=11\) zero-model step \(D:E_5\to F_7\) and \(DT=0\). The former stops at 12 by \(A_{14,13}=0\); the latter stops at 11 since \(U_A\) stops at 12. As \(Z_{12}\ne0\), this proves \(VYD=\kappa Z,\ U_AD=0\). At 12 put \(x=Y_{12}\). The weighted two-tap identity from \(VD=0\) gives \((VYD)_{12}=(x-s)(x-d)U_{A,12}\). If \(\kappa=0\) and \(x\ne s\), it is an offhost unmarked root: \(u,t,d,x\) give the veto. If \(x=s\), a zero \(U_AA\) read requires an actual mixed \(s\)-pair with a nonzero \(U_{A,12}\): if 14 lives, 12 is raw with nonzero \(h\) (else it is a literal \(U\)-axis), and \(R(s)\ne0\); if 14 is raw, \(R(s)=0\), so a living 12 has \(\beta L\ne0\), while a second raw 12 is impossible. In the latter raw-raw attempt at a nonproper host, the second \(h\)-silent coordinate is a literal \(U\)-axis, or the two active coordinates would have equal \(r_s/h\) ratios by the two zero \(U_AA\)-reads, contradicting \(r_s\mathbf1_s=0, H_s\ne0\). At a proper host the sole active raw slot is already spent. In a true mixed pair no further \(s\)-site is available after 6. The \(VD_{12}\)-read gives \(A_{13,12}=0\). At 11, \(U_AD=0\) now gives \(A_{12,11}=0\) since \(Y_{11}\ne s\) and \(U_{A,12}\ne0\). The same two-tap identity at 11 (the row-12 tap vanishes regardless of \(V_{12}\)) gives \(U_{A,11}=0\); \(U_AA\) also vanishes there. The new unmarked root at 11 again gives the veto with \(u,t,d\).

Hence \(\kappa\ne0\); 12 is new offhost with \(U_{A,12}\ne0\), and \(U_AD=0\) gives \(A_{12,11}=0\) because a repeat of this offhost clock is unavailable. The identity at 11 and \(Z_{11}\ne0\) rule out \(Y_{11}=s\) as well. Both sites are genuine new, offhost crossed reads with \(U_AA=0\). **Here \(s\) is itself a receiver.** Dividing \(B_s^*\) by the actual \((x-s)(x-d)\) gives
\[
  U_A/h=\chi(x-1)\Psi(x),\qquad \Psi(x)=\frac{(x-u)(x-t)}{x-s},\qquad \chi\ne0 ,
\]
not the polynomial used for a physical-17/18 host.

### One exact selector with the receiver mark

Let \(H=30R_3/(X-1)\), \(\phi=P/(X-1)^2\), \(Q=(X-u)(X-t)\), \(B=(X-s)R\). At the actual unmarked \(u,t,d\), \(H=\phi R\), including a raw zero where both sides vanish. At a crossed proper \(y\), \(H(y)=\phi(y)(R(y)-\chi Q(y)/(y-s))\). A crossed raw \(e\) gives \(H(e)=0,\ B(e)=\chi Q(e)\). The quotients are on genuine distinct clocks with \(x\ne1\).

**Living 17.** The two known proper clocks \(u,t\) determine \(R\) up to the explicit nonzero scale \(4t(1-2u)(t-u)\); use
\[
 R_n(X)=t(1-2u)(t-1)(X-u)-(2t-1)u(u-1)(t-X).
\]
Scale \(H,\chi\) with it. If \(s\) or \(d\) is raw, it is the unique root of \(R_n\); otherwise they are proper. Interpolate \(H\) at \(t,u,d\). The cases are:
* Two raw crossed sites: \(B-\chi Q\) is a nonzero quadratic (test \(t\)) proportional to \(H\), so \(\phi(u)(t-s)-\phi(t)(u-s)=0\). If \(d\) was raw this case is already impossible, since \(H\not\equiv0\) has its root \(d\) and no room for two other raw roots.
* Two living crossed sites: compare the two linear \(\chi\)-rows \(\phi(y)Q(y)\chi=\phi(y)B(y)-(y-s)H(y)\). At least one of \(s,d\) was raw (else six proper living clocks); with raw \(s\), that clock cannot be proper here (it would still require its own living site).
* Mixed \(e,y\): on \(H(e)=0\), eliminate \(\chi\) without dividing any unknown residue value, and divide the true \(e\ne y\) factor to obtain
  \[
    \phi(y)\frac{B(y)Q(e)-Q(y)B(e)}{e-y}
       +(y-s)Q(e)\frac{H(e)-H(y)}{e-y}=0.
  \]
  Both quotients are exact polynomials. Before division add \((y-s)H(e)Q(e)\) to the unsaturated elimination so the displayed numerator vanishes identically at \(e=y\). Use the padded degree-\((2,3)\) resultant with \(H(e)\); no assumption that either padded degree is attained by a candidate.

**Raw 17.** The offhost \(u\) is nonproper and \(R=k_0(X-u)\), \(t=1/2\), so \(s,d\) both live. The actual \(H\) is \(R L_{td}\), with \(L_{td}(t)=\phi(t),\, L_{td}(d)=\phi(d)\) affine. At most one more raw crossed site can occur. Cancel \(X-u\) only at the distinct actual reads: the two-living case compares the two equations
\[
   (y-s)[\phi(y)-L_{td}(y)]=(\chi/k_0)\phi(y)(y-t).
\]
In the mixed case \(L_{td}(e)=0,\ \chi/k_0=(e-s)/(e-t)\), hence the second linear equation in \(e\) is \(L_{td}(y)(e-t)(y-s)=\phi(y)(s-t)(y-e)\). No head-hull projection or unknown raw clock reduction is needed in these two tests.

**Exact place and completeness.** At 181 the proper roots split distinctly as \(52,81,91,101,130\), midpoint \(91\); their leading coefficient and differences from 1 are units. The affine \(R_n\) leader and \(R_n(t),R_n(u)\) are units in every ordered nonmidpoint pair role. Complement is detected exactly by symmetry and the distinct split roots. In a complementary role the \(R_n\)-root is the midpoint, so a true unmarked proper \(s\) or \(d\) with a living read cannot be the midpoint. A raw \(d\) is offhost, so this complementary branch is impossible. For the other \(R_n\)-roots the checker confirms that each noncomplementary residue is outside the proper set; thus no modular coincidence discards a raw-root/actual living role. Apart from these structural restrictions all role assignments are tested. The [shared exact replay](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-numeric-first-backward-new-distinct`, gives:

| 17 status | 14/13 roles | Crossed roles | Count / product mod 181 |
|---|---|---|---:|
| Living | both living | both raw, mixed | 56 / 121, 56 / 102 |
| Living | raw / living | both living, both raw, mixed | 24 / 165, 32 / 135, 56 / 117 |
| Living | living / raw | both living, mixed | 24 / 13, 48 / 65 |
| Raw | both living | both living, mixed | 12 / 95, 24 / 87 |

All tests are on coefficient rows, with only known proper differences and the verified \(R_n\) leader inverted. In particular a true raw \(e\) may be nonintegral and no residue for it is chosen: a nonzero padded resultant or constant/linear determinant contradicts the characteristic-zero kernel before any putative reduction of \(e\). Only the distinct 14/13 first-backward-new branch is excluded; the repeated boundary has a different \(L_6\) prefix line.

## First backward-new numerical-zero host: the repeated rows 14/13

**Scope.** Keep the same guarded concentrated numerical-zero two-local phase and first backward-new host \(s=Y_{14}\), with the true cut and four-unmarked-root veto above, but suppose \(Y_{13}=s\). This uses a genuine extra degree-six row and excludes the repeat for either status of 17.

### The true repeated cut and its grade-six extra row

As before \(h_{14},V_{14}\ne0\), \(VD=0\), and \(U_AA\) vanishes at 13 and 14 by strictness. These two same-clock sites must be mixed. If both were raw at a proper host, the active raw 14 would consume the one raw slot outside \(U\); an additional raw axis silent under \(h,r_s\) is a literal \(U\)-axis. If both were raw at a nonproper host, a silent second site is likewise a literal \(U\)-axis by \(U_AA=0\); two active sites would have the same \(r_s/h\) ratio by their two zero \(U_AA\)-reads, contrary to \(r_s\mathbf1_s=0,\ H_s\ne0\). Two living sites are unavailable after concentration. Thus \(s\) is proper, the raw member is active, \(r_s\) is supported just on this pair with opposite nonzero coefficients, and no further \(s\)-site after 6 survives the core. If 14 lives, its zero \(U_A\)-read forces \(R(s)\ne0\), so raw 13 has \(U_{A,13}\ne0\). If 14 is raw, \(R(s)=0\), so living 13 has the same nonzero \(U_{A,13}=\beta_{13}L(s)\). Physical 12 and 11 give new active offhost labels \(x,y\), distinct from all \(1,u,t,s\) and from each other by the true offhost census.

On the physical suffix 13–18, the four distinct active \(h\)-clocks \(1,u,t,s\) and the two independent \(a,s\) contrasts give rank six for \(L_6\): at \(a\), raw15 is active and \(r_a\) reads 16 but not 15; at \(s\), the mixed pair gives an independent contrast since \(H_s\ne0\). The unique paid sixth prefix line through 12 is \(h(Y-1)(Y-u)(Y-t)(Y-s)\). The same \(4+7=11\) pairing puts \(VYD,U_AD\) in \(L_6\) through 12: \(D_{14,13}=0\) since the two clocks agree, and \(U_A\) stops at 13. At 12 the former is \(s(VD)_{12}=0\), because all contributing \(V\)-sites above 12 have clock \(s\). Therefore
\[
 V_sD=0,\qquad V_s=V(Y-s),\qquad U_AD=\eta h(Y-1)(Y-u)(Y-t)(Y-s).
\]
At the actual cut \(x=Y_{12}\), \(VD=0\) gives \(U_AA=(x-s)U_A\), and \((U_AD)_{12}=(x-s)(U_AA)_{12}\). At \(y=Y_{11}\), the genuine \(V_sD\)-read gives \((x-s)V_{12}(y-x)A_{12,11}=0\). Hence \(V_{12}A_{12,11}=0\) whether the source is raw or living. It follows both that \(V_s A\) stops at 10 and that \(U_AA=(y-s)U_A\) at 11, using \(VD=0\) and \(VY A=sVA\) there. If \(V_{12}\ne0\), the actual tap \(A_{12,11}=0\) is earned, and then \((U_AD)_{11}=(y-s)(U_AA)_{11}\) as well. This last mark need not follow when \(V_{12}=0\).

In fact \(\eta\ne0\). If zero, then \(U_A=U_AA=0\) at 12, so \(U_{A,13}\ne0\) forces \(A_{13,12}=0\). At 11, \(U_AD=0\) now forces \(A_{13,11}=0\), since \(Y_{11}\ne s\) and the only other later \(U_A\)-read is zero. Thus \(U_AA=0\) at 11 too, so \(U_A=0\) by the true \(U_AA=(y-s)U_A\) just proved. This would give the forbidden four unmarked roots \(t,u,x,y\).

For a polynomial \(P\), use the weighted primitive \(\mathcal J P(y)=y^{-1}\int_0^y vP(v)\,dv\). Write
\[
 M=\mathcal J L=yQ_0,\quad M_1=\mathcal J M,\quad
 J=(Y-s)L-M,\qquad J_2=(Y-s)M-2 M_1.
\]
These are exactly the first and second weighted primitives of \((Y-s)(Y-1)(Y-\tfrac12)\): \(\mathcal J(YP)=Y\mathcal J P-\mathcal J^2P\) by integration by parts. The new row is the **actual** \(V_s A^2\), of absolute cost six. Its correction from \(\beta J_2(Y)\) annihilates \(E_5+\mathbb RT\): pair cost \(6+5=11\), use the two true primitives of the scalar model (ordinary order), and the \(\mu h(Y-1)(Y-s)A^2\) correction kills \(E_5\) since \(A^2E_5\subset E_7\) and the two marks land in \(E_9\) killed by \(h\); both rows kill \(T\). Thus
\[
                 V_s A^2=\beta J_2(Y)+hG(Y)+\lambda_a r_a+\lambda_s r_s,\qquad \deg G\le4 .
\]
Since \(V_s A\) stops at 10, this row is zero from 10 onward. The raw15 read gives \(G(1)=0\), so \(K=G/(X-1)\) is cubic at most. At the complete \(s\)-pool both actual mixed reads of \(V_s A^2\) and \(U_AA\) vanish; other \(s\)-sites are literal raw \(U\)-axes, silent under every term in these weighted rows. The local contrast cancels in the pool. At each offhost \(z=u,t,x,y\) use its literal zero \(V_s A^2\)-read. In particular at each raw such read \(K(z)=0\). This is an additional genuine cost-six calculation, not a bound on \(L_7\) or an assertion that the first advance alone adds a constraint.

### Scalar rules and known pivots

Use \(\phi=120Q_0/(X-1)^2,\ H=30R_3/(X-1),\ Q=(X-u)(X-t),\ B=(X-s)R\). At \(t,u\) we have \(H=\phi R\), and at the pooled \(s\) the zero \(U_AA\) gives \(H_sR_3(s)=-\beta_s M(s)\). Thus
\[
 K(s)=J_2(s)H(s)/(30M(s)).
\]
Here \(H_s=h_s\mathbf1_s\) is the physical pool, distinct from the polynomial \(H\). At a marked site \(z\) (always \(x\), and \(y\) when \(A_{12,11}=0\)), the true identities give \(U_A/h=\eta (z-1)Q(z)/(z-s)\) and \(U_AA=(z-s)U_A\). A marked raw \(e\) gives \(B(e)=\eta Q(e),\ H(e)=30\eta Q(e)\). At a marked living \(z\), elimination gives
\[
 H(z)=\phi(z)R(z)+\eta Q(z)\left[30-\phi(z)/(z-s)\right],\qquad
 K(z)=\frac{4J_2(z)}{z(z-1)^2}\left[R(z)-\eta Q(z)/(z-s)\right].
\]
The latter value also holds at the living unmarked \(u,t\), where \(Q=0\). If \(V_{12}=0\) and we do not know the second tap, the **actual** \(U_AA=(y-s)U_A\) instead gives
\[
                K(y)J(y)=(B(y)-H(y)/30)J_2(y)
\]
at living \(y\), or \(K(y)=0,\ H(y)=30B(y)\) at raw \(y\). At \(x\), the true \(D_2=\Delta Q\) relation gives
\[
          x V_x/h_x=Q(x)\,[4(x-\tfrac12)\eta/(x-s)-\Delta],\qquad
          \Delta=2R(1)/[(1-u)(1-t)] .
\]
In particular if 17 lives, \(\mu\ne0\) and a raw 12 has \(V_{12}=\mu h_{12}(x-1)\ne0\). In the branch \(V_{12}=0\), 12 is therefore proper, \(x\ne1/2\), and \(\eta=\Delta(x-s)/(4(x-\tfrac12))\). If 17 is raw, \(\mu=0\), \(t=1/2\), and \(V_{12}=0\) holds exactly when 12 is raw.

### Living 17: the three inventories

Scale \(R,H,K,\eta\) by the common tail-calibration factor \(4t(1-2u)(t-u)\), using the same \(R_n\) as in the distinct proof. Real \(u,t\) are distinct proper nonmidpoints.

* **Two raw crossed reads.** The tap is zero by \(V_{12}\ne0\), and \(H-30\eta Q\) and \(B-\eta Q\) are nonzero quadratics sharing the two distinct raw roots (test \(t\)). Their proportionality at \(t,u\) gives \(\phi(u)(t-s)-\phi(t)(u-s)=0\), since \(R(t),R(u)\ne0\). The exact role product is nonzero.
* **Two living crossed reads.** If the tap is zero, the four quadratic values \(H(u),H(t),H(x),H(y)\) solve for \(\eta\) by their degree-two interpolation test. The coefficient of \(\eta\) is a verified unit at the chosen place in every role. If \(V_{12}=0\), instead use its displayed formula for \(\eta\), the three values at \(t,u,x\) for \(H\), and the true \(J(y)\)-equation for \(K(y)\) (whose \(J(y)\) is a verified unit). In both alternatives the five values \(K(t),K(u),K(x),K(y),K(s)\) contradict cubic interpolation.
* **Mixed \(e\) raw, \(z\) living.** When the tap is zero, put \(H_*=H-30\eta Q,\ B_*=B-\eta Q\); both vanish at \(e\). Divide \(X-e\) in their affine quotients and compare at \(t,u,z\), using \(g(v)=\phi(v)/(v-s)\). The actual \(e\ne z,t,u\) yields
  \[
   A_0(u-e)+C_0(t-e)=0,\quad
   A_0=(g(t)-g(z))B(t)(z-u)/(t-u),\quad
   C_0=(g(u)-g(z))B(u)(z-t)/(u-t).
  \]
  The leader \(A_0+C_0\) and the reconstructed \(Q(e)\) are units at the split place. Thus recover \(e\), \(\eta=B(e)/Q(e)\), and \(H_*\) by interpolation on \(t,u,e\). The five cubic values \(K(t),K(u),K(z),K(s),K(e)=0\) are impossible by a matrix determinant (no division by \(e-s,e-z\) at a residue place). When \(V_{12}=0\), \(x\) lives and \(y=e\) is raw. Reconstruct \(\eta,H,K\) from \(x,t,u,s\) as above; \(H(e)-30B(e)=K(e)=0\) is excluded by the padded \((2,3)\) resultant. Neither degree is assumed attained nor any raw residue chosen in this last branch.

### Raw 17: cancel the genuine affine root

Here \(R=k_0(X-u)\), \(t=1/2\), \(u\) is raw nonproper, and \(H=R L_1\) with \(L_1\) affine and \(L_1(t)=\phi(t)\). Also \(K(u)=0\) by the new actual row, so \(\widehat K=K/R\) is quadratic at most. These are exact polynomial divisions from actual raw reads, including \(u=0\). Let \(r=\eta/k_0\).

* If both 12 and 11 are raw, \(U_AA=(z-s)U_A\) at both gives \(H(z)=30B(z)\). This equation also holds at \(u\). Thus the degree-two polynomials \(H\) and \(30B\) agree identically; their value at \(t\) gives \(s=t-\phi(t)/30=7/30\). This is not a proper root (the proper labels are integral at five).
* If both live, \(V_{12}\ne0\) earns the zero tap. The two equations
  \[
     L_1(z)=\phi(z)+r(z-t)[30-\phi(z)/(z-s)]
  \]
  and \(L_1(t)=\phi(t)\) solve for \(r,L_1\) by a unit-leading affine interpolation test. At each \(z=t,x,y\),
  \(\widehat K(z)=4[1-r(z-t)/(z-s)]J_2(z)/(z(z-1)^2)\), with the mark term zero at \(t\); at \(s\) the pooled value is \(J_2(s)L_1(s)/(30M(s))\). The four values contradict quadratic interpolation.
* If 12 lives and 11 is raw \(e\), the same zero tap gives \(r=(e-s)/(e-t)\) and \(L_1(e)=30(e-s)\). Substituting the affine interpolant of \(L_1(t),L_1(e)\) into the true living \(x\)-equation and canceling \(e-x\ne0\) gives \(\phi(t)(x-s)=\phi(x)(t-s)\), excluded directly.
* If 12 is raw \(e\) and 11 lives at \(y\), allow a nonzero \(A_{12,11}\). At raw 12, the true \(H(e)=30B(e)\) gives the affine \(Z_1=(X-s)-L_1/30\) a root \(e\), and \(Z_1(t)=7/30-s\ne0\). The new \(K(e)=0\) makes \(A_1=\widehat K/Z_1\) genuinely affine. At \(s\) its pooled value gives \(A_1(s)J(s)=J_2(s)\), because \(J(s)=-M(s)\). At \(t\) the unmarked ratio gives the same equation since \(J(t)=L(t)Z_1(t)\). At \(y\) use the actual \(U_AA=(y-s)U_A\) equation, which gives \(\widehat K(y)J(y)=Z_1(y)J_2(y)\). The sole root of \(Z_1\) is the raw \(e\), so \(Z_1(s),Z_1(t),Z_1(y)\ne0\). The resulting three equations for affine \(A_1\) are inconsistent; multiply by the \(J\)-factors in the coefficient test, thereby not assuming their invertibility at a mark.

### Exact scope of the arithmetic

At 181 the same five proper roots split distinctly as \(52,81,91,101,130\), midpoint \(91\). Use all ordered roles with \(u,t\) distinct nonmidpoints if 17 lives and with \(t=91\) otherwise. In the \(V_{12}=0\) living-17 branch exclude \(x=91\) for the real \(\Delta\)-reason above. There is no omission based on a raw or proper site's residue other than these unit-leading label identifications. The [shared exact replay](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-numeric-first-backward-new-repeat`, checks the needed interpolation leaders and inverted factors before giving the following nonzero products:

| 17 | 11/12 inventory (mixed order described by 12 first) | count / product mod 181 |
|---|---|---:|
| Raw | both living | 24 / 42 |
| Raw | living/raw | 12 / 24 |
| Raw | raw/living | 12 / 12 |
| Living | both raw | 36 / 33 |
| Living | both living, actual tap zero or \(V_{12}=0\) | 72 / 177, 48 / 147 |
| Living | mixed, actual tap zero or \(V_{12}=0\) | 72 / 14, 48 / 60 |

The raw17 both-raw case used only the exact nonproper number \(7/30\). These cases exhaust the actual repeated 13 boundary in this first-backward-new chart (tap zero is proved whenever \(V_{12}\ne0\)). Together with the independent distinct-13 proof, this excludes the first backward-new second host in the guarded concentrated numerical-zero two-local phase. The second backward-new host is treated separately below.

## Exhaustion of the guarded numerical-zero two-local inlet

The preceding sections eliminate the hosts \(u=Y_{17},t=Y_{18}\), and \(Y_{14}\). To finish the host inventory, suppose the second local host \(s\) is none of those three. This does not presume that \(s\) is individually \(h\)-active. The original eleven-pool ledger and \(h\odot U=0\) only use the two local lines and the actual extra head feature at numerical zero, not the location of \(s\). A raw silent \(s\)-read after 6 with \(U_AA=0\) must have \(r_{s,i}=0\) by the true accessory coefficient. Its literal anchored raw axis kills \(W\), belongs to true \(E_6\) and is pure by scalar separation. As its clock mark is pure too, the pure clock preimage puts it in \(F_5\), then \(U\) by locality, contrary to the detected \(U\)-prefix. A silent living \(s\)-read cannot have \(U_A=0\) since \(\beta L\ne0\) at a proper clock.

At physical14 the strict zero \(U_A,U_AA\)-reads give a fresh active offhost \(d=Y_{14}\). The \(D_2\)-identity gives \(V_{14}\ne0\); the paid \(VD\) loses the accessory by the true inlet and vanishes at the four active labels \(1,u,t,d\), so \(VD=0\). At 13 the offhost \(d\) and the older tail labels cannot recur by the fibre ledger. The actual \(VD_{13}\)-read then forces \(A_{14,13}=0\), so \(U_A,U_AA=0\) at 13 and the silent tests make it fresh active. Unless its clock is \(s\), the four true zero reads at \(u,t,d,Y_{13}\) are all offhost and give the forbidden unmarked quadruple. Thus **\(s=Y_{13}\)** is the second backward-new clock. No farther or silent host needs a separate arithmetic check.

For this actual order \(d=Y_{14},s=Y_{13}\), the distinct receiver calculation applies without physically exchanging any rows. A zero \(\rho=r_{s,13}\) would again give the unmarked quadruple \(u,t,d,s\). Otherwise the true sixth line through 12 is \(Z=r_s-\rho h B_s^*(Y)/h_{13}\), with the same cardinal at \(s\) against \(1,u,t,d\), and \(VYD=\kappa Z,\ U_AD=0\) by the same support bounds. The actual weighted taps at 12 are \(P=V_{14}A_{14,12}\) at \(d\), \(Q=V_{13}A_{13,12}\) at \(s\). Then \(VD=0\) gives \((x-d)P+(x-s)Q=0\) and hence \((VYD)_{12}=(x-s)(x-d)U_{A,12}\). If \(\kappa=0\), a fresh offhost 12 is an impossible fourth unmarked root with \(u,t,d\); a repeat \(x=s\) must instead be the true mixed peer from its zero \(U_AA\)-read. That gives \(U_{A,12}\ne0\), kills **\(A_{14,12}\)** by \(VD=0\), and earns **\(A_{13,12}\ne0\)**. The mixed fibre has no further late site, so \(U_AD=0\) gives \(A_{12,11}=0\); the same two-tap read at 11 forces the forbidden fourth unmarked root there. Thus \(\kappa\ne0\); the two actual offhost crossings and \(A_{12,11}=0\) follow as before. Their model is exactly the receiver mark \((X-u)(X-t)/(X-s)\). The nine existing degree-padded checks distinguish the **host** \(s\) from the **other receiver** \(d\), not their physical order, and rule out this final distinct case. In particular no new scan or use of the repeated-first case is needed for the second-backward-new exit itself.

Consequently this guarded concentrated numerical-zero **two-local** inlet is impossible. Other numerical-zero phases and the unrestricted ERK12 stage interval are not covered.

**Remaining numerical-zero possibility.** Keep the same calibrated, wholly raw \(F_5\) two-escape hypotheses and the true numerical-zero 15/16 inlet, without prescribing the number of local lines. A living member \(j\) of that pair gives the nonzero local row \(e_j^*-e_1^*\in L_6\): the two scalar reads agree at zero, the true fifth pure reads vanish there, and both coordinates miss \(T\). This is the only possible nonliteral living zero, since two would give independent local rows at one clock. The [sixth-bank lemma](#two-clock-escapes-the-exact-sixth-bank-and-its-local-fibres) forces \(\tau\in V\) wholly raw, so the [same-clock concentration](#exactly-five-active-labels-the-first-living-zero-cannot-follow-a-raw-literal-origin) is available and leaves the living zero in the pair. The [exact-five ledger](#exactly-five-active-second-adjoint-labels-a-tight-raw-head-count) already rules out five active labels here; at six or more, the sixth-bank bound gives at most two local lines. The exclusion just proved therefore reduces any surviving inlet in this chart to **exactly one** local line, at numerical zero. That remaining case is excluded next.

## The guarded numerical-zero sole-local inlet is impossible

Keep the real strict width-19 aligned order-12 two-escape chart above, with the wholly raw \(F_5=U+\mathbb Rw\), invariant four-core \(U\) detected through physical 6 and generated by the clock-saturation of \(F_3\), and the true numerical-zero \(a=Y_{15}=Y_{16}=1\) inlet. Use the preceding reduction to exactly one local \(L_6\)-line and at least six individual-active \(h\)-labels. Signed concentration gives seven singleton living Lobatto pools: the only living zero is 16, raw 15 is \(h\)-active, 18 lives properly, and literal origin is raw. We use neither a second local line nor a wholly raw \(F_6\) or \(F_7\) hypothesis.

### The sole-local bank and true reverse positions

The sole local row is \(r_a=e_{16}^*-e_1^*\), annihilating \(E_5+\mathbb RT\). Write \(W=hP_3+\mathbb R s_0\), \(L_6=W+WY\). Express \(r_a=hP+s_0 Q\), \(\deg P\le4,\deg Q\le1\), \(Q\ne0\) (at least five active labels lie outside \(a\)). There are two possibilities:
* Constant \(Q\), absorbed into \(s_0\): \(s_0=r_a-hP_4\), with \(\deg P_4=4\) since \(W\) has no local row. Then \(L_6=hP_5+\mathbb Rr_a\). Use the selected row \(S=h\) and \(\ell=1\).
* Linear \(Q=Y-b\) after scaling: divide \(P=(Y-b)P_3+d\) and put \(S=s'=s_0+hP_3\), so \((Y-b)S=r_a-dh\). Here \(d\ne0\): otherwise \(b=a\) contradicts the nonzero \(r_a\) at \(a\), or \(b\ne a\) gives a two-clock \(W\)-row whose \(b\)-part would be another local line (or absent, making that row local in \(W\)). The canceled root \(b=a\) is impossible here: at \(a\) it would give \(r_a=d h_a\), contrary to \(r_{a,15}=0,\ h_{15}\ne0\). So \(b\ne1\), \(h_b=0\), \(L_6=hP_4+\langle S,r_a\rangle\), and \(\ell=X-b\).

The selected row \(S\) in either bank annihilates scalar monomials through degree ten and \(Y^j w\) through \(j=5\). In the constant bank pair \(s_0=r_a-hP_4\) with \(Y^6\mathbf1,Yw\): its nonzero fourth leading term adds the one missing moment to each of the two true \(h\)-ranges (degrees nine and four). In the reciprocal bank induct from \(S\mathbf1=Sw=0\) through \((Y-b)S=r_a-dh\), using the local \(r_a\)-reads and the same true \(h\)-ranges. The selected head pools are not all zero: otherwise each local \(w^x\) would kill \(h,s_0\) separately (in the linear case use the relation and \(r_aw^x=0\)), hence belong to \(E_6\), be pure by anchored raw scalar separation, belong to \(F_5\) by locality and the pure clock-preimage, and so be in \(U\). This would make \(w\in U\). There are therefore at least seven nonzero selected head pools and at least twelve nonzero selected scalar pools.

For \(f\in F_3\), \(h\odot f\in W\) by the actual \(2+3+6=11\) product. All its pools vanish since \(U\) is invariant and \(hU=0\). In the constant bank the degree-four multiplier is zero on at least eleven effective \(h\)-labels; in the reciprocal bank \((X-b)R_3-\lambda d\) vanishes at at least ten effective offpole labels and is identically zero. Here the nonzero effective \(h\)-pools follow from the selected twelve (in the linear bank only \(b\) can lose its pool, since \(r_a\mathbf1_a=0\)). In the constant case the local coefficient then vanishes by the origin read; in the linear case \(d\ne0\) forces both coefficients zero. Thus \(h\odot U=0\) by clock-saturation of \(F_3\).

The saturated bank of \(E_5+\mathbb RT\) has codimension one (the local line at \(a\)). In the saturated scalar-core bank \(\bigoplus_x\langle\mathbf1_x,U_x,T_x\rangle\), the only possible missing head feature is at a root of the affine terminal \(Q_1\). The feature must occur at \(a=1\): otherwise the local codimension-one count there gives \(U_a\) dimension \(n_a-2\), hence all raw axes apart from origin (since \(U\) misses literal origin and living 16), including raw15, impossible under \(h\odot U=0\). Therefore \(Q_1(C)=q_0 C\), \(q_0\ne0\). In fact at \(a\), \(U_a\) is exactly the space of the raw axes apart from 1 and 15: its dimension is \(n_a-3\) and it also misses active raw15. Thus no other \(a\)-read after 6 is available. The scalar-core bank has dimension 17, hence exactly twelve scalar classes modulo \(U+\mathbb RT\). All twelve are selected-effective. They consist of the six ordinary preterminal classes (numerical zero and five proper roots) and six foreign classes, including a possible raw unit class separate from \(T\). At every offpole fibre the scalar-core bank has full rank. A proper fibre has only its living non-core read; a foreign class has one non-core retained raw read, seeded and with nonzero scalar \(S\)-read. This forbids any offpole repeat after the detected core, even at a silent reciprocal site \(b\).

Use the [actual weighted calibration](erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic), with \(u=Y_{17},t=Y_{18}\). Its grade-three \(V=(Y-1)[\beta(Y-\tfrac12)+\mu h]\) stops at 14, and \(U_A=VA=\beta L+h(Y-1)R\), \(L=X(X-1)^2/4\). The shared inlet calibration gives \(D_2=4(X-\tfrac12)R-\mu X(X-1)=\Delta(X-u)(X-t)\), \(\Delta\ne0\), and \(R'(1)/R(1)=1+ut/[(1-u)(1-t)]\), \(R(1)\ne0\). Here \(U_AA=\beta M+hR_3+\lambda s_*\) is the true cost-five row, \(M=XQ_0,\ Q_0=X(6X^2-15X+10)/120\), and \(s_*=s_0\) or \(s'\) as above. Its accessory coefficient is nonzero by evaluating on the inlet \(v_0\) with \(h v_0=0,\ \beta v_0\ne0\), since \(U_AA\) vanishes on this support and \(M(1)\ne0\). In the two banks one can therefore write it and its predecessor as
\[
 U_A=\beta L+\sigma S(Y-1)\ell(Y) R(Y),\quad
 U_AA=\beta M+\sigma S\mathcal H(Y)+\lambda_a r_a,\qquad \deg \mathcal H\le4,
\]
with a common \(\sigma\ne0\): in the constant form \(\sigma=1,\ \mathcal H=R_3-\lambda P_4\), in the reciprocal form \(\sigma=-1/d,\ \mathcal H=(X-b)R_3-d\lambda\). The \(r_a\)-term in the first row vanishes by \(Y-1\). The actual zero raw15 read in the second gives **\(\mathcal H(1)=0\)**, since \(r_{a,15}=0\), \(S_{15}\ne0\). In the linear bank \(\mathcal H(b)=-d\lambda\ne0\).

At 14 strictness gives zero \(U_A,U_AA\). A silent offpole candidate would have to be \(b\): it is impossible if living by the nonzero \(\beta L\)-read and if raw by the nonzero \(\sigma S\mathcal H(b)\)-read. Thus \(c=Y_{14}\) is fresh active and \(V_{14}\ne0\) from the actual \(xV_x=-h_xD_2(x)\) at a zero \(U_A\)-read. The paid \(VD\in W\) loses its accessory by the inlet \(Dv_0=0\), even though the accessory is not localized; the cubic then vanishes on \(1,u,t,c\), hence \(VD=0\). The offpole no-repeat ledger makes \(d_*=Y_{13}\) distinct; \(VD_{13}=0\) gives \(A_{14,13}=0\) and actual zero \(U_A,U_AA\) at 13, so the same silent test and \(D_2\) give \(h_{13}V_{13}\ne0\). The suffix has five active labels \(1,u,t,c,d_*\) plus the independent local \(a\)-read (separate from the raw15 \(h\)-read), rank six for \(L_6\). Its unique true prefix line through 12 is
\[
           Z=S(Y-1)(Y-u)(Y-t)(Y-c)(Y-d_*).
\]
In the reciprocal case membership follows by division of the displayed monic degree-five mask by \(Y-b\) and \((Y-b)S=r_a-dh\). At physical 12 the line is nonzero: this is a new offpole class, its \(S\)-read nonzero even if it is \(b\). The paid \(VYD,U_AD\in L_6\) (absolute \(4+7=11\), \(DT=0\)) have support through 12 and 11 respectively, so \(VYD=\kappa Z,\ U_AD=0\). In particular actual 11/12 are **always distinct offpole**, before deciding \(\kappa\). This argument uses a single-local bank, not the two-host cardinal mask.

### The arithmetic-free zero-cross veto

Suppose \(\kappa=0\). At 12 the actual two-tap identity \((VYD)_{12}=(Y_{12}-c)(Y_{12}-d_*)U_{A,12}\) implies \(U_{A,12}=0\), so the silent test again makes 12 active and \(U_AA\) stops at 10. The five distinct offpole unmarked clocks in 17,18,14,13,12 are roots of
\[
       N(X)=(X-1)\mathcal H(X)-4\ell(X)R(X)Q_0(X),
\]
degree at most five, \(N(1)\ne0\). Here at most one raw read is possible: it must be the unique affine \(R\)-root \(q\), and these offpole active classes cannot repeat. Thus either the five unmarked clocks are all proper, or they consist of raw \(q\) and four proper, with an omitted proper \(g\) living by physical 11. The scalar identities at the unmarked rows use true \(U_A=U_AA=0\), without dividing a raw clock. Since \(\mathcal H(1)=0\), the logarithmic derivative is \(\ell'(1)/\ell(1)+R'(1)/R(1)-2\). If all five live, \(N\propto D_5\) and hence \((\ell R Q_0/D_5)'(1)=0\). If one is raw, cancel its reciprocal and get
\[
             \ell'(1)/\ell(1)-2=20-\frac{1}{1-g}.
\]
Equivalently \((\ell(X)(X-g)Q_0(X)/D_5(X))'(1)=0\). Both use \(D_5(1)=1,\ D_5'(1)=20,\ Q_0'(1)=-2Q_0(1)\).

Choose a true nonzero \(r_0\in E_5\) vanishing through 10, possible because \(\dim E_5=11\). Let \(P(C)\) be its scalar part, with \(P(0)=0\), and write \(r_0=P(C)\mathbf1+\zeta w\bmod U\). At actual living sites its read is \(P(C)\) by wholly raw \(F_5\). At the retained foreign early reads the zero condition gives \(P+\zeta\theta=0\), \(\theta(X)=D_5(X)/q_0\), from the true marker and the chronological clock-preserving \(U\)-quotient (the seed is nonzero and the terminal read is later). If a proper living \(g\) is also early then it is another root of \(P+\zeta\theta\). There are five such nonorigin constraints through 10: four \(U\)-pivots are already spent, and literal origin is a separate true anchor. Thus the reflected polynomial \(P(1-X)+\zeta\theta(1-X)\) is proportional to the product of those five labels. The scale is nonzero: a zero polynomial forces \(\zeta=0\) by the true anchor \(P(0)=0,\theta(0)\ne0\), then \(P=0\) and \(r_0\in U\), impossible. Also \(P\ne0\), since otherwise its early foreign zero reads force \(\zeta=0\).

Use the true supported pairings \(U_AA\,r_0=0,\ U_AA\,Ar_0=0\). The second is absolute cost \(5+6=11\), with \(Ar_0\) zero through 11. Their scalar densities with \(\beta\) are \(M=XQ_0\) and \(\mathcal J_\beta M=XB\), where \(\mathcal J_\beta f=x^{-1}\int_0^x v f(v)\,dv\) and \(B=X^2(5-6X+2X^2)/240\). This uses the true scalar model of \(Ar_0\) in the paid pairing, **not** any assumption that its individual living reads are scalar or \(F_6\) wholly raw. Only the proper nodes contribute to the final sums (anchor eliminates living zero at 16, \(\beta\) eliminates terminal).

For each proper \(y\), \(H_y=S_y\mathbf1_y\) is its actual living \(S\)-read and equals \(\Lambda/[(y-1)D_5'(y)T_6(y)]\), \(\Lambda\ne0\), by the one-dimensional scalar moment kernel on twelve effective pools; \(T_6\) is the monic foreign hull. The upper-case \(F\) in the following moment sums denotes either \(Q_0\) or \(B\).

* **All five proper in the cutoff.** 11 is a new raw foreign \(e\); the five early retained labels are foreign, with hull \(Q_5\), and \(T_6=(X-e)Q_5\). At every proper \(y\), \(P(1-y)\) is proportional to \(Q_5(y)\), and the actual \(U_A=0\) gives \(\beta_y/H_y=-4\sigma R(y)\ell(y)/[y(y-1)]\). Thus the two moments give
  \[
      \sum_{y\in D_5^{-1}(0)}
      \frac{\ell(y)R(y)F(y)}{(y-1)^2(y-e)D_5'(y)}=0.               \tag{1}
  \]
* **One raw \(q\), with \(g\) living through 10.** Now four early foreign reads and \(g\) give \(P(1-y)\) proportional to \((y-g)Q_4(y)\). The foreign hull is \(T_6=(X-q)(X-e)Q_4\) with 11 raw \(e\). At \(g\) the model is zero, so its possibly marked living weight is not needed. At the four other proper nodes the true zero \(U_A\) and \(R(y)=k_0(y-q)\) give the identical (1) with \(R\) replaced by \(X-g\); its \(g\)-summand is zero as required.
* **One raw \(q\), with \(g\) living at 11.** The five early foreign labels give \(P(1-y)\) proportional to \(Q_5(y)\) and \(T_6=(X-q)Q_5\). Let \(E(X)=J_g(X)/J_g(1)\), \(J_g=D_5/[132(X-g)]\). The five unmarked roots give
  \[
   N=-4k_0\ell(1)Q_0(1)(X-q)E,\qquad
   (X-1)\mathcal H=4k_0(X-q)[\ell Q_0-\ell(1)Q_0(1)E].
  \]
  At unmarked proper nodes use the true \(U_A=0\) as before; at physical 11 use the actual \(U_AA=0\), so \(\beta_g/H_g=-\sigma\mathcal H(g)/M(g)\). The resulting sum for \(F=B\) is
  \[
   0=\sum_{y\in D_5^{-1}(0)}\frac{\ell(y)B(y)}{(y-1)^2 D_5'(y)}
       -\frac{\ell(1)Q_0(1)}{1-g}\frac{B(g)}{Q_0(g)}.
  \]
  The last coefficient uses \(E(g)/D_5'(g)=1-g\), with no approximation. The first sum is \(-(\ell B/D_5)'(1)\). Since \(B'(1)=0\) and \(20-\ell'/\ell(1)=1/(1-g)-2\), this demands \(B(g)/Q_0(g)=g-\tfrac12\), impossible by the exact identity below.

In (1) put \(G_F=\ell R F/D_5\) or \(\ell(X)(X-g)F/D_5\) as appropriate. In both cases the numerator degree is at most six, so the polynomial part of \(G_F\) is at most affine. Its partial fractions at the proper nodes make (1) precisely \(G_F(e)-G_F(1)-(e-1)G_F'(1)=0\); \(e\ne1\) and is nonproper. In the \(Q_0\) equation the derivative vanishes by the true cutoff, so \(G_{Q_0}(e)=G_{Q_0}(1)\ne0\), implying \(Q_0(e)\ne0\). Taking \(F=B\) and differentiating the quotient \(B/Q_0\) at 1 now gives \(B(e)/Q_0(e)=e-\tfrac12\), since \(B(1)/Q_0(1)=1/2\) and its derivative is one. In either case the required equality contradicts
\[
                 B(X)-(X-\tfrac12)Q_0(X)=-X(X-1)^3/24
\]
at the actual \(X=e\) or \(g\); both have \(Q_0(X)\ne0\) and differ from 1. This excludes \(\kappa=0\) in both banks without finite arithmetic.

### The actual marked read and an effective quadratic

Write \(u=Y_{17},t=Y_{18},e=Y_{11},z=Y_{12}\). The true geometry gives distinct offpole \(e,z\), \(A_{14,13}=0\), \(VD=U_AD=0\), and
\[
 VYD=\kappa S(Y-1)(Y-u)(Y-t)(Y-c)(Y-d),\qquad \kappa\ne0.
\]
At 12 the actual two-tap identity implies \(U_{A,12}\ne0\); the physical 11 read of \(U_AD=0\) then gives \(A_{12,11}=0\), regardless of \(V_{12}\). At both targets the two-tap identity now gives the genuine mark \(U_A/S=\sigma\chi(Y-1)Q(Y)\), \(Q=(X-u)(X-t),\,\chi\ne0\), absorbing the nonzero common physical scale in the preceding proof. Indeed the only later \(V\)-sources entering either such read are at \(c,d\), after the true adjacent zeros, and the weighted sum given by \(VD=0\) factors \((Y-c)(Y-d)U_A\). Also \(U_AA\) vanishes after 10.

Use \(P_3(X)=120Q_0(X)=X(6X^2-15X+10)\), \(\phi=P_3/(X-1)^2\), and the **cubic** \(H=30\mathcal H/(X-1)\), where the genuine raw15 read established \(\mathcal H(1)=0\). The actual zero \(U_AA\)-reads together with \(U_A\) give:
\[
 \begin{array}{ll}
 H(v)=\phi(v)\ell(v)R(v),&v=u,t,c,d\text{ unmarked; at a raw read both sides are zero};\\
 H(y)=\phi(y)[\ell(y)R(y)-\chi Q(y)],&y\text{ living and crossed};\\
 H(f)=0,\quad \ell(f)R(f)=\chi Q(f),& f\text{ raw and crossed}.
 \end{array}
\]
At a raw unmarked read \(R=0\) since it is active and offpole. Thus at most one such raw occurs. A raw crossed read cannot be the silent reciprocal \(b\), since there the actual \(\mathcal H(b)=-d_{\rm bank}\lambda\ne0\). We do not divide a living crossed read by \(\ell\); living \(b\) was not excluded. Every raw cut clock is foreign by the offpole census, and all these cut clocks are distinct. At \(t\), \(\ell(t)R(t)\ne0\), so \(H\not\equiv0\).

Let \(T_{\rm raw}\) be the monic product of the raw cut labels among \(u,t,c,d,e,z\). If \(g\) proper living sites occur through 10, then exactly \(g+1\) of those six cutoff reads are raw, because there are exactly five proper living sites, all others among the six. Let \(W_g\) be the monic product of the early proper clocks. Use the same anchored \(r_0\) and denote its scalar part by \(P_0\). Let \(Q_{\rm early}\) be the monic reflected hull of the five retained nonorigin early reads. The true early zeros already proved give \(P_0(1-X)+\zeta\theta(1-X)\propto Q_{\rm early}(X)\) with nonzero scale. The six foreign labels have hull \(T_{\rm raw}Q_{\rm early}/W_g\). The actual selected scalar pool kernel, with all twelve classes effective, now gives \(S_y P_0(1-y)\) proportional to \(W_g(y)/[(y-1)D_5'(y)T_{\rm raw}(y)]\) at each proper \(y\). Here \(S_y\) denotes the pooled row value, equal to its living read at an offpole proper label.

At later proper reads multiply by the genuine \(U_AA\) equation, \(\beta_y M(y)+\sigma S_y(y-1)H(y)/30=0\); at the early proper reads \(P_0(1-y)=W_g(y)=0\). Thus with nonzero common scale
\[
       \beta_y P_0(1-y)\ \propto\
       \frac{P_2(y)}{M(y)D_5'(y)},\qquad
       P_2=W_g\,H/T_{\rm raw}.
\]
All raw cuts are genuine roots of \(H\), so the quotient is exact and \(P_2\ne0,\ \deg P_2\le2\). The true supported moment \(U_AA\,Ar_0=0\) is paid at \(5+6=11\); it gives
\[
     \sum_{D_5(y)=0}\frac{P_2(y)B(y)}{D_5'(y)Q_0(y)}=0,\qquad
                  B(X)=X^2(5-6X+2X^2)/240 .
\]
This uses the grade-six scalar model in the actual moment, **not** a wholly raw sixth or seventh trace. Exact remainder modulo \(D_5\), inverting \(Q_0\), gives the scalar linear functional
\[
   \mathfrak m(P_2)=108[P_2]_0+214[P_2]_1+355[P_2]_2=0;
\]
the three original weights are respectively \(45/24232,535/145392,1775/290784\). For \(g=2\) this is already impossible: \(108g_1g_2-214(g_1+g_2)+355=35+106(2-g_1-g_2)+108(1-g_1)(1-g_2)>0\). For \(g=1\) the remaining affine factor \(H/T_{\rm raw}\) must have the known root \(r_g=(355-214g)/(214-108g)>1\). For \(g=0\) the same linear functional applies directly to \(H/T_{\rm raw}\).

### Exact consumers for the marked cuts

All coefficients below are reconstructed over the proper-root field before any unknown real raw clock need be reduced. When \(u,t\) live, use the previously checked common scale
\[
 R_n(X)=t(1-2u)(t-1)(X-u)-(2t-1)u(u-1)(t-X).
\]
Scale \(H,\chi\) likewise. Both are nonmidpoint proper. A complementary \(u,t\) pair gives \(q=1/2\) for the affine \(R\)-root; an unmarked living \(c\) or \(d\) cannot equal \(q\), and a raw checkpoint \(q\) must be foreign. At the chosen split place these tests are exact on the labelled roots. If \(u\) is raw, then \(t=1/2,\ R=k_0(X-u)\), \(c,d\) both live, and \(X-u\) cancels from all read equations for \(K=H/R\), with the marked term \(\chi Q/R=(\chi/k_0)(X-t)\). Two raw marks in this latter case would force \(\ell\) proportional to \(X-t\) (two roots of an affine equation), contrary to \(\ell(t)\ne0\).

**Constant bank \(\ell=1\).**
* Four living unmarked reads \(u,t,c,d\). Interpolate cubic \(H\) from these four proper roles. If both marked are raw, \(H=(R-\chi Q)L_{ut}\), where \(L_{ut}\) is the affine interpolant of \(\phi\) at \(u,t\): \(R-\chi Q\) has the two distinct raw roots and is not identically zero. At \(c,d\) compare the two constant/linear \(\chi\)-rows \((\phi(v)-L_{ut}(v))R(v)+\chi L_{ut}(v)Q(v)=0\). If mixed, its one living \(y\) is the fifth proper; solve \(\chi\) from that read and use the padded degree-\((3,2)\) resultant of \(H,R-\chi Q\) for the raw read. Two living marks would require six proper lives.
* One raw checkpoint \(q\), \(u,t,v\) unmarked proper. \(K=H/R\) is the quadratic interpolant of \(\phi\) at \(u,t,v\). Two raw marks make \(K\) proportional to \(R-\chi Q\), tested at \(u,t\). Two living compare the linear \(\chi\)-rows \(\phi(y)Q(y)\chi=R(y)[\phi(y)-K(y)]\); mixed uses the same living row and the padded \((2,2)\) resultant with \(K\).
* Raw17. \(K=I_{t,c,d}(\phi)\) and both living marks compare \((\chi/k_0)\phi(y)(y-t)=\phi(y)-K(y)\); in mixed solve this one row and use the padded \((2,1)\) resultant with \(K\) and \(1-(\chi/k_0)(X-t)\). Two raw marks were just excluded.

**Reciprocal bank \(\ell=X-b\).**
* Four living unmarked; two raw marks. There is one early proper \(g\). As above \(H=(\ell R-\chi Q)L_{ut}\) on the two raw roots and by comparison at \(u,t\). Thus \(H/T_{\rm raw}\) is proportional to \(L_{ut}\), which would have the forced root \(r_g\). Check \(L_{ut}(r_g)\ne0\).
* Four living unmarked; mixed. There is no early proper. Write \(H=A-bC\), where \(A,C\) interpolate \(X\phi R,\phi R\) at the four unmarked proper roots, respectively; \(y\) is the fifth proper. For raw \(f\), the first condition is \(H(f)=0\). Apply \(\mathfrak m\) to the exact quotient \([H(X)-H(f)]/(X-f)\) for the second. For the third, eliminate \(\chi\) and divide by the actual \(f-y\), obtaining the exact polynomial
  \[
  E(H,B_0)(f)
   =\phi(y)\frac{B_0(y)Q(f)-Q(y)B_0(f)}{f-y}
      +Q(f)\frac{H(f)-H(y)}{f-y}=0,\qquad B_0=\ell R .
  \]
  Both quotients are polynomial; the added \(Q(f)H(f)\) makes the unsaturated numerator vanish at \(f=y\). If \(L(C)(f)=\mathfrak m([C(X)-C(f)]/(X-f))\), the two minors of these three affine-in-\(b\) conditions are \(A L(C)-C L(A)\) and \(A E(C,R)-C E(A,XR)\). The first has degree at most two, by applying \(\mathfrak m\) to the alternating difference quotient \([A(f)C(X)-C(f)A(X)]/(X-f)\), of bidegree at most \((2,2)\). In the second, the product \(A C Q\) cancels before dividing \(f-y\), leaving a numerator of degree at most five, hence degree at most four. Their padded \((2,4)\) resultant excludes a common raw root without a leading-\(b\), leading-clock, or finite reduction assumption on \(b,f\).
* One raw unmarked and both marked live. There is no early proper. \(K=H/R\) interpolates \(\phi\ell\) at the three proper unmarked roles (including \(t=1/2\) when 17 is raw). Then \(\mathfrak m(K)=0\) determines \(b\) with a checked unit leader. Insert that \(b\) into the same two crossed living linear rows as above, replacing 1 by \(\ell(y)\).
* One raw unmarked and mixed. The cubic \(H\) contains the unmarked raw factor and the marked raw factor; their other factor has the forced root \(r_g\). Thus \(K=I(\phi\ell)\) at the three proper unmarked roles satisfies \(K(r_g)=0\), which determines \(b\) by a unit check. Divide by \(X-r_g\) in \(K\) and recover the other raw \(f\) from the affine quotient with unit leader. At the proper crossed \(y\), compare the true living row to the raw relation after multiplication by \(Q(f)\), or by \(f-t\) in the raw17 case. This does not require those two factors to be units at a residue place.
* One raw unmarked and two raw marked has \(g=2\) and was excluded by the real \(\mathfrak m\)-sign. If 17 is raw it also fails the two affine roots independently.

**Exact place.** The [shared replay](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-numeric-sole-local`, checks five distinct split proper roots \(61,99,120,141,179\bmod239\), midpoint 120, then every required unit. The constant counts/products are \(36/101,36/71;\ 24/30,24/147,48/220;\ 6/87,12/126\) in the order above. For the reciprocal nontrivial finite consumers they are \(28/81,28/72;\ 24/99,48/72;\ 4/142,12/208\), with the last two numbers corresponding to raw17 both living or mixed. The complementary checkpoint roles when raw17 and both crossed sites live are **explicitly not included** in the \(4/142\) test. They are the two complementary pairings \((c,d;y,z)=(61,179;99,141),(99,141;61,179)\) at the split place. The two retained roles have raw 17, the reciprocal bank, and four living receivers. They require the next check.

### The two complementary pairings have one anchored polynomial

Let \(\nu=(c-\tfrac12)^2\), \(d=1-c\). The exact shifted polynomial
\[
    D_5(\tfrac12+z)=z(528z^4-120z^2+5)/4
\]
gives \(528\nu^2-120\nu+5=0\). Write \(P_3(X)=X(6X^2-15X+10)\), \(\phi=P_3/(X-1)^2\), and \(K=H/R\). The actual \(R\)-root is the raw \(u=Y_{17}\). The three true unmarked values at \(t,c,d\) make \(K\) the quadratic remainder of \(\phi(X)(X-b)\) at \((X-\tfrac12)((X-\tfrac12)^2-\nu)\). The true weighted \(B\)-moment gives \(\mathfrak m(K)=0\) with \(\mathfrak m(K)=108K_0+214K_1+355K_2\). In the quadratic \(\nu\)-algebra the leading coefficient for this linear \(b\)-solve is a unit, and exact remainders give
\[
 b=\frac{660\nu}{1723}+\frac{3013}{3446},\qquad
 K=\frac{3(44\nu+43)}{6892}(280X^2-466X+3).
\]
This uses neither a residue guess for \(u\) nor any head interpolation at unknown raw clocks.

For the true \(r_0\in E_5\) vanishing through 10 used in the nonzero-cross proof, let \(\widehat P(X)=P_0(1-X)\) be its reflected scalar model, anchored by \(\widehat P(1)=0\). The proper atom there is \(\beta_y\widehat P(y)\propto K(y)/(M(y)D_5'(y))\). At a proper Lobatto node \(b_y=1/[42 y^2(1-y)^2D_5'(y)^2]\), \(\beta_y=yb_y\), so \(\widehat P(y)\propto K(y)(1-y)^2 D_5'(y)/P_3(y)\); the constant includes the factor between \(P_3\) and \(Q_0\). Reducing this last expression modulo \(D_5\) and adding its unique \(D_5\)-multiple to make the value at \(1\) zero gives, up to nonzero scale, the **forward** polynomial
\[
                    F(X)=1122X^5-2145X^4+1370X^3-330X^2+23X .
\]
All inversions here are in the proved scalar interpolation: every proper label is a simple root distinct from 1 and \(P_3\) has no proper zero. The factor \(44\nu+43\) is strictly positive. The replay verifies the identities in the exact quadratic algebra, then reduces the rational shape independent of \(\nu\).

### Use three actual chronological head reads

Let \(a,ra,za\) denote the first three distinct actual forward nonzero seeded reads in the chronological \(U\)-quotient, not the backward inlet pole. They are among the five retained early foreign raw reads. The clock-local pullback test excludes a local annihilator of \(\pi E_6\) since \(W\) has none. As in the [actual nonproper-raw17 head proof](#nonproper-raw-17-the-reconstructed-head-hull-vetoes-the-last-physical-late-host), the degree-six Hermite residuals with derivative zero on the first two visible clocks span \(\pi F_6\): three values are free because the kernel would have double zeros at origin and both first clocks and another zero at the third. Under strictness all reads through this comparison have their seeded scalar values for these residuals; no intervening zero seed, zero clock, or repeat is possible. The calibrated \(F_4\subset U,\ f_3=2,\ f_4=3\) four-core therefore gives normalized head ratios \(1,k=r^3(6r^2-15r+10)\) at the first two actual reads. The **true grade-six Hermite gate** gives on the first three reads the polynomial
\[
             G_r(Z)=-24Z^5+(30r+45)Z^4-(60r+20)Z^3+30rZ^2 ,
\]
because the derivative input at all predecessors of the third vanishes (\(G_r'(0)=G_r'(1)=G_r'(r)=0\)). In particular the ratio at the third is \(G_r(z)\). This uses no fourth-row movement or hypothetical root ordering.

The marker \(Q_1=q_0 C\) gives head/seed \(D_5(C)/q_0\) at these nonzero, nonterminal foreign reads. On all five early retained foreign reads, \(r_0=0\) in this actual quotient gives \(P_0+\zeta D_5/q_0=0\), and \(\zeta\ne0\) since nonzero \(P_0\) also vanishes at literal origin. Thus both polynomials \(D_5,F\) satisfy
\[
              P(ra)=kP(a),\qquad P(za)=G_r(z)P(a)
                   \quad (P=D_5,F).
\]
All actual \(a,r,z\) are nonzero, with \(r\ne1,\ z\notin\{1,r\}\).

### Exact pair and third-root obstructions

For the first pair use the exact polynomials in \(a,r\)
\[
 A=\frac{D_5(ra)-kD_5(a)}{r-1},\qquad
 B=\frac{F(ra)-kF(a)}{ar(r-1)} .
\]
These divisions are polynomial and preserve the true pair. The resultant in \(a\) is \(588060000\,r^{10}(r-2)R_{20}(r)\) with \(R_{20}\) of degree 20, obtained by exact subresultants. Actual \(r=2\) gives \(\gcd_{\mathbb Q[a]}(A(a,2),B(a,2))=1\), and \(r=0\) is excluded. On the remaining branch, the degree-one subresultant \(L(r)a+K(r)\) vanishes at the actual pair; the two leading coefficients in \(a\) only drop at \(r=0,2\). At 239 the leader of \(R_{20}\) is a unit and \(L\) is invertible in \(\mathscr A=\mathbb F_{239}[r]/(\overline R_{20})\). Thus actual \(r\) is integral at a place above 239, and its \(a=-K/L\) is integral there too. No assumption of irreducibility or simplicity of a residual factor of \(R_{20}\) is needed.

At the actual pair, the two true polynomials \(D_5(aZ)-G_r(Z)D_5(a),\,F(aZ)-G_r(Z)F(a)\) already vanish at \(1,r\). Divide by the **monic** \((Z-1)(Z-r)\) in characteristic zero; the distinct actual third remains a root of both degree-at-most-three quotients. The padded degree-\((3,3)\) resultant must therefore vanish at the actual pair. At 239, after substitute \(a=-K/L\) in \(\mathscr A\), both exact synthetic divisions persist (even if residue roots coalesce). The replay computes its resultant class \(U\) and finds \(\deg U=19,\ \gcd(U,\overline R_{20})=1\), with scalar resultant \(83\bmod239\). It is a unit in \(\mathscr A\), contradicting its vanishing in the residue field of the actual pair. The third clock need never be reduced or assumed integral. Thus neither complementary reciprocal role is possible.

Together with the two-local and exact-five exits above, this excludes the actual numerical-zero 15/16 inlet **in the stated calibrated, wholly raw \(F_5\) two-escape chart**, without prescribing the number of local lines. No proper-pole conclusion or unrestricted ERK12 bound follows.

## Proper sole-local inlet: the actual cross is nonzero and the taps are distinct

**Scope.** Keep the real strict width-19 aligned ordinary order-12 two-escape phase, calibrated wholly raw \(F_5=U+\mathbb Rw\) with invariant four-core \(U\) detected through 6 and generated by the clock-saturation of \(F_3\), and the genuine proper 15/16 inlet \(v_0\) at \(a\). Suppose exactly one local sixth line (so at least six active \(h\)-labels by the sixth-bank lemma). It lies at \(a\) by the [sixth-bank lemma](#two-clock-escapes-the-exact-sixth-bank-and-its-local-fibres); the terminal pure belongs to \(F_5+YF_5\), with the [nonzero affine head \(Q_1\)](#two-clock-escapes-the-terminal-pure-has-a-nonzero-head-if-it-belongs-to-the-clock-spread). We earn the actual crossed checkpoint, then exclude all three outcomes (zero cross, same-clock nonzero, distinct nonzero). The last step uses the original calibrated first-two head ratio, \(F_4\subset U,\ f_3=2,f_4=3\), not a higher projected order assertion. This excludes the calibrated proper **one-local** inlet, not every aligned tableau or unrestricted ERK12.

The seven nonzero ordinary pools are Lobatto. Literal origin lives, since a separate living zero would give a second local line. Under the [actual signed concentration](#exactly-five-active-labels-the-first-living-zero-cannot-follow-a-raw-literal-origin), the same-clock living \(E_5\)-reads agree, so the concentrating lower triangular \(M_c\) fixes \(E_5\) pointwise (and \(U,T\), the quotient seeds and head ratios). It conjugates the true backward rows, preserving their right pivots, and the inlet \(M_c v_0\) still starts at 15 and is supported on 15/16: no later site is at \(a\). The adjacent tap scales by \((M_c)_{16,16}/(M_c)_{15,15}\), so stays nonzero. In particular the original \(h v_0=0,\ \beta v_0\ne0,\ Dv_0=0\) are preserved, \(D=AY-YA-A^2\). The true reverse primitives used in the [physical inlet](#exact-physical-inlet-at-15) give \(\beta Y^jAv_0=\beta v_0 a^{j+1}/(j+2)\) for \(j\le2\). If at most two proper live clocks \(x,z\) occurred in 16–18, their quadratic mask would give \(3a^2-4a(x+z)+6xz=0\) (zero support already fails the first moment). All proper clocks reduce to 3 at five, so the left is \(4\bmod5\). Thus 16–18 live at \(a,u,t\), 15 is raw active by the original right-pivot refund, and \(s_0v_0\ne0\) since the other \(W\)-rows kill \(v_0\).

**Common bank.** The full sixth pure space is raw: it vanishes at literal 1, and its six paid ordinary moments separate the six other living clocks. Let \(r_a\) be the local sixth row. Its expression \(hP+s_0Q\), \(\deg P\le4,\deg Q\le1\), has \(Q\ne0\). Indeed the saturation of \(\langle\mathbf1,U,T,w\rangle\), \(T=e_{19}\), has codimension one; deleting \(w\) loses at most one more fibre dimension by \(F_0(C)\mathbf1=T/(42b_{19})+u_*+wQ_1(C)\), \(F_0=XD_5\). Thus vanishing of all \(h\)-pools would leave at most two individual-active clocks, whereas the paid moments through degree nine of the nonzero pool measure force at least eleven; no nonzero \(hP_4\) is then supported only at \(a\). If \(Q\) is constant, normalize \(s_0=r_a-hP_4\) with \(\deg P_4=4\) (otherwise \(r_a\in W\)). If \(Q\) is linear, absorb the cubic quotient of \(P\) and write
\[
                  (Y-b)s'=r_a-\nu h,\qquad \nu\ne0 .
\]
For \(\nu=0\), a nonzero \(b\)-component of \(s'\) with \(b\ne a\) gives a second local line via \((Y-a)s'\); otherwise \(s'\in W\) is local, impossible. For \(b=a\), \(\nu=0\) would make \(r_a=0\). Thus \(b\ne a\) is a silent \(h\)-clock, while \(b=a\) gives \(r_a=\nu h_a\). The \(h\)-pool test on \(h\odot F_3\in W\) (absolute cost \(2+3+6=11\)) now gives \(h\odot F_3=0\): its pools vanish on the invariant core, and its correction is polynomial of degree at most four in the constant case, or after multiplication by \(X-b\) at least ten off-\(b\) roots kill the cubic-plus-accessory numerator. Hence \(h\odot U=0\).

Use \(S=h\) in the constant bank, \(S=s'\) in a linear bank. Its scalar moments vanish through degree ten and its head moments on \(w\) through five: use \(s_0=r_a-hP_4\) against \(Y^6\mathbf1,Yw\), or induct with \((Y-b)s'=r_a-\nu h\). There are at least twelve nonzero scalar pools and seven nonzero head pools. Otherwise, in the latter count, all head pools would have to vanish by Vandermonde; the bank relation would then make every local \(w^x\) kill \(W\). Its actual anchored raw axis column is pure sixth, hence pure fifth by locality and the clock preimage, hence in \(U\), so \(w\in U\). In particular a true nonzero fifth column vanishing through 10, which exists by dimension, has nonzero scalar model: a pure one would give a nonzero head representative supported on the at most five raw positions after 10, contrary to seven head pools. This uses no grade-seven scalar comparison.

### Earn the actual crossed checkpoint

Since the genuine \(Av_0\in E_8\) kills \(hP_1\), its three \(h\)-weighted tail reads are \(\omega/H'(Y_i)\), \(H=(X-a)(X-u)(X-t)\), \(\omega\ne0\). The terminal relation gives \(\beta_t/h_t=-1/t\). Two other-node quadratic masks in the actual inlet moments give \(\omega=t\beta v_0 a^2\Delta/24,\ \beta_u/h_u=(4t-2a)/(t\Delta)\), \(\Delta=2a-4u\ne0\). Thus the [weighted comparison](https://github.com/dzhang314/RKResearch/blob/506de17a9e04f08a8de71b261048d97f28c8eecc/ai-generated/research/erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic) here has literal rows
\[
 V=(Y-a)[\beta(Y-a/2)+h(1-a/(2t))],\quad
 U_A=VA=\beta L+h(Y-a)R_1,\quad
 U_{AA}=VAA=\beta M+hR_3+\lambda s_0
\]
with \(L=X(X-a)^2/4,\ M=XQ_0,\ Q_0=X(6X^2-15aX+10a^2)/120\). Indeed \(V\) vanishes after 14 by the tail ratios, and the true primitive differences lie respectively in \(hP_2,W\); the zero pole read factors the first correction. The two tail values give \(R_1(t)=(t-a)/4,\ R_1(0)=au/(2\Delta),\ R_1(a)=-au m/(2\Delta)\) with \(m=(1-a/u)(1-a/t)\), hence root \(q=a/(1+m)\). It is off proper and endpoints: distinct proper differences have five-adic valuation \(1/4\) by \(D_5(1/2+X)=X(528X^4-120X^2+5)/4\) and the squarefree normalized quartic at \(X=5^{1/4}z\). Thus \(m\) has valuation \(1/2\), unequal to \(1-a/y\) at any other proper \(y\) or \(y=1\); \(R_1(0)\ne0\). Also \(\lambda\ne0\) immediately: \(U_{AA}v_0=0\) by support, but \(M(a)\beta v_0\ne0\). The quadratic \(D_2=4(X-a/2)R_1-X(X-a)(1-a/(2t))\) vanishes at \(u,t\), not at \(a\). A fresh active zero \(U_A\)-read gives \(xV_x=-h_xD_2(x)\), hence \(x\ne0,V_x\ne0\).

For the actual companion \(B_*=(Y-a)[\beta+h(1/t+4(Y-t)/(t\Delta))]\), comparison of the polynomial parts gives \(B_*=R_*V-16U_A/a^2,\ R_*=(4Y-2a)/a^2\). Its true advance has scalar \(\beta J_B,\ J_B=X^2/3-aX/2\), and \(W\)-correction. Once \(VD=0\), \(VYA=U_A Y-U_{AA}\) gives \(B_*A=R_*U_A-20U_{AA}/a^2\). Wherever \(U_{AA}=0\), comparison at an old active offpole clock fixes its earlier \(\beta/h\)-ratio, using the same local accessory ratio and \(J_B-R_*L=-X^2(6X^2-15aX+10a^2)/(6a^2)\ne0\) for \(X\ne0\). A quiet living read with no independent accessory also fails this comparison.

A late anchored raw clock-local column killing \(W\) is actual \(E_6\), pure by its seven living model zeros, hence in \(F_5\) by the clock preimage and in \(U\) by locality, impossible after 6. This applies to two offpole raw peers (the local \(W\)-restriction has rank at most one), a silent raw with \(U_{AA}=0\) (the nonzero accessory coefficient kills its accessory read), or an additional raw at the pole with \(U_{AA}=0\) by comparing it with 15. Thus the strict zero rows at 14 force a new active \(c\): old living repeats cannot be raw zeros of \(R_1\), and a quiet living has nonzero \(\beta L\). The paid \(VD\in W\) loses its accessory on \(Dv_0=0\), and four active roots \(a,u,t,c\) force \(VD=0\). At 13 a raw 14 can only recur as a forbidden raw peer (its root \(q\) is nonproper), and repeating a living 14 as raw would inherit its nonzero \(\beta/h\) by the \(B_*\) comparison at \(U_{AA,13}=0\). Therefore \(VD_{13}=0\) forces \(A_{14,13}=0\); the same zero-row checks make 13 the fresh active \(d\). At 12 the zero \(U_{AA}\)-read and the same ratio/contrast tests forbid every old label. The only quiet alternative is a living reciprocal-root \(b\) with nonzero actual \(S\)-read.

The mask \(Z=S(Y-a)(Y-u)(Y-t)(Y-c)(Y-d)\) belongs to true \(L_6\) by the bank relation (including the canceled case), reads 12 nontrivially even in the quiet case, and vanishes later. The suffix has rank six from five active \(h\)-labels and the independent inlet accessory. Thus the paid \(VYD,U_AD\in L_6\) (cost \(4+7=11\) with \(DT=0\)) give \(VYD=\kappa Z,\ U_AD=0\) by their literal supports through 12 and 11. The actual two-tap read at 12 gives \(U_{A,12}\ne0\) if \(\kappa\ne0\), and gives nonzero \(\kappa\) at a quiet living 12. No backward scan to a third new clock is needed.

### The zero cross is impossible

At 12, \(VD=0\) and the zero adjacent tap give \((VYD)_{12}=(Y_{12}-c)(Y_{12}-d)U_{A,12}\). If \(\kappa=0\), 12 is fresh active, \(U_A\) stops at 11 and \(U_{AA}\) at 10. Exactly one of \(u,t,c,d,Y_{12}\) is raw at the single \(R_1\)-root \(q\): all five \(U_A\)-reads vanish, the other four proper clocks are needed, and an affine root permits at most one raw. The root \(q\) is neither proper nor an endpoint. For example at five the distinct proper differences have valuation \(1/4\), from \(D_5(1/2+X)=X(528X^4-120X^2+5)/4\) and the squarefree reduced quartic after \(X=5^{1/4}Z\); \((1-a/u)(1-a/t)\) has valuation \(1/2\) and cannot equal \(a/q-1\) at another proper root or at \(1\). Thus the five retained nonorigin reads through 10 and physical 11 are raw. After the four chronological core pivots, an additional raw at the pole with both zero weighted rows, or two raw offpole peers after 6 with the same weighted ratios, give a forbidden local \(W\)-neutral core contrast. In particular 11 cannot be a second raw at the calibrated \(q\).

Take the true \(r_0\in E_5\) zero through 10, with forward scalar model \(P\ne0\), head coefficient \(\zeta\) modulo \(U\), and put \(w_*=Y_{11}\). The genuine zero tests
\[
 U_{AA}r_0=U_{AA}Ar_0=0
\]
have absolute cost at most \(5+6=11\). Their weighted densities on \(P\) are \(\beta yQ_0,\beta yB\), where
\[
 B(y)=y^{-1}\mathcal J M(y)=y^2(5a^2-6ay+2y^2)/240,\qquad
 \mathcal J M(y)=y^{-1}\int_0^y vM(v)\,dv.
\]
Here \(Ar_0\) is the true primitive; its later support pays the second zero. Ordinary quadrature has no literal-origin or terminal contribution because \(P(0)=0\) and the terminal reflected weight vanishes.

First let \(\ell=1\) in the constant bank or \(\ell=X-b\) when \(b\ne a\). In the second bank \(b\) is not proper in this zero-cross inventory because all five proper labels are active. Let \(R_{\mathrm{eff}}=R_4\) in the constant correction \(hR_4+\lambda_*r_a\), or \(R_3-\lambda_*\nu/(X-b)\) in the reciprocal correction \(hR_3+\lambda_*s'\). The degree-at-most-five polynomial \(\ell[(X-a)R_{\mathrm{eff}}-4R_1Q_0]\) vanishes exactly at the five calibrated roots of \((X-q)J_4\), \(J_4=D_5/(X-a)\); it is nonzero at \(a\). Logarithmic differentiation there, using \(Q_0'(a)/Q_0(a)=-2/a\) and \(J_4'(a)/J_4(a)=(2a-1)/(a(1-a))\), gives
\[
 R_{\mathrm{eff}}(a)=4R_1(a)Q_0(a)
                    [\,\ell'(a)/\ell(a)-1/(a(1-a))\,].            \tag{1}
\]
This is a scalar value, not a literal pole read. We need just the following proper atom:
\[
 \beta_y P(1-y)=\frac{C\,B_\ell(y)}{D'_5(y)(y-w_*)},\quad
 B_\ell(y)=
 \begin{cases}
 \ell(y)/[y(y-a)]&y\ne a,\\
 -\ell(a)/[a^2(1-a)]+\ell'(a)/a&y=a .
 \end{cases}                                                     \tag{2}
\]
Here \(C\ne0\). The pool and head argument earning it is as follows.

Let \(\epsilon=0,1\) record the one possible extra feature of \(w\) in the clock-saturation of \(\mathbf1,U,T\), at the root of \(Q_1\). There are \(13-\epsilon\) scalar classes modulo \(U+T\), six ordinary preterminal classes (numerical zero and five proper), hence \(7-\epsilon\) foreign. The seven nonzero head pools force all foreign classes effective for \(S\), and for \(\epsilon=1\) all twelve scalar classes are effective and the extra has a nonzero head pool. A nonordinary extra is seedless (the marker absorbs its scalar); it must be the silent reciprocal \(b\), since \(h\odot U=0\) on that fibre. Its accessory read is nonzero and the zero \(U_{AA}\) tail places it through 10. The effective proper pools have Vandermonde form
\[
 S_y\mathbf1_y=\frac{\Lambda N(y)}{(y-1)^\delta D'_5(y)T_{\rm f}(y)},
 \quad \deg N\le\delta-\epsilon,
\]
where \(\delta\) counts the effective numerical-zero pool and \(T_{\rm f}\) is the foreign factor. In the no-feature case the offpole proper pool is its living \(S\)-read (all raw axes there are core); the pole pool is nonzero by the zero \(U_{AA}\) pool and \(\beta_a M(a)\ne0\), since the only non-core raw is 15 and \(r_a\mathbf1_a=0\). In the reciprocal case use \((a-b)S_a\mathbf1_a=-\nu h_a\mathbf1_a\).

* With no extra feature, \(T_{\rm f}=(X-q)(X-w_*)Q_5\) and the true five seeded early reads and anchor give \(Q_1(X)P(X)+\zeta F_0(X)=\gamma XQ_5(1-X)\). A proper root of \(Q_1\) is impossible: the polynomial quotient \(F_0/Q_1\) is nonzero there, whereas the zero head moment and the scalar moment of the quotient would force its effective proper pool to vanish. If \(Q_1\) has numerical-zero root, the same test gives \(\delta=0\). For a nonordinary root \(b_0\) in reflected units, the zero total head and polynomial part of \(F_0/Q_1\) give \(\sum_y(S_y\mathbf1_y)/(y-b_0)=0\); its scalar class is absent, so partial fractions force \(N(b_0)=0\), \(\delta=1\). If \(Q_1\) is constant, its fifth head moment upgrades scalar precision through eleven, giving \(\delta=1\) and constant \(N\). In all three cases \((1-y)N(y)/[(y-1)^\delta Q_1(1-y)]\) is a nonzero constant. The coefficient \(\gamma\) cannot vanish: a proper root of \(Q_1\) was excluded, a numerical-zero root would violate \(P(0)=0\), a nonordinary root does not divide \(F_0\), and constant \(Q_1\) cannot cancel the leading sixth term with a fifth polynomial.
* With an extra feature \(\delta=1,N\) is constant. If the extra is at 11 at a proper clock, the five seeded foreign reads and anchor force \(P+\zeta(F_0/Q_1)=0\), leaving only that possible proper living read of \(P\). The first paid moment contradicts it. An extra numerical-zero read at 11 instead gives \(P+\zeta(F_0/Q_1)=\gamma Q_5(1-X)\), and its pooled factor \(y-1\) is exactly \(y-w_*\). Otherwise the extra is through 10 and \(T_{\rm f}=(X-q)(X-w_*)Q_4\). For an ordinary proper extra the four foreign fits give \(P+\zeta(F_0/Q_1)=\gamma XQ_4(1-X)\), and the zero head moment gives \(S_yw^y=(S_y\mathbf1_y)(F_0/Q_1)(1-y)\) even on that extra fibre. For an early numerical-zero or hidden seedless extra the actual read forces \(\zeta=0\). Thus the proper pooled probe equals the pooled scalar times the indicated common numerator. An extra early raw at the pole need not have zero \(U_{AA}\): multiply the actual two 15/16 zero reads by \(r_0\) and sum, using \(r_a r_0=0\) and \((a-b)S_a r_0=-\nu h_a r_0\) if reciprocal. The earlier extra has zero \(r_0\)-read. The same weighted atom follows, and \(\gamma=0\) would force all proper model reads and the anchor to vanish.

At an earlier proper offpole feature, its raw read is zero in \(r_0\); the other raw directions are core. Thus in these formulas the literal \(U_A=0\) at proper offpole living sites gives the ratio \(\beta_y P(1-y)\) to the \(S\)-pooled probe proportional to \(R_1(y) B_\ell(y)\); at the pole the zero \(U_{AA}\) pool or the just described \(r_0\)-weighted pool and (1) give the same ratio. Cancel the \(q\)-factor and early hull to get (2). This only reconstructs the proper atom, not an actual projected profile.

For each \(G=Q_0,B\), use partial fractions of \(\ell G/D_5\) at \(a,w_*\) in the resulting true zero moment. The possible constant polynomial part cancels; the derivative of \(\ell\) cancels against the pole correction in (2), giving
\[
 0=-\ell(a)[G'(a)+2G(a)/a]
      +D'_5(a)\ell(w_*)G(w_*)/D_5(w_*)+\ell(a)G(a)/(a-w_*).
\]
Here \(w_*\) is nonproper (the proper extra at 11 was already excluded). For \(G=Q_0\) the derivative term vanishes and forces \(w_*,Q_0(w_*),\ell(w_*)\ne0\). Substituting in the \(B\)-equation gives the contradiction
\[
 Q_0(a)B(w_*)-B(a)Q_0(w_*)-(w_*-a)Q_0(w_*)[B'(a)+2B(a)/a]
                =-a^3w_*(w_*-a)^3/2880\ne0 .
\]

If the linear root is canceled, \(b=a\), the degree-at-most-four \((X-a)R_3-\lambda_*\nu-4R_1Q_0\) instead vanishes at the five calibrated offpole roots, so is identically zero. Offpole \(U_{AA}=4Q_0(Y)U_A/(Y-a)^2\), and \(Q_0\) vanishes over the reals only at \(Y=0\). Scan backward using the true \(U_AD=0\): if later \(U_A\) is supported only at zero and later \(U_{AA}=0\), then the current commutator read is \(Y_i(U_{AA})_i\). At every nonzero clock this gives \(U_{AA}=0,\ U_A=0\) (the pole has the actual \(U_A\) factor); at zero the ratio already kills \(U_{AA}\). Hence \(U_A Y\mathbf1=0\), contrary to its positive genuine moment \(\int_0^1 y^2 L(y)\,dy\). This proves \(\kappa\ne0\) in all three banks.

### The actual pair cannot repeat

If \(x=Y_{11}=Y_{12}\), this offpole pair must be mixed: two living reads are excluded by concentration; two raw reads yield a local \(W\)-neutral raw contrast because the offpole restriction of \(W\) has rank at most one (also at the silent reciprocal root). Its true pure clock preimage would put it in \(U\) despite being supported after 6. Thus \(x\) is proper. The actual \(x\)-fibre of \(E_5+\mathbb RT\) is full. It must have the one extra head feature, or all its raw axes would be core. Hence \(Q_1(1-x)=0\). Dividing the scalar marker by \(Q_1\) gives \(\theta=F_0/Q_1\) of degree five with \(\theta(1-x)\ne0\). Subtract the \(U+T\) components of \(\theta(C)\mathbf1-w\) away from \(x\), using invariant clock fibres. At \(x\) all its other raw coordinates are early \(U_x\)-pivots (raw dimension is \(\dim U_x+1\) and \(U\) is detected through 6). Clear them by \(U_x\). This produces a genuine \(z_x\in E_5+\mathbb RT\) supported on 11/12, normalized to living read one.

The five paid moments \(\beta Y^jAz_x=\beta_x x^{j+1}/(j+2)\), \(0\le j\le4\), use the true scalar primitive (cost at most \(1+4+6=11\)); the terminal term is invisible on both sides. Put \(Q_x(X)=\prod_{\mathrm{proper}\ d\ne x}(X-d)\). Their \(Q_x\)-combination gives
\[
 (Az_x)_{\mathrm{live}}=d_x=\frac{\int_0^x vQ_x(v)\,dv}{xQ_x(x)}\ne0 .
\]
Literal-origin support and the zero terminal \(\beta\)-read justify ignoring the endpoints. This is impossible if 11 lives, by strictness. If 12 lives, \(d_x=A_{12,11}(z_x)_{11}\). The actual \(U_{AA}\) stops at 11, so \(U_{AA}z_x=\beta_x M(x)\) gives \(U=(U_A)_{12}/\beta_x=M(x)/d_x\). Exactly one of 13/14 lives: their two raw zeros would be two distinct affine \(R_1\)-roots, and two living would exceed the Lobatto census. Write their clocks \(v,q\), where \(v\) lives and \(q\) is the raw affine root.

For \(B_*=(x-q)(x-v)\), the 12th \(VYD\)-read is \(B_*(U_A)_{12}\). In the actual 11th read retain the row-12 path:
\[
 (VYD)_{11}=B_*(U_A)_{11}
         -[(2x-q-v)(U_A)_{12}+B_*V_{12}]A_{12,11}.
\]
Indeed \(VYA=U_A Y-U_{AA}\), and the row-12 contribution to \(VY^2 A-(q+v)VYA+qvU_A\) is \(B_*V_{12}A_{12,11}\). Pair with \(z_x\) to get
\[
 L(x)=\left[\frac{V_{12}}{\beta_x}+\frac{2x-q-v}{B_*}U\right]d_x,\qquad
 \frac{V_{12}}{\beta_x}=(x-a)\left[x-\frac a2+
 \frac{U-L(x)}{(x-a)R_1(x)}(1-a/(2t))\right],
 \quad R_1(x)=\frac{(t-a)(x-q)}{4(t-q)} .
\]
The [shared exact replay](erk12-seventh-phase-six-label-lobatto.py), \(\mathtt{--two-escape-proper-sole-local-repeat}\), checks the five nonzero primitive numerators at the split place 1277 (product 722), and all 120 distinct proper \(a,u,t,x,v\) roles. Recovery and read denominators are units; the product of \(R_1(x)(x-q)(x-v)\) is 566, and the product of the required zeros is 255. This contradicts the living-12 order. Both conclusions thus hold at the actual proper-pole checkpoint, without a grade-seven projected or living scalar identification.

## Proper sole-local inlet: the calibrated distinct cross is impossible

Keep the actual proper checkpoint just earned, with the actual first-two normalization \(1,r^3(6r^2-15r+10)\) of the [calibrated four-core Hermite gate](ERK12-FOUR-CORE-HERMITE-GATE.md#two-exact-ranks-force-the-gate), \(F_4\subset U,\ f_3=2,\ f_4=3\), and no duplicate physical rows. The preceding cuts make \(\kappa\ne0\) and \(Y_{11}\ne Y_{12}\), so \(U_AD=0\) forces \(A_{12,11}=0\). Consequently \(U_{AA}\) stops at 10 and \(U_{AAA}=U_{AA}A\) at 9. This section excludes the distinct cross in that calibrated chart.

### The genuine primitive pencil

Choose the nonpure true \(r_0\in E_5\) zero through 10 as above, with reflected model \(P\), \(P(1)=0\). Put \(m_j=\int_0^1 x^jP(x)\,dx\) and \(JP(x)=\int_x^1P\). The three paid zeros \(U_{AA}r_0,\ U_{AA}Yr_0,\ U_{AA}Ar_0\) give
\[
 m_4=2am_3,\qquad 3m_5=10a^2m_3,\qquad m_6=5a^3m_3 .
\]
Use \(F=J^2P\) only as a **scalar polynomial**, not an actual seventh living read. Integration by parts gives \(\int y(y-a)F(y)R(y)\,dy=0\) for \(\deg R\le2\). On \((1-X)^3\mathcal P_4\) the actual degree-eleven Lobatto quadrature makes this a rank-three test on the four proper \(y\ne a\). Its two-dimensional kernel is
\[
 F_1=(1-X)^3J_4,\qquad F_2=(1-X)^2J_4+2J_4(1)G,\qquad
 J_4=D_5/[132(X-a)],\quad G=J[F_0(1-X)],\quad F_0=XD_5 .
\]
Indeed \(G'=(1-X)D_5\); Jacobi orthogonality against \(X(1-X)\) verifies the moments including \(\int G=\int XG=0\), and the first parts of \(F_1,F_2\) give independent \(\int F_i,\int XF_i\) via the ordinary weights at 0 and \(a\). This retains the nonraw primitive alias. For \(P=(A_0F_1+B_0F_2)''\), at proper \(x\ne a\)
\[
 JP(x)=-(1-x)^2J'_4(x)[(1-x)A_0+B_0],\qquad
 \frac{P(x)}{(1-x)^2D'_5(x)}=
  -\frac{2}{132}\frac{\mathcal P(x)}{x(x-a)^2},\quad
 \mathcal P=A_0[(2-a)X-a]+\frac{B_0}{1-a}[X^2+(2-3a)X+a^2-a].
\]
No proper site living through 10 is possible: its \(P(g)=JP(g)=0\) would use only true raw \(F_5,F_6\); \(B_0=(g-1)A_0\) then reduces the second numerator at \(g\) to a nonzero multiple of \(g(g-a)(g+1-2a)\). The split-place check certifies the last factor. Thus the taps are mixed with one living checkpoint or both raw with both checkpoints living; two distinct raw checkpoints cannot both use the single affine root of \(R_1\).

### Recover the next paid cutoff polynomial

Write \(R_1=k(X-q)\) with its already calibrated slope and root. Use \(S,\ell\) from the common bank (including \(\ell=X-a\) in the canceled case). At offpole coordinates \(U_A=\beta L+\rho S(Y-a)\ell(Y)(Y-q)\), \(U_{AA}=\beta M+\rho S\mathcal H(Y)\), \(\deg\mathcal H\le4,\rho\ne0\). Raw reads considered here cannot be at the old proper pole or a proper unmarked living checkpoint: their actual zero \(U_{AA}\)-read would give a local raw contrast at the pole or contradict the required nonzero offpole correction at the living clock. Raw offpole repeats and quiet raw zero reads are forbidden core contrasts/axes as above. The two raw roots considered below are distinct, off proper, and their \(S\)-reads nonzero.

The true crossed equation at 11/12 is \(U_{A,i}=\rho\chi S_i(Y_i-a)(Y_i-u)(Y_i-t)\) for \(\chi\ne0\). Here \(Z\) is represented by \(S\prod(Y-a,u,t,c,d)\); the zero adjacent tap removes both direct and indirect paths through 12, so the usual \(VYD\) two-tap identity holds at 11 too.

* **Mixed:** write \(y,e\) for its living and raw labels and \(v,q\) for the living and raw checkpoints. Actual \(JP(y)=0\), hence \(A_0=1,\ B_0=y-1\); the supported \(U_A(Y-e)(Y-y)r_0=0\) gives \(e=(y-a)m_3/(3ym_2-m_3)\). Factor \(\mathcal H=(X-e)(X-q)H_2\). The quadratic \(H_2/4\) interpolates \(\ell(x)Q_0(x)/[(x-a)(x-e)]\) at \(u,t,v\). At the crossed living \(y\) it obeys
  \[
    (y-a)(y-q)(y-e)(H_2/4)(y)=Q_0(y)[\ell(y)(y-q)-\chi(y-u)(y-t)],
    \qquad \chi=\ell(e)(e-q)/[(e-u)(e-t)] .
  \]
  A vanishing \(S_y\)-read would contradict the true weighted \(U_A\) there. Write \(E(\ell)\) for this linear comparison. Unit \(E(1),E(X-a)\) exclude the constant and canceled banks and recover \(b=E(X)/E(1)\) in the other bank.
* **Both raw:** write \(v,w\) for the living checkpoints, \(T_2=(X-e)(X-z)=X^2-sX+p\) for the raw taps, \(\mathcal H=T_2H_2\). The scalar atom below and the two unmarked zeros at each offpole proper node give
  \[
     X(X-a)\ell(X)(X-q)=c_0T_2(X)\mathcal P(X)+\gamma J_4(X),\quad c_0\ne0 .
  \]
  Indeed \(H_2(x)=4\ell(x)(x-q)Q_0(x)/[(x-a)T_2(x)]\) there; use the displayed \(P\)-value and actual Lobatto \(\beta_x\). Modulo \(T_2\), the true crossed equation cancels \((X-u)(X-t)\) to give \(\chi X(X-a)\equiv\gamma(X-v)(X-w)\). Here \(\gamma\ne0\) (else a tap is \(a\)) and \(\chi\ne\gamma\) (else \(vw=0\)). Thus \(p\ne0,\ s=a+np,\ n=(v+w-a)/(vw)\). The paid \(U_A T_2(Y)r_0=0\) gives \(3m_2=nm_3\); take \(A_0=an-1-132aJ_4(a),\ B_0=132aJ_4(a)-(an-1)(1-a)\). Substitution at 0 and \(q\) gives
  \[
     p=-q(q-a)\mathcal P(q)/[(1-qn)\mathcal P(q)-\mathcal P(0)J_4(q)/J_4(0)].
  \]
  Then \(Z_4=T_2\mathcal P-p\mathcal P(0)J_4/J_4(0)\) is proportional to \(X(X-a)(X-q)\ell\). Its checked fourth coefficient and \(Z'_4(a)\) exclude constant and canceled banks, and give \(b=-[X^3]Z_4/[X^4]Z_4-a-q\) in the reciprocal case.

For the **proper atom**, use the same selected-pool argument as in the zero-cross proof with the two true raw factors \(T_{\rm r}=(X-e)(X-q)\) or \(T_{\rm r}=T_2\). In detail, the twelve-or-thirteen scalar classes and seven head pools give all foreign classes effective. All proper pools are nonzero, by effectiveness with an extra, and otherwise their sole living \(S\)-read offpole and the actual \(U_{AA}\) pole pool (the other raw axes there are core). Without an extra the five foreign early labels give \(T_{\rm f}=T_{\rm r}Q_5\) and \(Q_1(1-X)P+\zeta F_0(1-X)=\gamma(1-X)Q_5\). The same constant/zero-root/absent-root head moment cancels \((1-X)N/[(X-1)^\delta Q_1(1-X)]\) to a constant in the selected scalar kernel. With an early extra the four foreign fits give \(T_{\rm f}=T_{\rm r}Q_4\) and the pooled proper probe numerator \(\gamma(1-X)Q_4\); at an ordinary proper extra this follows by the zero total head moment, while an early zero or seedless feature forces \(\zeta=0\). If a late extra occurs, only numerical zero is possible, and its pooled \(X-1\) supplies the missing raw factor. Thus at proper labels \(S_xr_0=C_*/[D'_5(x)T_{\rm r}(x)]\), with \(C_*\ne0\): a zero fit would force at least three offpole proper zeros of \(P\), impossible by the quadratic \(\mathcal P\). Pairing the actual \(U_{AA}\)-reads with \(r_0\) proves the atom \(\beta_xP(x)\propto H_2(x)/[D'_5(x)M(x)]\) used above. A proper feature does not justify pooling an unweighted pole correction from earlier raw stages.

For the **next actual row**, \(U_{AAA}-\beta M_1\) lies in \(L_6\), with \(M_1=\mathcal J_\beta M=X^3(5a^2-6aX+2X^2)/240\) (true absolute grade six). Its offpole correction is \(\rho S\mathcal B(Y)\), and \(\mathcal B=T_{\rm r}B_3\). The actual support pairs \(U_{AAA}\odot r_0=0\) on every fibre; at the pole use \(r_a r_0=0\) and \((a-b)S_a r_0=-\nu h_a r_0\), not an assumed unweighted pole pool. Hence \(B_3\) is cubic at most, proportional at all five proper \(x\) to
\[
                      \frac{x^2(5a^2-6ax+2x^2)P(x)}
                           {(1-x)^2D'_5(x)} .
\]
The checked \(\mathcal B\)-values at \(b,1\) and all proper nodes are nonzero. A hidden seedless head at \(b\) or an early numerical-zero extra must occur at physical 10: the local pullback/Hermite value basis gives the first three seeded nonzero reads, and the true fourth commutation makes the head read zero at a seedless or zero distinct clock. At 10 the nonzero extra \(S\)-read would contradict the actual \(U_{AAA}=0\); \(\mathcal B(1)\ne0\) also bars numerical zero at a raw tap. A proper extra cannot be at 10 either. Offpole use its nonzero extra read; at \(a\), the two raw 10/15 zero reads force \(\mathcal B(a)=0\), since \(S,r_a\) on that pair must be independent or there is a forbidden core contrast. Thus physical 10 is a foreign seeded read, distinct from the later raw factors, and \(B_3(Y_{10})=0\).

### The first-four shape and its double anchor

The first five retained nonorigin labels through 10 are now distinct, nonzero and seeded. A proper extra among the first four cannot be seedless, by the same Hermite identities; all other retained early labels are foreign seeded. Use forward notation \(P_0(X)=P(1-X)\), \(\xi=1-Y_{10}\), and \(K_4\) for the first four retained forward labels. For the actual Hermite profile \(F_H\), the genuine identities \(v=\epsilon F_H(C)-\omega=B\epsilon F'_H(C)\), \(Cv=B(C\epsilon F'_H(C)+v)\) give \(v=0\) through the third (both first derivative inputs vanish), and \((c_4-c_3)v_4=0\), hence \(v_4=0\). The true zero \(r_0\)-reads and actual terminal marker now give **two whole polynomial identities**:
\[
        P_0+\zeta F_H=\eta X K_4,\qquad
        Q_1P_0+\zeta F_0=\gamma X(X-\xi)K_4 .
\]
They also hold at a proper feature (both \(Q_1,F_0\) vanish there). The nonzero model and five seeded early zeros force \(\zeta\ne0\); the previous fit has \(\gamma\ne0\), and \(P'_0(0)\ne0=F'_H(0)\) gives \(\eta\ne0\). Eliminate the hull and rescale to \(\widetilde F_H=(\gamma/\eta)F_H\). Its double anchor at zero and its last division determine the entire shape:
\[
 \widetilde F_H(X)=\frac{F_0(X)+(mX+n)P_0(X)}{X-\xi},\qquad
      n=\frac{1}{P'_0(0)},\qquad
      m=-\frac{F_0(\xi)+nP_0(\xi)}{\xi P_0(\xi)} .
\]
In particular \(n\) uses \(F'_0(0)=-1\); no affine-head root is being reduced. The true first-two head normalization makes \(f(X)=\widetilde F_H'(X)/X\) a cubic with a pair in ratio two: after restoration of the first clock \(a_0\), the Hermite derivative has factors \(X,\,2X-a_0,\,X-a_0,\,X-r a_0\). Thus the padded \((3,3)\) resultant of \(f(X),f(2X)\) vanishes at the actual clock data. The common root \(a_0/2\) need never be reduced, even if residual roots coalesce.

Run the [shared replay](erk12-seventh-phase-six-label-lobatto.py) with \(\mathtt{--two-escape-proper-sole-local-distinct}\). At the split place 1277, the tail products are 614 on the early-proper guard; mixed \(93,281,949,594,640\), and both-raw \(594,339,1139,612,1117\), over 120 roles each. For the shape \(P_0\) and \(B_3\) only the 20 mixed \((a,y)\) and 30 both-raw \((a,\{v,w\})\) choices matter. The cubic leading coefficient, anchor derivative and denominator norms are units, so the actual \(Y_{10}\) is integral and the monic division and padded resultant can be taken in \(\mathbb F_{1277}[Y_{10}]/(B_3)\). Its norm products are **694 and 525**, excluding a true common root without choosing sharp residual degrees or any early-clock residues. This rules out the distinct nonzero cross and therefore excludes the **calibrated proper one-local inlet** under the exact aligned two-escape hypotheses above.

## Proper two-local inlet: admission of the other host, and exclusion of physical 12

**Scope.** Real aligned strict width-19 ordinary ERK12, the same calibrated wholly raw \(F_5=U+\mathbb Rw\) two-escape phase with invariant four-core \(U\) detected through 6 and its actual first-two head normalization, the original proper 15/16 inlet \(a\), and **two** local sixth lines. Keep the genuine sixth and fifth adjoint rooms and actual concentrated seven Lobatto pools. Write the second local host \(s\ne a\), with
\[
             W=hP_3+\mathbb R(r_a-r_s),\qquad
             L_6=hP_4+\langle r_a,r_s\rangle
\]
from the existing two-local bank. This proves that \(s\) must be one of 17,18,14,13,12, then excludes the new final host \(s=Y_{12}\) (that clock has not occurred in \(u,t,Y_{14},Y_{13}\)). It includes the raw-literal-origin stage-12 endpoint and assumes neither \(h\odot U=0\) nor wholly raw \(F_6\) there. It leaves the other four host locations open.

### The actual host admission

The earlier proper inlet occupancy test still works if a nonliteral numerical-zero site lives. After signed concentration any possible nonzero weighted \(Av_0\)-support in 16–18 lies at reflected proper values (residue 3 at five) or numerical zero \(Y=1\). The true quadratic mask with two support labels \(x,z\) gives \(3a^2-4a(x+z)+6xz=0\), with residues \(4,2,4\) on the three possibilities. Thus 16–18 live, and 15 is raw. If literal origin is raw, its contrast with the sole living zero is a nonzero local sixth row, so \(s=1\). It suffices to study \(s\notin\{u,t\}\), \(u=Y_{17},t=Y_{18}\); then all \(a,u,t\) are proper in either origin case.

Use the literal weighted comparison of the [proper checkpoint earner](#earn-the-actual-crossed-checkpoint); its tail formulas and scalar compatibility use only the genuine inlet, \(L_4=hP_2,W=L_5\). Thus \(V\) stops at 14,
\[
 U_A=VA=\beta L+h(Y-a)R_1,\quad
 U_{AA}=VAA=\beta M+hR_3+\lambda(r_a-r_s),
\]
where \(L=X(X-a)^2/4,\ M=XQ_0=X^2(6X^2-15aX+10a^2)/120\), \(R_1=k(X-q)\), \(R_1(t)=(t-a)/4\), and \(q=a/[1+(1-a/u)(1-a/t)]\) is off every ordinary label. The last guard is the same proper-root valuation proof. As in that earner, \(\lambda\ne0\) immediately by \(U_{AA}v_0=0,\ \beta v_0 M(a)\ne0,\ hv_0=0\). The actual companion \(B_*\), with scalar primitive \(J_B=X^2/3-aX/2\), gives \(B_*A=R_*U_A-20U_{AA}/a^2\) once \(VD=0\); \(J_B-R_*L\) is nonzero at every nonzero real clock.

A clock-local anchored raw column killing \(W\) is genuine \(E_6\) and pure: its degree-six model \(P_0=XP_1\) is anchored at literal zero, and its six paid scalar moments vanish by rawness, so \(\int_0^1 X P_1(X)^2\,dX=0\). Thus it is in \(F_5\) by the clock preimage, then \(U\) by locality. Such a column cannot be supported after 6. We use this for an offhost pair of raw peers (restriction rank at most one), a quiet raw on a zero \(U_{AA}\)-read (the true accessory then vanishes), or a raw repeat of the pole at a zero \(U_{AA}\)-read (compare the active \(s_0/h\) ratio with raw15).

Assume \(s\notin\{u,t,Y_{14},Y_{13}\}\). At 14 the strict zeros of \(U_A,U_{AA}\) preclude a quiet site or repeat of old tails, since those tails live properly; thus it is fresh active \(c\), with \(V_{14}\ne0\) by the true \(D_2\) test. The paid \(VD\in W\) loses its accessory on \(Dv_0=0\), and four active roots force \(VD=0\). At 13 the offhost repeat \(c\) is impossible by the true \(B_*A=R_*U_A\) ratio comparison at the zero \(U_{AA,13}\)-read, or the raw-peer test; hence \(A_{14,13}=0\). The actual zero \(U_A,U_{AA}\)-reads now make 13 fresh active \(d\) and \(V_{13}\ne0\). Both \(c,d\) are offhost. At 12 the same ratio and raw tests prohibit all old labels, since \(U_{AA,12}=0\); a quiet offhost living site is also impossible by the scalar comparison. The true sixth suffix rank is six (five active \(h\)-labels and the independent inlet accessory); its prefix line through 12 is \(\mathbb Rr_s\). Thus \(VYD=\kappa r_s\) by the paid support, and the true two-tap read at 12 is \((Y_{12}-c)(Y_{12}-d)U_{A,12}\).

If 12 is offhost, or \(r_{s,12}=0\) there, this makes \(U_{A,12}=0\) at a fifth offpole unmarked read. The word “unmarked” means here either offhost or an actual zero \(r_s\)-read, not a presumed row model. A quiet site cannot survive both zero rows: raw gives a core axis, living gives nonzero \(\beta L\). The five actual zeros at \(u,t,c,d,Y_{12}\) would give five distinct roots of
\[
                   (X-a)R_3-4R_1Q_0
\]
of degree at most four and nonzero value at \(a\). Consequently \(Y_{12}=s,\ r_{s,12}\ne0\). This also gives \(U_AD=0\): the true row lies in \(L_6\), stops at 11, and the sole prefix row \(r_s\) reads 12. If \(s=1\) and literal origin is raw, \(r_s\) is proportional to \(e_j^*-e_1^*\) for the sole living zero \(j\), so \(j=12\). This includes the first-living-zero **stage 12** endpoint, without requiring that it is first living. If that stage is living, no raw at 14 or 13 can share it: the zero weighted rows and \(R_1(1)\ne0\) would make a literal silent core axis (earn \(VD\) at 14 and the adjacent zero at 13 in that order). Thus there is no extra first-living-zero chronology outside the final-host endpoint.

### A single late \(h\)-measure

Take a true nonzero \(r_0\in E_5\) zero through 10 with reflected scalar \(P\), \(P(1)=0\). Its model is nonzero. Indeed the local head pools \(h_xw^x\) cannot all vanish: together with \(r_aw^x=r_sw^x=0\) this would put each \(w^x\) in \(W^\perp\), hence local pure fifth and then \(U\). The five paid head moments give at least six nonzero head pools. A pure nonzero \(r_0\) would supply a head representative supported on at most five raw sites after 10, impossible (16–19 live); replacing \(w\) by \(U\)-corrections leaves these pools unchanged. We always use
\[
        U_{AA} Ar_0=0,\qquad
        \int_0^1 y M_1(y)P(y)\,dy=0,\qquad
        M_1=X^3(2X^2-6aX+5a^2)/240.
\]
The first zero is actual (the primitive starts at 12 but \(U_{AA}\) stops at 11); the second is its true absolute \(5+6\) pairing. Neither claims an individual sixth living read is scalar if literal origin is raw. At every proper living site the actual \(r_0\)-read is scalar by rawness of \(F_5\). At numerical zero it vanishes by the true anchor and at terminal \(\beta=0\).

When \(h_x r_0\) is supported on the six specified late labels below, its five \(hP_4\) moments give barycentric weights, including a possible zero common scale. The scale cannot vanish: on proper fibres away from a repeated marked host, actual \(U_{AA}\) is zero on the probe support and the local correction kills \(r_0\), so \(\beta_x M(x)P(x)=-R_3(x)h_xr_0\). Earlier proper model reads are already zero. If a proper repeated host still remains, the true \(M_1\)-moment then kills its lone possible model value. Thus a zero scale would make \(P\) vanish at all proper nodes and the anchor, impossible.

### Zero cross at the final host

If \(\kappa=0\), \(U_{A,12}=0\). If 11 repeats \(s\), two raw members are impossible: their zero \(U_{AA}\)-reads give the equal accessory-to-\(h\) ratio (or a silent axis), a forbidden raw contrast. The only possible mixed order is living12, raw11 (a raw proper or numerical-zero 12 cannot be an active affine zero). If \(Y_{11}=x\ne s\), the exact local test \(r_s r_0=0\) and its nonzero 12-read give \((r_0)_{12}=0\). Physical 11 is then fresh off the old labels by the same zero-\(U_{AA}\) ratio/raw tests and may be raw or living. In either chronology \(U_{AA}\) stops at 10, so its true first moment on \(r_0\) is zero as well.

* If all \(u,t,c,d\) live, they and \(a\) are the five proper labels. The sixth \(h r_0\) label is the raw 11 clock \(x\), or numerical zero \(x=1\) in the repeated endpoint pair. On proper \(y\) the barycentric weights are proportional to \(1/[(y-x)D_5'(y)]\). Let \(B_4\) interpolate \(R_3(y)M_1(y)/M(y)\) on the five proper labels. The \(M_1\)-moment gives \(B_4(x)=0\); the first moment gives \(R_3(x)=0\) by the same partial fractions. The padded \((3,4)\) resultant excludes raw \(x\); at numerical zero the checked unit \(B_4(1)\) suffices.
* If a checkpoint is raw at \(q\), write \(v\) for the other living checkpoint and \(H_2=R_3/(X-q)\); its values at \(u,t,v\) come from the two unmarked zero rows. If the missing proper \(g\) is living through 10, or is \(s\) with \(r_0(s)=0\) from the distinct local test, then \(P(g)=0\). The six-node h-measure uses four contributing proper clocks \(a,u,t,v\), raw \(q\), and raw \(x=Y_{11}\) (or numerical zero \(x=1\) at the repeated endpoint). After canceling the \(q\)-factor in \(R_3\), the two moments give \(H_2(x)=B_3(x)=0\), where \(B_3\) interpolates \(H_2 M_1/M\) on those four proper clocks. The padded \((2,3)\) resultant, or \(B_3(1)\) at the endpoint, excludes this.
* Otherwise the fifth proper \(g\) is living at 11, or it is the repeated proper host living at 12. The h-measure uses the five proper labels and raw \(q\), so its proper weights have denominator \((y-q)D'_5(y)\). The actual zero \(U_{AA}\) pairing now gives \(\sum H_2(y)M_1(y)/(D'_5(y)M(y))=0\) over the five proper labels. The exact unit excludes it.

These are partial fraction identities for polynomials interpolated on the indicated **proper** nodes; the omitted numerical-zero model read is zero, not a restriction on its stage weight.

### Nonzero cross at the final host

At 12, \(U_A\ne0\). If 11 had a different clock, \(U_AD=0\) would give \(A_{12,11}=0\); it is offhost, so \(VYD_{11}=0\) and the two true tap identity then gives \(U_{A,11}=U_{AA,11}=0\). Before dividing the two differences, old clock repeats are excluded by the zero-\(U_{AA}\) ratio and raw tests. This is the forbidden fifth unmarked root. Hence 11 also has clock \(s\). Two living reads are unavailable. If \(s=1\) with raw literal origin it is the already identified living12 endpoint. For that endpoint, \(P(1)=0\) and the true second moment again gives \(B_4(1)=0\) or \(B_3(1)=0\) as in the zero-cross proof; no \(F_6\) scalar trace is used there.

For **two raw reads** at \(s\), \(h_{12}R_1(s)\ne0\), \(R_3(s)\ne0\) by \(r_{s,12}\ne0\) and the zero \(U_{AA,12}\). Put \(T_c=(X-c)(X-d)\), \(W_0=1-a/(2t)\). The actual read including the row-12 term is
\[
 (VYD)_{11}=T_c(s)U_{A,11}
          -[(2s-c-d)U_{A,12}+T_c(s)V_{12}]A_{12,11}.
\]
In this formula \(U_{AA,11}=U_{A,12}A_{12,11}\). The tap \(A_{12,11}\) is nonzero, or the two zero \(U_{AA}\)-reads would give a forbidden raw contrast on \(s\). Substituting \(VYD=\kappa r_s\), the raw weighted row at 12, and this formula at 11 gives the necessary actual polynomial
\[
 E(s)=0,\quad E=[(2X-c-d)R_1+T_cW_0]R_3-T_c(X-a)R_1^2 .
\]
Indeed \(\kappa/\lambda=T_c(s)(s-a)R_1(s)/R_3(s)\) from 12, and at 11 the terms independent of \(A_{12,11}\) cancel. If all unmarked \(u,t,c,d\) live, \(s\) is nonproper and the six-node h-measure and true \(M_1\)-moment give \(B_4(s)=0\) as above. If there is one raw \(q\), a proper \(s\) would be the missing proper \(g\) (living through 10), ruled out directly by \(E(g)\). Otherwise \(g\) is living earlier and its model zero makes the same \(B_3(s)=0\) after canceling \(q\). Both padded resultants for \(E,B_4\) and \(E,B_3\) are units.

For a **proper mixed pair**, literal origin lives (a raw literal origin would force \(s=1\)); hence true \(F_6\) is wholly raw. There is one raw checkpoint \(q\) and one proper \(v\), since \(a,u,t,s\) already give four proper living sites. The six late h-labels are exactly the five proper and \(q\). Normalize their nonzero scale to \(h_xr_0=1/[(x-q)D'_5(x)]\) at proper \(x\). With \(H_2=R_3/(X-q)\), the proper model values are then determined by
\[
    \beta_xP(x)=-H_2(x)/[D'_5(x)M(x)]\quad(x\ne s),\qquad
    M_1(s)\beta_s P(s)=-\sum_{x\ne s}M_1(x)\beta_xP(x).
\]
The anchor \(P(1)=0\) makes this a unique degree-five model. If 11 lives, true \(JP(s)=0\) by strictness, contradicted by the exact proper model. Now suppose 12 lives.

### The proper mixed 12 receiver: an earlier true cutoff

The genuine grade-six row \(U_A(Y-s)A=U_{AA}(Y-s)-U_{AAA}\) stops at 9: \(U_A(Y-s)\) has zero reads at both 11 and 12. Its scalar density is \(\beta M_s\), \(M_s=(X-s)M-M_1\), and its correction is \(hR_4+\lambda_a r_a+\lambda_s r_s\) in the true \(L_6\). The raw \(q\)-read gives \(R_4(q)=0\), so \(R_4=(X-q)B_3\). Multiply the actual zero support by \(r_0\) and use \(r_a r_0=r_s r_0=0\); the cubic is determined on the five proper labels by
\[
                        B_3(x)=-\beta_x M_s(x)P(x) D'_5(x).
\]
At physical 10, raw, its clock is not \(q\) (forbidden offhost raw peer). If at \(a\) or \(s\), the actual pair with raw 15 or raw 11 must have independent \(h,r_a\) or \(h,r_s\) reads; otherwise there is a local core contrast after 6. Their two zero row reads thus force \(B_3(Y_{10})=0\). At an offhost raw10, \(h_{10}\ne0\) or it is a literal core axis, giving the same conclusion. This uses no wholly raw seventh space.

All five retained nonorigin reads through 10 are raw and distinct. Indeed the saturation of \(\langle\mathbf1,U,T,w\rangle\) has codimension two and keeping only scalar/core loses at most one feature (at the root of \(Q_1\)). There are \(12-\epsilon\) scalar classes, six ordinary preterminal and \(6-\epsilon\) foreign, \(\epsilon=0,1\). The six nonzero head pools give every foreign scalar class effective, and a nonzero extra head pool if present. At either proper host the single raw quotient slot is already consumed (15 at \(a\), 11 at \(s\)) unless the extra head is there; then only one earlier raw read can be added. Offhost a scalar class gives a single seeded retained read, or a lone seedless extra when its scalar is absorbed by the marker. Hence first-four clocks are distinct, and the local-\(W\) pullback plus the actual Hermite comparison gives four nonzero seeded reads there: the first three by the true value basis, the fourth by \(v=B\epsilon F'_H,\ Cv=B(C\epsilon F'_H+v)\), where the first two derivative inputs vanish, giving \((c_4-c_3)v_4=0\). Any zero-clock or seedless extra in these four would have nonzero head yet zero Hermite head read. A numerical-zero clock at the fifth (10) is excluded by \(B_3(1)\ne0\).

Write \(P_0(X)=P(1-X)\) and \(\xi=1-Y_{10}\). The physical first-four Hermite profile \(F_H\) is calibrated and has a double anchor at zero. If the fifth is seeded, true early fits give \(P_0+\zeta F_H=\eta X K_4\) and \(Q_1P_0+\zeta F_0=\gamma X(X-\xi)K_4\), where \(K_4\) is the first-four root product. The nonzero \(\zeta,\eta\) follow from the five distinct seeded clocks and the checked \(P'_0(0)\ne0\). Also \(\gamma\ne0\): otherwise a polynomial quotient \(P_0\propto F_0/Q_1\) would force at least three of the four proper off-host model values zero, contradicted by the degree-two \(H_2\) and their nonzero total normalization. In the hidden seedless case at 10, \(\zeta=0\), so \(P_0\propto XK_4\); the affine marker has root \(\xi\) and agrees with \(F_H\) at the four seeded reads, hence \((X-\xi)F_H-F_0\) after common rescaling is divisible by \(P_0\). **Both branches give exactly the same normalized shape**
\[
 \widetilde F_H(X)=\frac{F_0(X)+(mX+n)P_0(X)}{X-\xi},\qquad
 n=1/P'_0(0),\quad m=-\frac{F_0(\xi)+nP_0(\xi)}{\xi P_0(\xi)} .
\]
The value of \(n\) uses the double anchor \(F'_0(0)=-1\), and the unit guards for \(m\) are checked on the actual \(B_3\)-quotient. The calibrated \(\widetilde F_H'/X\) has the genuine root pair \(a_0,a_0/2\) (first forward clock \(a_0\)). The padded resultant of \(f(X),f(2X)\) for that cubic must vanish.

**Exact place.** The [shared replay](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-proper-two-local`, checks the five proper labels at 1277 and all 120 ordered roles per weighted test. For \(E,B_4\), \(E,B_3\), \(E(g)\), \(B_4(1)\), \(B_3(1)\), \(R_3,B_4\), \(H_2,B_3\), and the direct \(H_2\) sum, the nonzero products are \(78,190,952,413,719,4,170,275\). In the proper mixed case the four products for \(JP(s), B_3(1),P'_0(0)\) and the padded root-pair norm are \(603,591,730,225\). The padded half-root check shares the existing proper sole-local algebra. The cubic leading and all inverted factors are units; its quotient permits reduction of \(Y_{10}\) and synthetic division without reducing the unknown first clocks or any raw root in the padded tail resultants. This completes the actual final-host \(s=Y_{12}\) exclusion in the stated calibrated proper two-local phase, including the literal-raw endpoint. No broader claim is made.

## A raw-literal numerical zero in the proper two-local chart is later than 12

Keep the same proper two-local inlet and suppose literal origin is raw, with living numerical zero at physical \(j\). After actual signed concentration its unique local line is \(r_1=e_j^*-e_1^*\), so the other host is \(s=1\) in reflected units. Concentration fixes \(E_5\) pointwise (its living reads agree in each clock class) and respects both clocks and chronology, preserving the original four-core pivots, weighted inlet and actual first-two head normalization. We first rule out early \(j\) by the true sixth comparison, without presuming a wholly raw \(F_6\) or imposing which proper sites live earlier.

### From the actual Hermite gate to the first five retained reads

In the chronological \(U\)-quotient write \(\epsilon,\omega,B,C\) for seed, head, strict advance and normalized forward clocks, using the physical first nonzero retained clock \(z_0\) as scale. No local row annihilates the projected true \(E_6\), by its clock-respecting pullback to \(W\). The true Hermite residuals \(\mathcal T(P')=\epsilon P-B\epsilon P'\), \(P\in X^2P_4,\ P'(1)=P'(r)=0\), have independent values at the first three distinct seeded nonzero reads \(1,r,s\): double roots at \(0,1,r\) and another root at \(s\) exceed degree six. They span the projected \(F_6\), and any intervening zero seed, zero-clock read or repeat through the third would give a local annihilator. Thus these are the first three actual retained nonorigin reads. The first-two calibration gives \(G(1)=1,\ G(r)=k=r^3(6r^2-15r+10)\) for
\[
 G=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2,\quad
 G'=-60X(2X-1)(X-1)(X-r).
\]
The genuine identities and sixth pure are
\[
 v=\epsilon G-\omega=B\epsilon G',\qquad
 Cv=B(C\epsilon G'+v),\qquad H_*=\epsilon JG-Bv,\quad JG(X)=\int_0^X G .
\]
Every living site has retained \(\epsilon=1,\omega=0\).

#### The critical determinant without the three-head restriction

We need the usual determinant on detecting reads \(1,r,1/2\), either the actual first three, or rows 1, 2 and a distinct fourth with the actual \(B_{4,3}=0\). In either chronology these reads detect the true sixth residual space, and if the intervening \(v\)-reads are zero, the values of \(\omega,C\omega,H_*\) are seeded \(G,XG,JG\). Their determinant divided by the seeds is \(-5r^3(r-1)(2r-1)L(r)/16\) with
\[
                     L(r)=18r^3-39r^2+25r-3.
\]
Here \(L=0\) would give \(H_*=(\alpha+\beta C)\omega\) everywhere; independence of \(\omega,C\omega\) follows from their first two reads. We now exclude this relation at **any** \(r\) with \(L(r)=0\), using the actual marker rather than counting three available heads.

Put \(\Theta=JG-(\alpha+\beta X)G\). Interpolating \(\alpha,\beta\) on \(1,r\) gives
\[
 \Theta=\frac{10 X^2(X-1)(X-r)}{6r^2-15r+10}(A X^2+B_0 X+D_0),
 \quad A=-12r^2+18r-4,\quad D_0=-18r^3+33r^2-15r ,
\]
where \(B_0=18r^3-21r^2-4r+5\). At \(L=0\) its quadratic has roots \(1/2\) and \(s_*=2D_0/A\); both \(A,D_0\) are nonzero there (the unit checks below suffice). Also \(G,JG\) have no common nonzero root when \(L=0\), by their exact resultant modulo \(L\). At any proper living read \(\omega=0,\epsilon=1\), so if \(v\) had remained zero through the first such read, both \(G,JG\) would have to vanish there. Hence there is a first nonzero \(v_i\) preterminal. At every earlier seeded read the identities force \(\Theta(C)=0\). Of these roots only \(s_*\) can supply a nonzero derivative input, since \(G'\) kills \(0,1,r,1/2\). Actual strictness and the commutation at \(i\) therefore give \((C_i-s_*)v_i=0\), and require at least one earlier seeded donor at \(s_*\). The actual marker at that donor and at \(i\) forces \(Q_1(D)=0\), \(D=z_0s_*\): otherwise the marker at \(i\) would still give \(\omega_i=\epsilon_iG(s_*)\). At the donor \(\epsilon\ne0\), hence \(F_0(D)=0\); since \(D\ne0\), it is proper.

The first two reads now pay \((z_0-D)F_0(rz_0)-k(rz_0-D)F_0(z_0)=0\), with \(z_0=D/s_*\). Split the proper roots at 181 as \(52,81,91,101,130\). The leader of \(L\) and the norms of \(A,2D_0\) are units; the actual \(r,D,z_0\) are therefore integral at the extended place with this substitution. In \(\mathbb F_{181}[r]/(L)\) the [same replay](erk12-seventh-phase-six-label-lobatto.py) gives pair-equation norms \(3,173,114,4,78\), product \(145\). None can vanish. This excludes the dependent critical basis without an exact-five or three-head hypothesis.

#### Rule out the early numerical zero in the actual order

In the critical-third case \(v=0\) through four, since the first three derivatives vanish. The independent sixth basis just obtained makes the fourth a distinct nonzero seeded read by the same local test. A living zero through the fifth would read zero in all three sixth basis directions (at the fifth, \(Bv=0\) by the earlier zeros), hence at living zero in all of actual \(F_6\). This is impossible: \(r_1\) is a nonzero local \(L_6\)-line, not in \(W\), and its nonzero sixth-pure read is exactly the living-zero value, the literal origin pure read being zero.

For a noncritical third, a fourth read \(d\ne s\) gives \(B_{4,3}=0\) by commutation, since \(G'(s)\ne0\). The residual basis makes \(d\) distinct, nonzero and seeded. If \(d=1/2\), the critical determinant now uses the actual detecting rows \(1,r,d\), with \(B_{4,3}=0\); the same argument bars a fifth living zero, without a comparison permutation. Otherwise at a putative fifth living zero the two genuine \(v,Cv\) equations isolate the two actual distinct derivative donors \(s,d\), forcing both taps from them to zero. All residual basis reads there vanish, again impossible. If the fourth repeats \(s\), its tap from the third is nonzero by the local test, hence \(v_4\ne0\). At a fifth living zero subtract \(s v_5\) from the commutation: the earlier derivative donors have clock \(s\), so \(B_{5,4}v_4=0\), then \(v_5=0\) gives \(B_{5,3}=0\) as well. The same residual contradiction applies. This handles both fourth orders with no cutoff assumption on the physical tableau.

The living zero is thus at least the sixth retained nonorigin read. Since all four removed pivots occur through physical 6, it is at least physical 11. If it is first living, six later lives are required, with raw15 and 16–19 living; consequently it is 11 or 12.

### Physical 11 is also impossible

If \(j=11\), the shared tail occupancy puts 16–18 living **properly**, so the proper-tail valuation gives \(R_1(1)\ne0\). At a contender \(Y_{14}=1\), 14 is raw and \(r_{a,14}=r_{1,14}=0\). Its literal zero \(U_A\)-read forces \(h_{14}=0\); its raw axis would kill \(W\). The anchored local purity test above would place that axis in \(U\) despite its support after 6. This requires no wholly raw \(F_6\). With 14 offhost the proved first-new-active step gives \(VD=0\). At a contender \(Y_{13}=1\ne c\), the actual adjacent \(VD\)-read forces \(A_{14,13}=0\), hence \(U_{A,13}=0\) and the identical raw-axis veto. Thus \(s=1\) is not among \(u,t,c,d\), and the general host admission forces \(r_{1,12}\ne0\), contrary to the literal support \(\{1,11\}\). No earlier proper living site was assumed absent.

The final-host exclusion above independently rules out \(j=12\). Hence the raw-literal-origin numerical zero is strictly later than physical 12. In this chart it cannot be the first living site: raw15 and the six required later lives would put a first-living zero at or before 12. The remaining raw-origin placements at 13, 14, 17 or 18 are treated next.

## Proper two-local later numerical zeros: the raw origin is impossible

Keep the proper two-local phase just considered: real aligned strict width 19, ordinary order 12, actual calibrated invariant \(U\) detected through 6, wholly raw \(F_5=U+\mathbb Rw\), the original proper inlet \(a\) at 15/16, and exactly two local sixth lines. Suppose literal origin is raw. Signed concentration leaves one nonliteral living numerical zero \(j\), automatically the other local host \(s=1\) in reflected units, with \(r_s=e_j^*-e_1^*\). The established early exclusion gives \(j>12\), and the true tail occupancy gives raw15, proper living16 and the fixed terminal19. Thus \(j\in\{13,14,17,18\}\). Below we exclude precisely those four placements.

Use one true nonzero \(r_0\in E_5\) zero through 10, with reflected model \(P\), \(P(1)=0\). Its model is nonzero. If every \(h w^x\) vanished, the local contrast rows also kill each clock piece \(w^x\), giving a local anchored raw \(E_6\) column there. The actual anchor and its six raw-zero scalar moments make its model zero, and the pure clock preimage puts it in \(U\). This would give \(w\in U\). The five paid head moments thus require at least six such pools. A pure \(r_0\) cannot be in \(U\) by detection through 6, and its nonzero head component needs those six pools (adding \(U\) preserves them). But it has at most five raw positions after 10, since 16–19 live. This proves \(P\ne0\) without a wholly raw \(F_6\). At each living site the \(r_0\)-read is its scalar model, so it vanishes at \(j\), while \(\beta,h\) kill the terminal.

For the six-slot \(h r_0\)-measures below, the five true \(hP_4\) marks give the single Vandermonde kernel. Once the real support and nonzero common scale are earned, a selected proper set \(I\) has the usual barycentric denominators \(I'(y)\) for the monic hull \(I(X)\), together with the factors of the selected raw clocks. The paid \(U_{AA}Ar_0\) uses absolute \(5+6=11\) and weighted density \(\beta M_1\), \(M_1=X^3(2X^2-6aX+5a^2)/240\); it is not a claim about individual scalar grade-six living reads. The replay shares the same p1277 proper interpolation and moment decoder across these cases and the previous final-host test.

### Living zero at physical 17 or 18

#### True checkpoint and the six-pool test

Use the [shared proper-tail occupancy](#the-actual-host-admission): even with numerical zero available, the true two-label mask on the original \(Av_0\)-moments has nonzero residue at five, so 16–18 live and 15 is raw active. Write \(l\) for the proper clock other than \(a,s\) in that tail. The actual weighted rows and scalar compatibility are those of the [proper checkpoint earner](#earn-the-actual-crossed-checkpoint), with
\[
 U_A=VA=\beta L+h(Y-a)R_1,\quad
 U_{AA}=VAA=\beta M+hR_3+\lambda(r_a-r_s),
 \quad L=X(X-a)^2/4,\ M=XQ_0,\ Q_0=X(6X^2-15aX+10a^2)/120 .
\]
Here \(\lambda\ne0\) by evaluation on \(v_0\); \(R_1=kR,\ R=X-q,\ q=a/[1+(1-a)(1-a/l)]\), \(k\ne0\). For all twenty distinct proper \(a,l\), \(q\) is off ordinary labels (the split-place code checks this). The same actual \(D_2\) and compatibility test apply even with \(u=1\) or \(t=1\): the tail \(u,t\) are distinct from \(a,0\), \(R_1(a)\ne0\), and the nonzero scalar ratio difference \(-X^2(6X^2-15aX+10a^2)/(6a^2)\) is unchanged.

At 14 both true \(U_A,U_{AA}\) reads vanish. A raw repeat of \(a\) is a forbidden local neutral contrast with 15. A raw repeat of living \(l\) or \(s\) would be silent by \(R_1\ne0\), then a literal \(W\)-neutral axis because \(r_s\) has no raw read there; living repeats are unavailable. The same quiet checks make 14 fresh active \(c\), \(V_{14}\ne0\). Paid \(VD\in W\) loses its accessory on \(Dv_0=0\), so the four strict active roots give \(VD=0\). At 13 the zero \(U_{AA}\)-read and the actual companion ratio \(B_*A=R_*U_A\) rule out a repeat of \(c\) (or two raw peers at its offhost clock give a core contrast); the true adjacent VD-read then gives \(A_{14,13}=0\). Hence \(U_A,U_{AA}\) are zero there, and the same raw/quiet checks make it the fresh active \(d\). Here \(c,d\) are offhost. All local raw \(W\)-neutral axes/contrasts used here are actual \(E_6\), pure by the anchored raw degree-six moment test, then in \(U\) by locality and the true pure clock preimage. No wholly raw sixth space is assumed.

The \(L_6\) prefix line through 12 is
\[
 Z=r_s-\frac{h}{h_j} B_s(Y),\qquad
 B_s(X)=\frac{(X-a)(X-l)(X-c)(X-d)}
                  {(1-a)(1-l)(1-c)(1-d)}.
\]
Indeed the five active suffix labels and independent inlet contrast give rank six. At 12 the actual \(U_{AA}\) is zero. The old-clock ratio/neutral-axis tests rule out \(a,l,c,d\); a raw repeat of \(s=1\) is allowed at this point, but cannot be silent since \(r_s\) has no raw12 read. A fresh offhost quiet living read also fails the scalar comparison. Thus \(Z_{12}\ne0\) even on a raw \(s\)-repeat. The two paid rows \(VYD,U_AD\in L_6\) stop through 12 and 11, so \(VYD=\kappa Z,\ U_AD=0\).

If \(\kappa\ne0\), \(U_{A,12}\ne0\) by the true two-tap read. At distinct taps 11/12, \(U_AD=0\) forces \(A_{12,11}=0\), hence \(U_{AA}=0\) at both. The same tests rule out old \(a,l,c,d\), and each \(h\)-read is nonzero (including a possible raw repeat of \(s\), at most one since the taps are distinct). Their actual model, after canceling the true two later taps and absorbing the factor \(k\), is
\[
                  U_{A,i}/h_i=k\chi(Y_i-a)(Y_i-l).
\]
This holds on a raw repeat of \(s\): \(r_s\) has no read on that raw coordinate, so the same \(B_s\) formula applies. Two raw distinct marks would be two roots of the affine \(R(X)-\chi(X-l)\), impossible by its nonzero value at \(l\).

On the six specified late labels below the true \(hP_4 r_0=0\) equations give the common barycentric measure. Its scale cannot vanish: the actual zero \(U_{AA}\)-reads force every selected proper \(P\)-value zero when the measure is zero, and every omitted earlier value is already zero. At the pole sum after multiplying by \(r_0\), so \(r_a r_0=0\) cancels the local term. The degree and anchor then contradict \(P\ne0\).

#### The common late decoder

Let \(F(x)=4Q_0(x)/(x-a)\), \(H=R_3/k\). At any unmarked proper node off \(a\), the literal zero rows give \(H=FR\), by eliminating the actual \(\beta/h\). An unmarked raw read is at \(q\), with \(H(q)=0\). A crossed raw \(e\) has \(H(e)=0,\ R(e)=\chi(e-l)\); at crossed living \(y\), \(H(y)=F(y)[R(y)-\chi(y-l)]\). The entirely unmarked raw at \(q\) or crossed raw at \(s\) has no \(r_s\)-accessory read.

#### Zero cross

For \(\kappa=0\), the 12th two-tap value gives \(U_{A,12}=0\), so 12 is a fresh unmarked read, not a raw repeat of \(s\) (which would require \(R_1(1)=0\)). Thus \(U_A\) stops at 11, \(U_{AA}\) at 10. The unmarked \(c,d,Y_{12}\) include at most one raw read \(q\); old offhost repeats at 11 are excluded by the zero-\(U_{AA}\) ratio and local tests. At any proper \(x\) on the probe suffix,
\[
               \beta_x M(x)P(x)=-R_3(x)(h_x r_0).
\]
This sums the actual zero rows against \(r_0\) on that fibre; at \(a\) the local contrast vanishes on \(r_0\), not necessarily on ordinary pools. If all three unmarked sites live, the six h-labels are the five proper nodes and raw 11 clock \(e\) (allow \(e=1\)). The first and second paid moments force \(R_3(e)=B_4(e)=0\) via partial fractions, where \(B_4\) interpolates \(R_3 M_1/M\) on the five proper nodes. If one is raw \(q\) and the missing proper \(g\) is earlier than 11, its model is zero; the six labels are the four remaining proper nodes, \(q,e\). Cancel \(X-q\) in \(R_3\) and the barycentric denominator. The two moments give a common raw root of \(H_2=H/R\) and the cubic interpolant of \(H_2M_1/M\) on the four proper nodes. If the missing proper \(g\) lives at 11, the denominator on the five proper nodes is \((x-q)D'_5(x)\) and the second moment directly gives \(\sum H_2(x)M_1(x)/(D'_5(x)M(x))=0\). These use the actual zero \(U_{AA}\) even if \(U_{A,11}\ne0\). All three tests fail at the split proper place, with respective products \(854,865,253\).

#### Distinct nonzero crossed reads

If both live, one checkpoint is raw \(q\) and the other proper \(v\). Now the six h-labels are five proper and \(q\). After canceling \(R\), the true \(M_1\)-moment gives \(\mathfrak m(H_2)=0\), \(H_2=H/R\). Here for a contributing proper set \(J\), \(\mathfrak m(Q)=\sum_{x\in J}Q(x)M_1(x)/[M(x)J'(x)]\), with \(J(X)\) the monic polynomial of its labels. \(H_2\) is quadratic with prescribed \(F(l),F(v)\) at the two unmarked proper nodes, so a unit check solves its remaining coefficient from \(\mathfrak m(H_2)=0\). At the two marked living nodes, their linear equations for \(\chi\) have nonzero compatibility determinant (product \(484\)).

If the taps are mixed \(e\) raw and \(y\) living and there is a raw checkpoint \(q\), the missing proper model node is early, hence zero. The six h-labels consist of the four remaining proper nodes and raw \(e,q\). Write \(H=(X-e)R(X)\rho K(X)\) with affine \(K\); after canceling the two raw factors the true \(M_1\)-moment is \(\mathfrak m(K)=0\) on those four proper labels. Choose \(K=\mathfrak m(1)X-\mathfrak m(X)\). The unmarked \(l,v\) give \(\rho(l-e)K(l)=F(l)\), \(\rho(v-e)K(v)=F(v)\). Recover \(e\) with unit denominator, and insert the true raw \(\chi=R(e)/(e-l)\) into the living equation at \(y\) after clearing denominators; product \(1242\) is nonzero.

If both checkpoints \(c,d\) live and the marks are mixed, all five proper models contribute. Put \(K_3=(X-l)(X-c)(X-d)\) and let \(J_2\) interpolate \(FR\) at \(l,c,d\). The cubic \(H\) is \(J_2+\alpha K_3\). At its raw root \(e\), exact division gives the polynomial in \(X,e\)
\[
 B_e(X)=\frac{K_3(e)J_2(X)-J_2(e)K_3(X)}{X-e}.
\]
Because \(e\) is distinct from the three proper unmarked labels, \(H=(X-e)B_e(X)/K_3(e)\). The h-measure on five proper labels plus \(e\) now gives \(\mathfrak m(B_e)=0\). The living row and raw relation, using the actual distinct factor \(e-y\), give \((e-l)B_e(y)+K_3(e)F(y)(l-q)=0\). The two polynomial degrees in \(e\) are at most two and three. Their padded resultant product is \(19\), so a raw root cannot exist, however it might reduce.

#### The repeated mixed read needs no local probe

If the taps repeat, their clock cannot be a raw duplicate \(s\) or any other same-clock raw/raw pair off the pole: the restriction of \(W\) to two such raw sites has rank at most one, since the only late numerical-zero accessory is its living site. Nor can both live after concentration. Hence it is a proper mixed repeat at a single clock \(x\). The actual \(h_x r_0\) measure is supported on **at most five** labels \(x,c,d,a,l\): the numerical-zero living read is zero by the scalar anchor and \(h_{19}=0\). The square Vandermonde with \(hP_4\) kills every pool. The true zero \(U_{AA}\) reads at proper later sites off \(x\), multiplied by \(r_0\), now force \(P\) zero at each other proper node (earlier proper nodes already have zero probe). The pole correction again kills \(r_0\). A nonzero \(P\) anchored at 1 cannot have the fifth proper zero at \(x\). But the true supported \(U_{AA}Ar_0=0\) gives only the \(x\)-contribution in its scalar \(M_1\)-moment; the weight \(\beta_x M_1(x)\ne0\). This is a contradiction regardless of the 11→12 tap.

**Replay.** The [shared mode](erk12-seventh-phase-six-label-lobatto.py), `--two-escape-proper-two-local-raw-zero`, checks the five split proper residues at 1277 and the exact calibrated \(q\), all scalar factors, and unit interpolation/recovery denominators. The three zero-cross computations use padded degrees \((3,4)\), \((2,3)\), and the direct sum. The distinct nonzero computations use the two finite crossed tests (\(484,1242\)) and padded degrees \((2,3)\); each tested polynomial retains the stated upper degree in the resultant roles. In the mixed interpolation the code uses \(ze(y)=-B_e(y)\), so the last compatibility has a minus sign in that convention. The earlier replay with the opposite sign is withdrawn; its unchanged first five products remain valid. There are 120 ordered proper-label roles per product, with no need to distinguish the physical order of \(s,l\) (their calibrated scale was canceled) or reduce the unknown raw \(e\) in either resultant. This excludes the two proper two-local placements where numerical zero lives at 17 or 18.

### Distinct 13/14 checkpoints

Here \(j=13\) or \(14\), and the two checkpoints have distinct clocks.

#### Earn the actual cross

The shared three tail moments put 16–18 living at proper \(a,u,t\), with active raw15. Use the weighted rows and true \(B_*A=R_*U_A-20U_{AA}/a^2\) comparison once \(VD=0\), in the published proper-host admission:
\[
 U_A=VA=\beta L+h(Y-a)R_1,\qquad
 U_{AA}=VAA=\beta M+hR_3+\lambda(r_a-r_1),
 \quad L=X(X-a)^2/4,\quad M=XQ_0 .
\]
Here \(Q_0=X(6X^2-15aX+10a^2)/120,\deg R_3\le3,\lambda\ne0\); the inlet gives \(R_1=k(X-q),\,k\ne0\), \(q=a/[1+(1-a/u)(1-a/t)]\) off all ordinary labels. An anchored raw local column killing \(W\) belongs to \(U\) by the true scalar separation and pure clock preimage, impossible after 6. This applies to a raw silent axis off the proper pole at a zero second advance when its \(r_1\)-read is zero; two raw peers off the pole and outside \(\{1,j\}\) likewise have at most one actual \(W\)-functional. A raw proper-pole repeat at a true zero \(U_{AA}\)-read gives the corresponding neutral contrast with raw15. At another proper living checkpoint off both hosts with true zero \(U_{AA}\), a raw peer with the same zero would have \(h R_3=0\): activity makes \(R_3=0\), contradicting that living \(\beta M\ne0\) read. No assertion that the entire core is literal is used.

At 14, \(U_A,U_{AA}\) both vanish. If \(j=13\) and \(Y_{14}=1\), 14 is raw and misses \(r_1\), and \(R_1(1)\ne0\) forces \(h_{14}=0\), a prohibited neutral axis. Otherwise the actual read at 14 is fresh active proper living, raw \(q\), or the living numerical zero \(j=14\). Indeed a raw at \(a\) is excluded by the raw15 contrast and any other raw zero must be the affine root. The true multiplied \(D_2\) test gives \(V_{14}\ne0\), and \(VD\in W\) loses its accessory on \(Dv_0=0\); strict support vanishes at the active \(a,u,t,Y_{14}\), so \(VD=0\).

The distinct clock at 13 gives \(A_{14,13}=0\) by the actual adjacent \(VD\)-read. Its own \(U_A,U_{AA}\) zeros make it active with \(V_{13}\ne0\), either the living numerical zero or proper living or raw \(q\) by the same tests. Write \(f\) for the one checkpoint other than 1. Thus \(f\) is proper living or raw \(q\), with both \(V\)-reads genuinely nonzero. We have \(U_A\) through 12 and \(U_{AA}\) through 11.

The suffix after 12 has five active \(h\)-labels \(a,u,t,f,1\) and the independent inlet accessory on \(v_0\), with \(h_j\ne0\). Its \(L_6\)-rank is six and its prefix line is
\[
 Z=r_1-\frac{h B_1(Y)}{h_j},\qquad
 B_1(X)=\frac{(X-a)(X-u)(X-t)(X-f)}{(1-a)(1-u)(1-t)(1-f)}.
\]
Indeed only the actual living zero reads \(r_1\) in this suffix and it is the only suffix site at 1. At 12 the true zero \(U_{AA}\)-read and the raw-contrast/ratio tests exclude \(a,u,t,f\). If it reads 1, it is raw with \(r_{1,12}=0,h_{12}\ne0\); if it is fresh, activity holds by the raw-axis test or the true offhost living scalar comparison \(J_B-R_*L\ne0\). In either case \(Z_{12}\ne0\). The genuinely paid \(VYD,U_AD\in L_6\) stop at 12 and 11, so \(VYD=\kappa Z,\ U_AD=0\). At 12 the actual two-tap equation is
\[
                  (VYD)_{12}=(Y_{12}-1)(Y_{12}-f)U_{A,12}.
\]

#### Zero cross and crossed repeats are impossible

Use the shared nonzero fifth probe \(r_0\) with reflected scalar \(P\). Put \(m_i=\int_0^1 y^iP(y)\,dy\).

If \(\kappa=0\) and \(x=Y_{12}\ne1\), the true two-tap read gives \(U_{A,12}=0\), so \(U_{AA}\) stops through 10. The unmarked zero rows at \(u,t,f,x\) are four distinct roots of \(N=(X-a)R_3-4R_1Q_0\), degree at most four with \(N(a)\ne0\). Put \(e=Y_{11}\). It cannot equal \(a\) by the actual zero second advance and raw15 contrast. Nor can it be reflected unit 0: its raw axis would require \(h_{11}\ne0\), hence \(R_3(0)=0\), giving a fifth root (all four unmarked labels differ from 0, as \(q\ne0\)). Then \(U_A Y^k r_0=e^k K\), \(0\le k\le2\), \(K=U_A r_0\), and \(U_{AA}\) and its paid first marked and advanced pairings on this probe are zero. The same true moments as in the physical-11 proof give \(m_4=2a m_3,\ 3m_5=10a^2m_3,\ m_6=5a^3m_3\), followed by
\[
 a^2m_2=4K,\qquad a^2m_3/3=4eK,\qquad a^3m_3/3=4e^2K .
\]
Thus \(e(e-a)K=0\), so \(K=0\) and \(m_2,\ldots,m_6=0\). Since \(P=(1-X)P_4\), the weighted square forces \(P=0\), impossible.

If \(x=1\), it is raw and \(U_{A,12}=h_{12}(1-a)R_1(1)\ne0\); the literal two-tap equation and \(Z_{12}\ne0\) force \(\kappa=0\). Physical 11 cannot also be 1: both raw sites would miss \(r_1\) and furnish a neutral contrast. Now \(U_AD=0\) forces \(A_{12,11}=0\), hence \(U_{AA,11}=0\). A repeat of \(f\) is ruled out by the raw-peer or actual proper living zero tests. Therefore the true two-tap identity at 11 gives \(U_{A,11}=0\) (no indirect path via 12). The preceding moment argument applies with the sole \(U_A\)-support clock on \(r_0\) equal to 1. This again contradicts \(P\ne0\). Thus \(x\) is fresh and \(\kappa\ne0\); in particular \(U_{A,12}\ne0\).

If \(Y_{11}=x\), the late support of the \(h r_0\)-measure is at most the five labels \(a,u,t,f,x\), because the only late zero-clock site is the living \(j\) and \(r_{0,j}=0\). Five genuine \(hP_4\)-marks kill this measure. At each proper site other than \(x\), actual \(U_{AA}\) multiplied by \(r_0\) is zero, and the local corrections are killed by \(r_0\); thus \(\beta_y M(y)P(y)=0\) when \(h_y r_0=0\). Any earlier proper site already has \(P=0\). Only the proper \(x\)-value might remain; the true \(U_{AA}Ar_0=0\), with weighted density \(\beta M_1\), \(M_1=X^3(5a^2-6aX+2X^2)/240\), kills it. This would again force \(P=0\). There is no same-clock crossed case.

Consequently \(A_{12,11}=0\) by the actual \(U_AD\) read, and \(U_{AA}\) stops at 10. The proper-repeat and raw-neutral tests at 11 exclude \(a,u,t,f\). If \(Y_{11}=1\) then it is raw active and \(Z_{11}\ne0\), whereas its actual two-tap read is zero, impossible with nonzero \(\kappa\). Thus \(e=Y_{11}\) is fresh off all five suffix labels and distinct from \(x\). At both crossed sites \(h_i\ne0\) by the same actual axis or scalar comparison. This earns all the marked equations without any tail-tap assumption.

#### A six-pool reduction and five small tests

Normalize \(R=R_1/k=X-q\) and scale \(R_3\) and the cross coefficient by the same unit. Put \(Q=(X-u)(X-t)\), \(B=(X-1)R\), \(\phi=4Q_0/(X-a)\). The actual unmarked values and marked reads are
\[
\begin{array}{ll}
 R_3(z)=\phi(z)R(z), & z=u,t,f,\\
 R_3(y)=\phi(y)[R(y)-\chi Q(y)/(y-1)], & y\text{ crossed living},\\
 R_3(e)=0,\quad B(e)=\chi Q(e), & e\text{ crossed raw},
\end{array}
\]
with nonzero \(\chi\). Indeed at marked \(Y_i\) the true \(U_{A,i}/h_i\) is proportional to \((Y_i-a)(Y_i-u)(Y_i-t)/(Y_i-1)\), by \(Z\) and the earned actual two taps. The display then uses the zero \(U_{AA}\)-reads; all divisions are at actual distinct clocks.

The six late effective slots of \(h r_0\) are \(a,u,t,f,e,x\), omitting the live zero \(j\) where \(r_0=0\). Let \(D_P\) be the monic hull of the proper living labels among them and \(T_{\rm r}\) the monic product of the other raw clocks among them. These are distinct; a raw one may numerically equal an **earlier** proper living clock, which has zero model on this probe and is not in the selected \(D_P\). The five true \(hP_4\)-moments give a scalar multiple of \(1/[D_P'(y)T_{\rm r}(y)]\) on the selected proper labels. Its common scale is nonzero, because otherwise \(U_{AA}r_0\) on each true proper fibre would give all proper \(P(y)=0\), and the anchor would force \(P=0\). Canceling all genuine raw factors in \(R_3\), the true second moment gives
\[
 \mathfrak m_P\big(R_3/T_{\rm r}\big)=0,\qquad
 \mathfrak m_P(F)=\sum_{D_P(y)=0}\frac{M_1(y)F(y)}{M(y)D_P'(y)}.
\]
The proper atom before canceling is \(\beta_yM(y)P(y)=-R_3(y)h_y r_0\) up to the common normalization of \(R_3\), with local contrasts killed by \(r_0\). No individual grade-six living scalar read is asserted.

* **\(f\) living, two crossed raws.** \(B-\chi Q\) is a nonzero quadratic with the two distinct raw roots (it is nonzero at \(u,t\)). Thus \(R_3/T_{\rm r}\) is proportional to the affine interpolant of \(\phi(X)/(X-1)\) at \(u,t\). Its moment on \(\{a,u,t,f\}\) is the first unit test.
* **\(f\) living, mixed crossed.** Let \(y\) be the fifth proper living and \(e\) the raw crossed clock. For the interpolation set \(S=\{u,t,f\}\), set \(C_e=\prod_{z\in S}(z-e)\), \(K_h=C_e R_3/(X-e)\). It is the quadratic interpolant with values \(\phi(z)R(z)\prod_{v\in S\setminus\{z\}}(v-e)\). Its moment is a polynomial of degree at most two in \(e\). The living and raw mark give
\[
 (y-1) Q(e)(y-e)K_h(y)-
 \phi(y)\{(y-1)Q(e)R(y)-(e-1)R(e)Q(y)\}C_e=0 .
\]
The left vanishes identically at \(e=y\); divide that factor (actual distinctness), yielding degree at most four. The padded \((2,4)\) resultant is a unit.
* **\(f=q\), two crossed living.** \(K=R_3/R\) is the quadratic through \(\phi(u),\phi(t)\). It is the affine interpolant there plus \(\rho Q\), with \(\rho\) uniquely fixed by \(\mathfrak m_P(K)=0\) (unit slope). The two living linear rows for \(\chi\) have nonzero determinant.
* **\(f=q\), mixed crossed.** Put \(C_e=(u-e)(t-e)\). Now \(J_h=C_e R_3/[R(X)(X-e)]\) is affine through \(\phi(u)(t-e),\phi(t)(u-e)\). Its moment on \(\{a,u,t,y\}\) is affine in \(e\), with unit slope. Substitute its recovered \(e\) in the preceding living/raw equation, replacing \(K_h(y)\) by \(R(y)J_h(y)\); the numerator is a checked unit. This does not invert the raw residue difference \(e-q\).
* **\(f=q\), two crossed raws.** \(R_3/R\) is proportional to \(B-\chi Q\), both having the two crossed raw roots, so \(\phi(u)B(t)-\phi(t)B(u)=0\). The exact check excludes this. A quadratic of degree less than two could not have the two distinct actual raw roots while taking the nonzero value at \(u\).

**Exact place.** At 1277 the proper labels split distinctly, and all calibration and interpolation denominators above are units in the indicated roles. The same mode gives the five count/product pairs \(120/809,\ 120/265,\ 60/209,\ 120/814,\ 60/84\). The mixed resultants use the proved degree pads (they attain those degrees in the reduction). Thus they do not reduce any unknown raw clock. The affine solve uses only its checked unit leader. This completes the stated **distinct** 13/14 zero-checkpoint branch, leaving the genuinely repeated checkpoint and physical17/18 zero-host configurations for their separate proofs.

### Repeated numerical-zero 13/14 checkpoint

Here \(j=14\) and raw13 shares reflected clock \(s=1\).

#### The actual crossing follows the repeated checkpoint

The [shared proper-tail occupancy](#the-actual-host-admission) gives raw active 15, distinct proper living 16–18 at \(a,u,t\); put \(\beta=bY\), \(D=AY-YA-A^2\). Use the true weighted rows
\[
\begin{gathered}
 V=(Y-a)[\beta(Y-a/2)+h\mu],\qquad \mu=1-a/(2t),\\
 U_A=VA=\beta L+h(Y-a)R_1,\qquad
 U_{AA}=VA^2=\beta M+hR_3+\lambda(r_a-r_s),\\
 L=X(X-a)^2/4,\quad Q_0=X(6X^2-15aX+10a^2)/120,\quad M=XQ_0,\\
 R_1=k(X-q),\quad q=a/[1+(1-a/u)(1-a/t)],\quad k\ne0 .
\end{gathered}
\]
Here \(\lambda\ne0\) by the actual inlet paired with \(U_{AA}\); \(q\) is off ordinary labels, including \(1\), by the proper-tail guard (also checked at the split place below). Also \(\mu\ne0\) by the proper-root residue at five. The true primitive of \(U_{AA}\) has density \(\beta M_1\), with \(M_1=X^3(2X^2-6aX+5a^2)/240\). Use the anchored local raw preimage test above; it does not assert that \(F_6\) is wholly raw.

As \(V\) stops at 14, \(U_A\) stops at 13 and \(U_{AA}\) at 12. The living 14 zero of \(U_A\) implies \(h_{14}\ne0\) since \(\beta_{14}L(1)\ne0\). The raw 13 axis would be \(W\)-neutral if \(h_{13}=0\), so \(h_{13}\ne0\) also. The literal zero of \(U_{AA}\) at 13 gives \(R_3(s)=0\) since neither local row reads there. The paid \(VD\in W\) loses its accessory on \(Dv_0=0\), and \(hP_3\) has the four distinct roots \(a,u,t,s\) on its true zero suffix. Thus \(VD=0\).

Put \(V_s=V(Y-s)\). Its support stops at 12, since both checkpoints are at \(s\). From \(VD=0\) obtain the actual row \(V_s A=(Y-s)U_A-U_{AA}\), so at \(x=Y_{12}\) one has \(U_{AA,12}=(x-s)U_{A,12}\). The following freshness check applies at any tap with this last identity and clock \(z\):
* Extra raw \(a\) is impossible: \(U_A(a)=0\), and zeros of \(U_{AA}\) at that site and raw15 make their \(h,r_a\) restrictions proportional, giving a local raw contrast.
* Extra raw \(s\) is impossible: with raw13 the two restrictions of \(W\) have rank at most one (neither raw site carries the living contrast). There is no other living at \(a,s\).
* At a proper \(z\ne a\) offhost, the actual companion \(B_*A=R_*U_A-20U_{AA}/a^2\) compares \(\beta/h\) like at \(u,t\) with coefficient
\[
 J_B-[R_*-20(z-s)/a^2]L
 =-z^2(6z^2-15az+10a^2)/(6a^2)+20(z-s)L/a^2<0.
\]
Thus neither an active raw repeat of \(u,t\) nor a quiet proper living site can occur. Quiet raw away from \(a,s\) is a literal \(W\)-neutral axis. These checks allow a fresh raw at reflected unit \(z=0\).

In particular \(x\notin\{a,u,t,s\}\) and \(h_{12}\ne0\). The actual sixth suffix at 13–19 has rank six: four active \(h\)-labels, an independent inlet contrast at \(a\), and the independent \(r_s\) on the raw13/living14 pair. Its prefix line through 12 is
\[
 Z=h(Y-a)(Y-u)(Y-t)(Y-s),\qquad Z_{12}\ne0 .
\]
The genuine \(V_sD,U_AD\in L_6\) use the actual cost-four rows \(V_s,U_A\) against \(D:E_5\to F_7\), and \(DT=0\). Their support stops respectively at 11, 12; thus \(V_sD=0\), \(U_AD=k\eta Z\) for some real \(\eta\), with no nonzero assumption.

If the taps are distinct, \(y=Y_{11}\ne x\), the exact adjacent \(V_sD_{11}\) is \((x-s)V_{12}(y-x)A_{12,11}\). Hence \(V_{12}A_{12,11}=0\), \(V_sA\) stops at 10 and \(U_{AA,11}=(y-s)U_{A,11}\). Apply the same freshness check at 11. Call \(x\) marked; \(y\) also has the marked relation below when \(A_{12,11}=0\), in particular whenever \(V_{12}\ne0\). At either marked tap \(z\),
\[
 U_{AA,i}/(k h_i)=\eta(z-a)Q(z),\qquad Q=(X-u)(X-t),
\]
by the literal \(U_AD\)-read: at 12 it is \((x-s)U_{AA,12}\); at 11 the same holds when \(A_{12,11}=0\), since the only remaining source of \(U_A\) is raw13 at \(s\).

#### One nonzero fifth probe and a sign exit

Use the same probe \(r_0\) and \(P\); its actual 14-read is zero because 14 lives at numerical zero.

If \(Y_{11}=Y_{12}=x\), freshness at 12 forces a proper mixed pair: no two offhost raws by their local contrast, and no two living by concentration. The \(h r_0\) measure then has at most five labels \(a,u,t,s,x\), killed by its five \(hP_4\)-moments. At proper suffix fibres off \(x\), the zero actual \(U_{AA}\)-reads give \(\beta_zM(z)P(z)=0\) after multiplying by \(r_0\) and summing (at \(a\), the local row kills \(r_0\)). Earlier living reads of the probe are zero. Thus its only potentially nonzero proper model read is \(P(x)\), and \(P(x)\ne0\) by the anchor and degree. Directly at 12 and 11 the actual \(U_AD\)-reads are \((x-s)U_{AA,12}\) and \((x-s)U_{AA,11}-2U_{AA,12}A_{12,11}\), using \(U_{AA,12}=(x-s)U_{A,12}\). Pair with \(r_0\): \(U_AD r_0=0\) yields \((x-s)U_{AA}r_0=2U_{AA}Ar_0\). The two paid polynomial densities are \(\beta M,\beta M_1\), and only \(x\) can contribute to either. This says \((x-1)M(x)=2M_1(x)\), impossible because \(0<x<1\), \(M(x),M_1(x)>0\).

For distinct taps the six \(h r_0\)-labels are contained in \(\{a,u,t,s,x,y\}\). Their five actual moments give a single barycentric scale \(\Omega\). This scale is nonzero: otherwise the two individual tap reads of \(r_0\) are zero by their nonzero \(h\); the same actual \(U_{AA}\) argument gives zero proper model values at the old suffix and the remaining living sites were earlier. Again the anchor forbids \(P=0\). The true \(V_sA^2\) stops at 9, since \(V_sA\) stops at 10. Its density is
\[
 \beta J_2,\qquad J_2=(X-s)M-2M_1 .
\]
For example, the actual row identity is \(V_sA^2=(Y-s)U_{AA}-2U_{AA}A-U_AD\); its difference from this density annihilates \(E_5+\mathbb RT\) at absolute grade six. Pairing against \(r_0\) therefore gives \(\sum_z\beta_zJ_2(z)P(z)=0\), over contributing proper labels only. This uses neither a scalar sixth living trace nor a seventh projection.

#### Five short split-place tests

Normalize \(R=R_1/k=X-q\), \(H=R_3/[k(X-s)]\) (degree at most two), \(B=(X-s)R\), \(F=4Q_0/(X-a)\) and \(J=(X-s)L-M\). At unmarked proper \(u,t\), \(H=FR/(X-s)\). At a marked living \(z\), eliminating \(\beta_i/h_i\) gives
\[
 H(z)=H_0(z)+\eta H_1(z),\qquad
 H_0=FR/(X-s),\quad H_1=Q[(X-a)-F/(X-s)]/(X-s).
\]
A marked raw \(e\) satisfies \(B(e)=\eta Q(e)\); either raw tap, even unmarked, satisfies \(H(e)=(e-a)R(e)\). The latter follows from \(U_{AA,i}=(e-s)U_{A,i}\) and \(\beta_i=0\). Where it contributes at a proper label \(z\), define the normalized ratio \(\mathcal R(z)=\beta_z P(z)/(k h_zr_0)\) (the denominator is the actual pooled \(h r_0\)-read). The literal equations give
\[
 \mathcal R(a)=-(a-s)H(a)/M(a),\quad
 \mathcal R(z)=4[\eta Q(z)/(z-s)-R(z)]/[z(z-a)]
\]
at marked living \(z\) and at \(u,t\) (where \(Q=0\)). At an unmarked living \(y\), \(\mathcal R(y)=(y-s)[H(y)-(y-a)R(y)]/J(y)\). Only at the inlet is a correction needed: sum the actual \(U_{AA}\) read against \(r_0\) on the two-site fibre and use \(r_a r_0=0\), giving the stated ratio at \(a\); earlier peers read zero on \(r_0\). The ordinary living \(s\)-read is zero and terminal is killed by \(\beta\).

The case with only \(x\) marked is needed only when \(V_{12}=0\). It requires \(x\) living, since a raw \(x\) would give \(V_{12}=(x-a)h_{12}\mu\ne0\). The actual quadratic \(4(X-a/2)R_1-X(X-a)\mu=k\Delta_2 Q\), \(\Delta_2=2a(a-q)/Q(a)\), then gives
\[
 \eta=\Delta_2(x-s)/(4x-2a).
\]
All inversions at proper labels and \(J(y)<0\) are legitimate; the replay checks that they are also units at the split place.

1. **Both living, both marked.** \(H\) is the quadratic interpolant of the marked fit at \(u,t,x\); the marked fit at \(y\) solves a single unit affine equation for \(\eta\). The paid moment on the five proper labels then says \(\sum_z \mathcal R(z)J_2(z)/[(z-s)D'_5(z)]=0\), with the harmless common leading factor from the barycentric weights canceled.
2. **Both living, \(V_{12}=0\).** Use the same interpolant at \(u,t,x\), now with the fixed \(\eta\), and use the unmarked formula for the \(y\)-ratio in the same moment.
3. **Both raw.** Both are marked; \(H-(X-a)R\) and \(B-\eta Q\) are quadratics sharing the two distinct raw roots. The latter is nonzero at \(u\), so proportionality at \(u,t\) gives \(\psi(u)=\psi(t)\), \(\psi(z)=F(z)/(z-s)^2-(z-a)/(z-s)\).
4. **Mixed, both marked.** Let \(x\) here denote the living tap in either order and \(e\) the raw one. The quotient \([H-(X-a)R-\psi(x)(B-\eta Q)]/(X-e)\) is affine and vanishes at \(x\). Its two values at \(u,t\) give \(e=(A u+C t)/(A+C)\), where
\[
 A=(\psi(t)-\psi(x))B(t)(x-u)/(t-u),\quad
 C=(\psi(u)-\psi(x))B(u)(x-t)/(u-t).
\]
Use \(\eta=B(e)/Q(e)\). The paid moment is \(\sum_{z\in I}\mathcal R(z)J_2(z)/[(z-s)(z-e)I'(z)]=0\), \(I(X)=(X-a)(X-u)(X-t)(X-x)\) (index \(z\in I\) denotes its roots). The fifth proper site was earlier and has zero model, even if its clock equals \(e\).
5. **Mixed, \(V_{12}=0\).** \(x=Y_{12}\) lives and \(e=Y_{11}\) is raw. With the fixed \(\eta\), \(H-(X-a)R\) vanishes at \(e\). The same paid four-proper moment says \(G(e)=0\) by partial fractions, where \(G\) is the cubic interpolant of \(\mathcal R(z)J_2(z)/(z-s)\) on the roots of \(I\). Use the padded \((2,3)\) resultant; no reduction of unknown \(e\) is required.

The [shared replay](erk12-seventh-phase-six-label-lobatto.py) verifies these five nonzero products \(1062,224,331,995,704\) at \(p=1277\), each on all 120 ordered proper-root roles. Every proper label is algebraic integral at a prime over 1277 (the leading coefficient 132 is a unit); each reduces to one of five distinct simple roots, preserving the entire ordered inventory. Every divided coefficient above is checked at that place; in the fourth case \(e\) becomes a finite algebraic element via the proved recovery with unit denominator \(A+C\), not a projective assumption. In the fifth case both padded leading coefficients are units. The characteristic-zero identities, therefore, cannot hold. This closes the actual repeated numerical checkpoint 13/14 slice only.

**Scope of the union.** If \(j=13\), the distinct-checkpoint argument earns that 14 is off its zero clock. If \(j=14\), 13 either differs or is its raw zero peer. The other two possibilities are the late living numerical zeros just excluded. Thus the stated calibrated proper two-local phase cannot have a **raw literal origin**. This conclusion does not exclude any literal-living-origin host placement or change the unrestricted ERK12 stage interval.

## Proper two-local with living literal origin: the remaining hosts

Keep the same real aligned strict width-19 order-12 phase, calibrated four-core and actual first-two Hermite gate, wholly raw \(F_5=U+\mathbb Rw\), original proper 15/16 inlet, and exactly two local sixth lines. Use the actual signed concentration to the seven Lobatto pools. The [host admission and final-host exclusion](#proper-two-local-inlet-admission-of-the-other-host-and-exclusion-of-physical-12) leave \(s\) at 13/14 or at living 17/18. We exclude these placements with literal origin living, including a nonordinary \(s\) in the distinct-checkpoint inventory. Together with the preceding raw-origin result this closes only the stated calibrated proper-inlet two-local phase.

### Actual cut and pooled-moment rule

Write \(E=E_5+\mathbb RT,\ \mathcal L=L_6=E^\perp\), where \(T=e_{19}\). A row of \(\mathcal L\) supported through \(j\) is in the kernel of its actual suffix restriction. If that kernel is a line with nonzero \(j\)-read, an earlier supported row in it is zero. Conversely a physical set \(I\) with \(\operatorname{rank}(\mathcal L|_I)<|I|\) supports a nonzero column of \(E\). A strict advance moves a row's last possible read one earlier and a column's first possible read one later.

For an actual \(v\in E\), write \(B_x=(\beta|_x)v,\ H_x=(h|_x)v\) for the two pooled products, keeping every physical read in its fibre. If \(hY^i\in\mathcal L\) for \(0\le i<m\) and \(H\) is supported on \(S\), then
\[
 H_x=K(x)/D_S'(x),\qquad D_S=\prod_{x\in S}(X-x),\qquad \deg K<|S|-m.
\]
Indeed \(K/D_S=\sum H_x/(X-x)\) loses its first \(m\) terms at infinity. In particular five marks kill at most five pools and give one barycentric scale on six. An actual supported zero \(Rv=0\) with \(R-\beta p(Y)\in\mathcal L\) gives \(\sum_x p(x)B_x=0\). If \(R=\beta p(Y)+hq(Y)+\sum_x r_x\) with each \(r_x\) in \(\mathcal L\) and supported on its own fibre, then \((R|_x)v=p(x)B_x+q(x)H_x\) fibrewise. We never localize a general remainder in \(\mathcal L\). These are statements about actual forward columns, not a scalar model of their higher-grade living reads.

Throughout use the [same weighted rows and tail guards](#the-actual-host-admission): 15 is raw active, 16–18 are proper living \(a,u,t\), \(\beta=bY,\ D=AY-YA-A^2,\ R_1=kR,\ R=X-q\), \(q=a/[1+(1-a/u)(1-a/t)]\) off all ordinary labels, \(\mu=1-a/(2t)\ne0\), and
\[
 V=[\beta(Y-a/2)+\mu h](Y-a),\quad U_A=VA=\beta L+h(Y-a)R_1,\quad
 U_{AA}=VA^2=\beta M+hR_3+\lambda(r_a-r_s).
\]
Here \(L=X(X-a)^2/4,\ M=X^2(6X^2-15aX+10a^2)/120,\ M_1=X^3(2X^2-6aX+5a^2)/240\); \(\beta M_1\) is the true density of \(U_{AA}A\) modulo \(L_6\). The accessory is nonzero by \(U_{AA}v_0=0\) and \(M(a)\beta v_0\ne0\). A late anchored raw clock-local \(W\)-neutral axis or contrast is in \(U\) by the six raw-zero moments and the actual pure clock preimage, impossible after 6. In particular a raw peer at \(a\) with zero second advance is impossible by comparison with raw15. Put \(r_0\) for the [nonpure fifth probe](#a-single-late-h-measure), zero through 10, with actual reflected scalar \(P\ne0,\ P(1)=0\). Literal origin living makes \(F_6\) wholly raw after concentration: the six paid ordinary moments kill its six nonorigin living reads, the literal anchor killing the seventh. Thus \(Ar_0\) at living sites really has model \(JP\), \(JP(y)=\int_y^1 P\); no seventh living comparison is used.

### No proper second host has two late raw peers

Suppose two raw sites after 10 share proper \(s\). Together with its sole living site \(j\) they have sixth restriction rank at most two, from \(h|_s,r_s\). A nonzero local \(v\in E\) on these three sites has \(B=\beta_jv_j\ne0\): otherwise its six preterminal living model zeros make it wholly pure fifth (the terminal component is zero), then clock locality puts it in \(U\), impossible on the two raw coordinates. The five true weighted identities \(\beta Y^iAv=B\,s^{i+1}/(i+2)\), \(0\le i\le4\), have absolute cost at most \(6+5=11\) and kill \(T\). With \(Q_g=\prod_{d\ne g,\ d\ {\rm proper}}(X-d)\), they give
\[
 Q_g(g)(\beta|_g)Av=\frac{B}{s}\int_0^s yQ_g(y)\,dy
\]
at every proper \(g\). Origin and terminal contribute nothing. The numerator is nonzero: at five the proper roots reduce to 3, and after multiplying the integral by five only \([X^3]Q_g\,s^5\equiv(-4\cdot3)3^5\) remains. In particular the nonzero \(Av\)-read at \(j\) requires an earlier supported raw peer, so \(j>11\); only now does strictness give that all five proper sites are after 11. Thus 11 is one raw peer, and exactly one of 12–14 is the other.

A raw \(s\)-peer with both advances zero would have \(h_i=(r_s)_i=0\), giving the forbidden axis. Hence 14 is proper living \(c\), with \(h_{14}\ne0,\ V_{14}\ne0\) by its zero \(U_A\) and the calibrated quadratic \(D_2=4(X-a/2)R_1-X(X-a)\mu\) (its roots are \(u,t\)). Now \(VD\in W\) loses the accessory on \(Dv_0=0\) and its cubic has four active zeros \(a,u,t,c\); thus \(VD=0\).

If raw13 is the second peer and \(c=s\), put \(V_s=V(Y-s)\), supported through 12, and \(x=Y_{12}\ne s\). The genuine \(V_sD\in L_6\) has cost \(4+7=11\) against \(E_5\), with \(DT=0\). On \(v\) supported at 11,13,14 its only possible read is physical11:
\[
 0=V_sDv=(s-x)V_{s,12}A_{12,11}v_{11}=(s-x)V_sAv .
\]
But \(V_sA=U_A(Y-s)-U_{AA}\) gives \(V_sAv=-BM(s)\ne0\).

Otherwise \(Y_{13}\ne c\), and the adjacent \(VD_{13}\) gives \(A_{14,13}=0\), hence zero \(U_A,U_{AA}\) at 13. This rules out a raw peer there. Consequently 11/12 are both raw \(s\), 13/14 proper living \(d,c\), and \(U_A,U_{AA}\) stop through 12,11. For \(Q_c=(X-c)(X-d)\), the genuine \(VYD\in L_6\) gives the actual relay
\[
 0=VYDv=Q_c(s)U_Av-Q_c'(s)U_{AA}v-Q_c(s)V_{12}(Av)_{12}.
\]
Indeed \(VYA=U_AY-U_{AA}\), \(VYA^2v=sU_{AA}v\) by support, and \(VQ_c(Y)Av=Q_c(s)V_{12}(Av)_{12}\). We have \(U_Av=BL(s)\) and \(U_{AA}v=BM(s)=U_{A,12}(Av)_{12}\ne0\). Thus \(s=c,d\) is impossible by \(Q_c'(s)\ne0\); otherwise \(s=u,t\). Because 12 is raw, its ratio \(V_{12}/U_{A,12}=\mu/R_1(s)=2/s+2/(s-a)\) uses the two literal tail values of \(R_1\). Writing \(\ell\) for the other of \(u,t\), the paid equation becomes
\[
 \frac{30(s-a)^2}{s(6s^2-15as+10a^2)}
     =Q_c'(s)/Q_c(s)+\mu/R_1(s)
     =\frac1{s(1-s)}+\frac1{s-a}-\frac1{s-\ell}.
\]
The last equality follows by removing the remaining two proper factors from \(D_5\) and using its Jacobi equation \(X(1-X)D_5''+(2-4X)D_5'+40D_5=0\) at \(s\). All proper differences have five-adic valuation \(1/4\): \(D_5(1/2+Z)=Z(528Z^4-120Z^2+5)/4\), whose quartic at \(Z=5^{1/4}z\) after division by five reduces to squarefree \(3z^4+1\). Thus the two last reciprocals have a difference of valuation \(-1/4\), not canceled by the unit first term, whereas the left side has valuation \(3/2\). This independent carrier argument gives the at-most-one bound, not by itself exclusion of any host with at most one peer.

### Distinct physical checkpoints: one shared cut and two consumers

This includes either a distinct checkpoint host \(s=Y_{13}\) or \(Y_{14}\) with other checkpoint \(f\), or the late proper host \(s=u,t\) with other tail \(\ell\). At 14 both advances vanish; a raw read must be at \(q\) (otherwise \(h=0\) and the accessory zero force a neutral axis, or a raw \(a\)-repeat is the neutral contrast). A living read is fresh proper, and either inventory is active. Its \(D_2\) read gives \(V_{14}\ne0\). The same four active zeros give \(VD=0\). In the late-host case 14 cannot be \(s\) (an \(s\)-raw double zero is silent) and repeating 14 at 13 is forbidden by the true zero \(U_{AA}\) companion ratio, or by two offhost raw peers. Thus whenever using this cut \(Y_{13}\ne Y_{14}\), \(A_{14,13}=0\), both advances vanish at 13, and the checkpoints are distinct proper living or raw \(q\) (at most one raw).

Write \(c,d=Y_{14},Y_{13}\), \(U_A\) supported through 12 and \(U_{AA}\) through 11. The sixth suffix past 12 has rank six from the five active labels \(S=\{a,u,t,c,d\}\) and the independent inlet contrast. Its prefix line is \(Z=r_s-\theta h B_s(Y)\), where \(B_s=\prod_{g\in S\setminus\{s\}}(X-g)/(s-g)\) and \(\theta=r_{s,j}/h_j\) at the host's sole suffix site \(j\). Thus \(VYD=\kappa Z\). At \(x=Y_{12}\) the true zero \(U_{AA}\) excludes old offhost labels by the same companion \(B_*A=R_*U_A-20U_{AA}/a^2\) with \(J_B-R_*L\ne0\) at nonzero proper labels, or the neutral-axis/contrast test. An extra raw \(q=s\) would give a neutral zero-advance pair. At an active raw12 repeating proper \(s\),
\[
 Z_{12}/h_{12}=-\beta_j M(s)/(\lambda h_j)\ne0
\]
from the two true \(U_{AA}\)-reads. At a fresh \(x\), the same ratio and axis tests make it active. If \(\theta=0\), the actual two taps give \(0=(x-c)(x-d)U_{A,12}\), so the four offpole labels of \(S\), together with \(x\), give five roots of \(N=(X-a)R_3-4R_1Q_0\), \(\deg N\le4,\ N(a)\ne0\). Here the host is unmarked precisely because \(\theta=0\). Thus \(Z_{12}\ne0\) in every retained case; \(U_AD\in L_6\) stops through 11 and is zero.

**Zero and equal crosses.** If \(\kappa=0\) and \(x\) is fresh, \(U_{A,12}=0\) and \(U_{AA}\) stops at 10. The only \(U_A\) probe read is at \(e=Y_{11}\ne a,0\): a raw \(a\)-repeat is neutral, and an active raw zero with \(R_3(0)=0\) would add a fifth root of \(N\) to the four unmarked ones (any unmarked raw is \(q\)). If \(x=s\) proper with a checkpoint host, then \(\kappa=0,\ U_{A,12}\ne0\); 11 cannot be another \(s\)-peer by the carrier bound. The true \(U_AD=0\) gives \(A_{12,11}=0\), hence \(U_{AA,11}=0\), excluding the other checkpoint clock there. The true \(VYD_{11}=0\) then gives \(U_{A,11}=0\), so the sole \(U_A\) probe read is now at \(e=s\). For a late host \(x=s\) instead gives nonzero cross. In the single-support zero cases the three paid zero \(U_{AA}\)-moments give \(m_4=2am_3,\ 3m_5=10a^2m_3,\ m_6=5a^3m_3\), \(m_i=\int_0^1y^iP\). Writing \(K=U_A r_0\), the three \(U_AY^i\) pairings give \(a^2m_2=4K,\ a^2m_3/3=4eK,\ a^3m_3/3=4e^2K\). Hence \(K=0\) and \(m_2,\ldots,m_6=0\), contradicting the positive square against \(X^2(1-X)\) for \(P/(1-X)\).

If the nonzero-cross taps repeat, they are offhost proper mixed (two raw peers offhost are neutral, and two living sites are not retained at one label). There is one raw checkpoint \(q\) and one proper \(v\) by proper count. The rank-one sixth restriction on the offhost raw/living pair gives an actual \(E\) carrier with nonzero living read, as above. Thus the [same-clock consumer](#the-actual-pair-cannot-repeat) applies: its true five moments and \(U_{AA},VYD\) pairings use only \(a,u,t\), the mixed tap clock, \(v,q,R_1\), not the local accessory. The historical exact selector remains unchanged.

**Distinct nonzero marks.** The actual \(U_AD=0,\ U_{A,12}\ne0\) force \(A_{12,11}=0\) and \(U_{AA}\) stops at 10. The three paid moments just used earn the [scalar primitive pencil](#the-genuine-primitive-pencil). An earlier proper \(y\) would give \(P(y)=JP(y)=0\), contradicted by the checked \(y+1-2a\) unit. Any proper living tap gives \(JP(y)=0\) by this true adjacent zero and sixth rawness. At such \(y\) the pencil has \(B_0=(y-1)A_0\); at a proper \(z\ne a\) its \(P\)-test is proportional with nonzero factor to
\[
 {\cal P}(z)=A_0[(2-a)z-a]+B_0[z^2+(2-3a)z+a^2-a]/(1-a).
\]
Let \(\Phi=4Q_0/(X-a)\), \(H=R_3/k\). At every proper fibre the genuine \(U_{AA}\)-zero paired with \(r_0\) says \(M(z)B_z=-kH(z)H_z\) in the pool notation above, including at both local hosts since their local rows kill \(r_0\). In each inventory below there are six allowed \(H_z\)-labels after the stated probe removals, so the \(H_z\) have the same barycentric scale; it is nonzero since a zero scale clears every proper \(P\)-read by this identity, the early zeros and the anchor. Apply the paid \(M_1\)-moment.

* **Checkpoint host.** A raw 11 repeat of \(q=s\) is a zero-advance neutral contrast; one at proper \(s\) would have the nonzero \(Z_{11}/h_{11}\) above, whereas the literal two taps give \(VYD_{11}=0\) there. Thus \(r_sr_0=0\) removes the sole remaining host read since \(\theta\ne0\). The six pools are \(a,u,t,f\) and the two tap labels. Put \(Q=(X-u)(X-t)\); the actual marks are \(U_{A,i}/(kh_i)=\chi(z-a)Q(z)/(z-s)\) for the same nonzero \(\chi\). A raw \(e\) gives \(H(e)=0,\ (e-s)R(e)=\chi Q(e)\); a living \(y\) gives \(H(y)=\Phi(y)[R(y)-\chi Q(y)/(y-s)]\). If \(s\) is proper and the taps are mixed, \(P(s)=0,\ JP(y)=0\) contradict the \({\cal P}(s)\) unit with \(A_0=1,\ B_0=y-1\). If both taps are raw, \(f\) is proper, and \(H/[(X-s)R-\chi Q]\) is the affine interpolant of \(\Phi(z)/(z-s)\) at \(u,t\); the actual two raw factors cancel in the \(M_1\)-moment on \(a,u,t,f\), giving a unit. If \(s=q\), \(f\) lives and the taps are mixed. For \(S_0=\{u,t,f\}\), \(C_e=\prod_{z\in S_0}(z-e)\), the quadratic \(K_e=C_eH/(X-e)\) interpolates \(\Phi(z)R(z)\prod_{v\in S_0\setminus\{z\}}(v-e)\). Its paid moment has degree at most two in \(e\). The raw and living marks require
  \[
    (y-q)Q(e)(y-e)K_e(y)-\Phi(y)\{(y-q)Q(e)R(y)-(e-q)R(e)Q(y)\}C_e=0.
  \]
  The polynomial has the exact \(e-y\) factor, nonzero for the actual distinct marks. The remaining degree-at-most-four equation and the moment have unit padded resultant.
* **Late proper host \(s=u,t\).** At any offhost mark the actual ratio is \(U_{A,i}/(kh_i)=\chi(z-a)(z-\ell)\), \(\chi=-\kappa\theta/[k(s-a)(s-\ell)(s-c)(s-d)]\). Proper unmarked \(\ell,c,d\) give \(H=\Phi R\); raw unmarked \(q\) gives \(H(q)=0\). With no late raw \(s\)-peer, the local row removes \(P(s)\). Two distinct raw marks would make \(R-\chi(X-\ell)\) vanish twice, although nonzero at \(\ell\). Otherwise \(P(s)=0,\ JP(y)=0\) is the same \({\cal P}(s)\) unit as above. If there is one raw \(s\)-peer, it is one of the 11/12 taps. The literal \(Z_i/h_i=-\beta_jM(s)/(\lambda h_j)\) and actual \(VYD_i=(s-c)(s-d)U_{A,i}\) give
  \[
     \chi(s-\ell)=\frac{[\beta_jM(s)+h_jR_3(s)]R(s)}{\beta_jM(s)}
                 =R(s)-H(s)/\Phi(s).
  \]
  The last equality uses \(U_{A,j}=0\). Thus the physically off-tap living \(s\) obeys the marked-living equation, even if \(\theta=\chi=0\) at a raw12 peer. The six probe labels are \(a,\ell,s,c,d\) and the offhost tap. For a raw checkpoint \(q\) and proper \(v\), that tap lives at the fifth proper \(y\); the quadratic \(H/R\) is fixed by \(\Phi(\ell),\Phi(v)\) and its paid \(M_1/M\) moment, after canceling the actual raw \(q\) factor. The \(s,y\) compatibility is the [same two-living test](#living-zero-at-physical-17-or-18) with \(q=q(a,\ell,s)\). If both checkpoints live, the offhost tap is raw \(e\). For \(K=(X-\ell)(X-c)(X-d)\) and \(J\) interpolating \(\Phi R\) at these three proper labels, let \(B_e=(K(e)J-J(e)K)/(X-e)\). The paid moment is that of \(B_e\) on five proper labels. The raw and living-\(s\) marks, after canceling the actual nonzero \(e-s\), give \((e-\ell)B_e(s)+K(e)\Phi(s)(\ell-q)=0\). The pads are \((2,3)\); the shared replay uses \(-B_e\), so its last term is negative.

The companion checks the four distinct-checkpoint products \(1160,916,166,691\) (proper mixed, both raw, early-primitive unit, raw-host resultant) and the two late proper products \(691,712\), each on 120 ordered simple proper-root roles at 1277. Neither padded resultant needs a reduction of the unknown raw mark.

### Genuinely repeated 13/14 checkpoint, with living origin

Here \(Y_{13}=Y_{14}=s\). If 14 were raw, its true two zero advances require \(s=q\), so 13 would also be raw at \(q\) with the same zero \(U_{AA}\) ratio, yielding a neutral raw pair. Thus 14 lives at proper \(s\), 13 is raw, both are \(h\)-active by their zero advances, and their \(h,r_s\) restrictions are independent (the living zero \(U_{AA}\) has nonzero \(\beta_{14}M(s)\)). The inlet supplies the same independent restriction at \(a\). The four active labels give \(VD=0\).

Put \(V_s=V(Y-s)\), stopping at 12. Then \(V_s A=U_A(Y-s)-U_{AA}\), giving the true \(U_{AA,12}=(x-s)U_{A,12}\) at \(x=Y_{12}\). At any tap with this identity at \(z\), an \(a\)-repeat is a zero-advance neutral contrast and an extra raw \(s\)-peer is excluded by the carrier bound (13 already spends it). At proper old \(u,t\), or a quiet proper living site, the companion ratio coefficient is
\[
 -z^2(6z^2-15az+10a^2)/(6a^2)+20(z-s)L(z)/a^2,
\]
a unit at the split place, comparing to the actual nonzero living ratio at \(u,t\). Quiet offhost raws give an axis. This earns freshness and a nonzero \(h_{12}\), allowing fresh raw endpoint clocks. The actual suffix has rank six from the four labels and two independent restrictions; its prefix line is \(Z=h(Y-a)(Y-u)(Y-t)(Y-s)\) with \(Z_{12}\ne0\). Hence \(V_sD=0,\ U_AD=k\eta Z\) by their paid supports through 11,12. For distinct \(y=Y_{11}\ne x\), the adjacent read of \(V_sD\) gives \(V_{12}A_{12,11}=0\). Therefore \(U_{AA,11}=(y-s)U_{A,11}\) and the same freshness; at 12, and at 11 if \(A_{12,11}=0\), the genuine \(U_AD\)-read gives \(U_{AA,i}/(kh_i)=\eta(z-a)Q(z)\), \(Q=(X-u)(X-t)\). At an uncleared adjacent tap no mark at 11 is assumed.

For both tap chronologies \(V_sA^2\) stops through 10 and equals \(U_{AA}(Y-s)-2U_{AA}A-U_AD\). Its density is \(\beta J_2,\ J_2=(X-s)M-2M_1\) in the actual pairing on \(E\), since the marked fifth correction is in \(W+WY\). Thus the genuine \(J_2\)-moment on \(r_0\) is zero. If the taps coincide, they are proper mixed offhost, and five marks kill the at most five \(H_z\)-pools. The actual zero \(U_{AA}\)-reads off that mixed label kill all other proper \(P\)-reads, so \(J_2(x)=0\), a unit contradiction. Otherwise six labels give the single nonzero scale as before (if the scale is zero both fresh tap reads vanish individually, and the old proper zero-\(U_{AA}\) reads and anchor then kill \(P\)).

Normalize \(B=(X-s)R,\ T_\eta=B-\eta Q,\ K=(X-s)(X-a)R,\ \psi=\Phi/(X-s)-(X-a)\). At either raw tap \(e\), \(H(e)=K(e)\), and if marked \(T_\eta(e)=0\). At a proper marked \(z\), or at \(u,t\), earlier peers read zero on the probe, so the pointwise ratios give
\[
 \frac{B_z}{kH_z}=-4T_\eta(z)/[z(z-a)(z-s)],\qquad H(z)-K(z)=\psi(z)T_\eta(z).
\]
At \(a,s\) use \(B_z/(kH_z)=-H(z)/M(z)\), from the actual zero \(U_{AA}\)-reads summed with \(r_0\) and the two fibre-local corrections killed. Two living taps exceed the five proper labels. If both are raw, both are marked (raw \(V_{12}\ne0\)), and \(H-K=T_\eta\ell\) for the affine interpolant \(\ell\) of \(\psi\) at \(u,t\) since \(T_\eta(u)\ne0\). Cancel the two genuine raw factors in the four-proper \(J_2\)-moment (the fifth proper read is earlier and zero); the resulting unit uses \(-\ell/M\) at \(a,s\) and \(-4/[z(z-a)(z-s)]\) at \(u,t\).

For mixed taps let \(x\) be the proper living tap, \(e\) the raw, \(I\) the five-proper hull, and \({\cal K}=\{u,t,x\}\). The living tap is always marked. Put \(G(z)=T_\eta(z)/(z-e)\) on \({\cal K}\), and \(\ell_G=\operatorname{Interp}_{\cal K}(\psi G)\). The actual \(H-K=(X-e)\ell_G\) yields
\[
 A_G(z)=
 \begin{cases}-\ell_G(z)/M(z)&z=a,s,\\
              -4G(z)/[z(z-a)(z-s)]&z\in{\cal K},
 \end{cases}
 \qquad
 P(z)/(k\Omega)=A_G(z)/[\beta_z I'(z)],\quad
 {\mathfrak m}(G)=\sum_z J_2(z)A_G(z)/I'(z)=0 .
\]
Here \(\Omega\ne0\) is the six-pool scale, and \(\beta_z=1/[42z(1-z)^2D_5'(z)^2]\) is the singleton proper Lobatto weight times \(z\). The replay checks its moments with the known numerical-zero weight; equivalently the true five proper masses reduce uniquely by the unit Vandermonde. If both marked, \(G\) is affine and its line is fixed by \(\mathfrak m(1)X-\mathfrak m(X)\). If \(V_{12}=0\), \(x=Y_{12}\) lives and \(e=Y_{11}\) is not assumed marked. The actual \(D_2\)-identity gives \(\eta=\Delta_2(x-s)/(4x-2a)\), \(\Delta_2=2a(a-q)/Q(a)\). Clearing \(\prod_{z\in{\cal K}}(z-e)\) in \(\mathfrak m\) gives a unit-leading quadratic with simple residue factors, permitting a finite reduction of \(e\).

In the distinct mixed inventories \(V_sA^2\) in fact stops at 9 from the adjacent zero. Its true form \(\beta J_2+hG_4+\lambda_ar_a+\lambda_sr_s\) has \(G_4(e)=0\) on the active raw read, so \(G_4=k(X-e) B_3\), \(\deg B_3\le3\). Pairing the actual zero reads with \(r_0\) yields \(B_3(z)=-J_2(z)A_G(z)\) on \(I\). The actual raw physical10 is off \(e\), or an offhost raw contrast would result. At \(a,s\) its raw pair with 15 or 13 has independent \(h,r_a\) or \(h,r_s\); their two actual zero reads give \(G_4(Y_{10})=0\). Offhosts the raw 10 read has \(h_{10}\ne0\), giving the same result. Thus the true \(Y_{10}\) is a root of \(B_3\).

The first five retained readings through 10 are raw and distinct: offhost two retained raws give a neutral contrast outside the four-core pivots, and each proper host has \(1+\delta\) retained raw slots where \(\delta\le1\) is the local head increment (local sixth codimension one); one is already used at 15 or 13. There are no early proper lives in this mixed inventory. The actual [first-four Hermite commutation](#the-first-four-shape-and-its-double-anchor) puts \(\omega=\epsilon F_H\) through the fourth distinct read, because the first two derivative inputs vanish. A headless seedless read would pull back to a local row of \(L_6\) supported early, impossible since both local lines have a nonzero late-pair read. A seeded numerical-zero headless read would similarly compare with literal origin on its offhost clock. Thus the first four are nonzero seeded; the fifth is nonzero since \(B_3(1)\ne0\).

With \(P_0(X)=P(1-X),\ \xi=1-Y_{10},\ F_0=XD_5\) and \(K_4\) the first-four forward hull, the actual terminal marker and probe zero give \(P_0+\zeta F_H=\nu XK_4\). If the fifth is seeded they also give \(Q_1P_0+\zeta F_0=\gamma X(X-\xi)K_4\). Here \(\zeta\ne0\) by the five distinct seeded roots and the anchor, \(\nu\ne0\) from the checked \(P'_0(0)\), and \(\gamma\ne0\) since the fit cannot vanish at both proper \(u,t\) where \(P\) is nonzero while \(Q_1\) is nonzero affine. If the fifth is seedless, its head is nonzero, so \(\zeta=0,\ Q_1(\xi)=0\); then \(P_0\propto XK_4\) and \((X-\xi)F_H\) is proportional to \(F_0\) at the four seeds. Both yield the same normalized shape
\[
 \frac{F_0+(mX+n)P_0}{X-\xi},
 \qquad n=1/P'_0(0),\qquad m=-[F_0(\xi)+nP_0(\xi)]/[\xi P_0(\xi)] .
\]
The genuine double anchor fixes \(n\); the true \(X-\xi\) division fixes \(m\). The padded cubic half-root determinant of its derivative divided by \(X\) must vanish.

**Shared replay.** The optional [living-origin mode](erk12-seventh-phase-six-label-lobatto.py) is \(\mathtt{--two-escape-proper-two-local-living-origin}\). The repeated-case products \(490,999,1048\) are the freshness, equal and both-raw cuts. For mixed both marked \(1193,591,1028\) check \(B_3(1)\), the derivative anchor and the padded half-root norm. The unmarked-\(e\) quadratic leading product is \(1216\); its simple factors give 84 linear and 78 quadratic residue fields, all unit-leading \(B_3\) cubics with \(B_3(1)\ne0\), unit denominators and half-root norm (product 660). Thus \(Y_{10}\) is integral at that place and the monic \(B_3\)-algebra checks the actual determinant without reducing unknown early Hermite roots. Existing selectors and the earlier prime-field double-anchor entry point are retained; the same norm calculation now also accepts the quadratic residue fields.

## Two weighted transfers in the length-two three-core

Keep real strict aligned width 19 and ordinary order twelve, the original **proper** 15/16 inlet, the exact two-local bank above with genuine \(L_6\) lines \(r_a,r_s\), and the wholly raw length-two flag \(F_5=U+\langle w,Cw\rangle\), \(\dim U=3,\ CU\subset U,\ C^2w\notin F_5,\ f_6=7\). Use the [actual detection through physical 9](#the-length-two-three-core-is-detected-through-physical-9) and the actual concentrated seven-node Lobatto quadrature. The terminal pure is in \(F_5+CF_5\) by the genuine sixth local-line argument, so the same actual concentration is available. The paid \(Av_0\) occupancy test gives raw active15 and living16–18, even if the second host is a later numerical zero: the two-label obstruction \(3a^2-4a(x+z)+6xz\) has nonzero residues \(4,2,4\) at five for the proper and possible reflected-one labels. The actual active tail gives the same \(h\)-active \(a,u,t\), \(R_1=k(X-q)\) with \(k\ne0\), and \(q\) off both endpoints and all proper labels (using the checked \(q(a,l)\) when one tail is reflected \(1\)). The post-ten proof gives the same nonpure true \(r_0\in E_5\) zero through 10. Nothing here changes a weighted coefficient decoder.

**Local paid fibre rank.** Let \(E=L_6^\perp=E_5+\mathbb RT\), and restrict the rows of \(L_6\) to a set \(I\) of raw sites on one clock, all after physical 9. Any null column would give an actual raw-supported local vector in \(E\). Its six zero preterminal living reads and zero terminal read remove its degree-five scalar and terminal parts. A local pure fifth vector lies in \(U\) by the two clock-head comparisons. Detection through 9 then forces the null column to be zero, so the restricted rows have full column rank. A local vector killing \(W\) also kills \(WY\), giving the same quiet-axis and neutral-contrast tests. More generally if \(I\) attains the full rank of the fibre, any additional site there has a column in the span of the \(I\)-columns, yielding an actual \(E\)-carrier with read one on that site and zero off the trial support. No claim is made for arbitrary early raw sites.

**Raw literal origin.** The unique living zero \(j\) gives \(r_s\) proportional to \(e_j^*-e_1^*\). If \(j\le11\), this accessory misses every late test and \(u,t\) are proper. The same literal double zeros earn the fresh active 14 at \(c\) and \(VD=0\), then the genuine adjacent zero \(A_{14,13}=0\) and fresh 13 at \(d\). The zero second advance makes 12 fresh active at \(x\), off \(a,u,t,c,d\), by the usual old-ratio, quiet-axis and neutral-pair tests. The \(h\mathcal P_4\) suffix on 13–19 has rank five at \(a,u,t,c,d\); the inlet read on \(v_0\) separates the additional local line, so the sixth prefix line through 12 is \(\mathbb Rr_s\). Thus the paid \(VYD\) has zero read at 12, where its true two-tap value \((x-c)(x-d)(U_A)_{12}\) gives \((U_A)_{12}=0\). The five true unmarked double-zero labels \(u,t,c,d,x\) would annul \((X-a)R_3-4R_1Q_0\), a quartic at most and nonzero at \(a\). A reflected-unit label is not such a read, since \(\beta=0,\ h\ne0,\ R_1(0)\ne0\). Hence \(j\ge12\), without the calibrated early Hermite test.

The remaining physical census is \(j=12,13,14,17,18\). Use the [raw numerical-zero final-host cut](#proper-two-local-inlet-admission-of-the-other-host-and-exclusion-of-physical-12) at 12 (only its true weighted zero-cross and \(P(1)=0\) supported \(M_1\)-moment), then the [distinct/repeated and late-zero cuts](#proper-two-local-later-numerical-zeros-the-raw-origin-is-impossible) for 13/14 or 17/18. The same paid fibre rank supplies their late masks, and the same nonpure probe supplies their exact ordinary pairings. No wholly raw sixth space is used. These already checked weighted consumers therefore exclude raw literal origin in this exact length-two proper two-local phase.

**Living literal origin.** When the actual weighted cut has earned a proper offhost equal 11/12 pair, with raw \(r\) and living \(\ell\), the late rank test gives \(h_r\ne0\). Both local rows miss that clock, so \(e_\ell-(h_\ell/h_r)e_r\) is an actual \(E\)-column, normalized at the living site. It is killed by the paid \(VYD\). This gives the [same-clock consumer](#the-actual-pair-cannot-repeat) its true ordinary primitive and \(U_{AA}\)-pairing input without dividing any terminal marker. At a proper second host the fibre rank is at most two, from \(h,r_s\); two late raw sites and the living site give the normalized three-site carrier. Its five true moments earn the actual living position after 11 before the existing [two-peer count and relay](#proper-two-local-with-living-literal-origin-the-remaining-hosts) are used. Both arguments tolerate extra coincident coordinates with zero carrier coefficient. The cap’s repeated-checkpoint exception is also actual: there \(v\) is on raw11/raw13/living14 at \(s\), and \(V_s=V(Y-s)\) stops at 12. With \(x=Y_{12}\ne s\), the paid \(V_sDv=(s-x)V_sAv\), while \(V_sAv=-\beta v M(s)\ne0\); contradiction.

The same weighted admission puts \(s\) at 17/18 or one of the 13/14/12 checks. After living-literal-origin concentration, true \(F_6\) is raw by the six paid ordinary moments on its six later distinct living clocks and the literal origin anchor. Thus the actual sixth reads used by the older distinct-checkpoint or late-host primitive tests are unchanged. Repeated proper 13/14 uses the genuine \(V_sA^2\) pairing for the equal and both-raw cuts. At the final proper host use the old zero-cross and two-raw tests; the proper mixed order with living11 is already excluded by its true \(JP(s)\) test. The only remaining cases are the two mixed inputs of the [quadratic-marker proof](#the-quadratic-terminal-marker-closes-the-two-guarded-mixed-receivers).

**Why through nine suffices for those inputs.** All weighted literal raw tests there, including the \(B_3\) test at physical10 against the late raw host copies, start at 10 or later. The five proper living sites are after 10 in both mixed cuts. Detection of the three-core by 9 therefore leaves physical10 retained and six retained nonorigin raw sites through 10. Both actual local sixth lines have a literal read after 10 (the inlet and the late pair or literal12). The true rank-two primitive residuals for the first three seeded reads consequently exclude a seedless or repeated early read by the same **retained** local pullback; a retained raw null vector cannot lie in \(U\) because all its pivot coordinates are zero. This is not a test on arbitrary early raw axes. The early host slots, pooled fits, and the exceptional fourth residual use only these facts; neither the absolute place of a pivot before 10 nor the old calibrated ratio is used. Thus the identical weighted and quadratic-marker exact checks apply at through nine. This excludes the original proper two-local wholly raw length-two chart, for either literal-origin status. It gives no through-six detection and no numerical-zero inlet, one-local, other forward flag, or unrestricted exclusion.

## The length-two three-core is detected through physical 9

In the real aligned strict width-19 ordinary order-twelve **proper** two-local inlet, retain the actual \(W=h\mathcal P_3+\mathbb R(r_a-r_s)=\operatorname{Ann}E_6\) and \(W+WC=L_6=\operatorname{Ann}(E_5+\mathbb RT)\) above, the seven distinct concentrated Lobatto living clocks, and the live physical suffix 16–19. Use the different forward flag \(F_5=U+\langle w,Cw\rangle\) wholly raw, with \(CU\subset U\), \(\dim U=3\), and \(C^2w\notin F_5\). Then \(U\) is detected through **9**, without assuming a first-two head calibration. This does not assert detection through 6 or transfer any subsequent receiver exclusion.

**Two true fourth residuals.** For any clock-invariant \(V\subset F_4\), project by its earliest chronological pivots within each clock. Let \(\pi\) be the projection, \(\iota\) its zero insertion, \(B=\pi A\iota\), and \(\epsilon=\pi\mathbf1\). The maps respect clocks and \(B\) is strict. For anchored \(\deg P\le4\), the residual \(\epsilon P(c)-B[\epsilon P'(c)]\) is \(\pi[P(C)\mathbf1-AP'(C)\mathbf1]+\pi Av\), where \(v=P'(C)\mathbf1-\iota\pi P'(C)\mathbf1\in V\). The bracket is a genuine pure of grade at most four. Thus these residuals lie in \(\pi(F_4+AV)\), with no order assertion for \(B\). Proper living sites survive with seed one since \(V\subset F_5\) is raw. At the first two distinct nonzero seeded clocks \(x_1,x_2\), the residuals of \(X^2\) and \(X^2(X-x_1)^2\) give two independent reads: the first diagonal is \(\epsilon_1x_1^2\), the second is \(\epsilon_2x_2^2(x_2-x_1)^2\), and the upper-right entry is zero. The strict predecessor derivatives at each claimed vanishing advance are zero at the already encountered seeded clocks (or the seed is zero). In particular \(\dim\pi(F_4+AV)\ge2\).

**The low-grade flags.** Since \(CF_4\subset F_5\) and \(CF_3\subset F_4\), comparing the successive \(C^2w,Cw\) coefficients gives \(F_4\subset U+\mathbb Rw\) and \(F_3\subset U\). Duplicate padded incoming rows would merge to real width 18, so \(c_2\ne0\). For \(d=Ac-c^2/2\), \(d_2=-c_2^2/2\ne0\). If \(A_{32}\ne0\), the reads of \(d,Ad\) through 3 are independent. Otherwise \(d_3=-c_3^2/2\); \(c_3=0\) or \(c_3=c_2\) would duplicate row 1 or 2, and otherwise \(d,Cd\) are independent there. If \(F_3=U\), then \(AU\subset F_4\) and the above rank with \(V=U\) is at most one. Hence \(f_3=2\), detected through 3. If \(f_4\le3\) and \(F_3\) is invariant, take \(V=F_3\) for the same contradiction. Otherwise \(F_3+CF_3\subset F_4\cap U\) has dimension at least three, so \(F_4=U\) and \(\dim\pi AU\le1\) because \(AF_3\subset F_4\). This too is impossible. Thus \(F_4=U+\mathbb Rw\).

**The post-ten debit.** If every pooled \(h\,w^x\) vanished, each actual clock piece \(w^x\) would kill \(W+WC\) (the two local rows already kill it). Its six zero preterminal living reads in \(E_5+\mathbb RT\) force its degree-five model zero; its terminal read then removes the \(T\) term. A clock-local pure in \(F_5\) is in \(U\) by the successive \(C^2w,Cw\) comparisons, so this would give \(w\in U\). The six paid moments \(hC^jw=0\), \(0\le j\le5\), of absolute cost at most \(2+4+5=11\), therefore require at least seven nonzero head pools. Corrections along invariant \(U\) have zero pool at every clock, and a nonzero affine head multiplier loses at most one. Any pure fifth column supported after 10 must consequently lie in \(U\): there are only five raw positions there.

If nonzero \(u\in U\) vanishes through 9, strict \(Au\in F_5\) is supported after 10 and hence belongs to \(U\). Since \(F_3\) is detected through 3, \(U=F_3+\mathbb Ru\), so \(AU\subset F_4\). But then \(\pi(F_4+AU)=\pi F_4\) for \(V=U\) has dimension one, contrary to the two true diagonal residuals. This proves the claimed detection. In particular physical 10 is retained in the chronological \(U\)-quotient, and a nonzero \(E_5\) probe vanishing through 10 has nonzero scalar model.

## Proper nonlocal length-two: maximal anchored census

Keep the actual real strict width-19 aligned order-12 rank-six-spread bank \(F_5=U+wP_1(C)\) wholly raw, \(\dim U=3\), \(U\) clock-invariant, \(w,Cw,C^2w\) independent modulo \(U\). Use \(L_6=\operatorname{Ann}(E_5+\mathbb RT)\), no nonzero clock-local \(L_6\) row, and the original proper mixed 15/16 inlet (active \(h_{16}\), \(hv_0=0\), \(\beta v_0\ne0\), \(v_0\) on the pair). Do not assume a living literal origin or the measured early prefix. If \(\ell\) is the physical living count and \(\varepsilon=\mathbf1_{\{b_1=0\}}\), then
\[
                 \ell+\varepsilon\le9 .
\]
At equality \(U\) comprises three literal anchored raw axes, and the other seven anchored raw reads have seven distinct numerical labels with nonzero \(h_iw_i\). In particular nine physical lives force a living literal origin. This count itself does not exclude eight physical lives with raw literal origin, or assert that any subsequent weighted decoder transfers.

**Proof.** If \(\ell+\varepsilon<9\) there is nothing to prove. Otherwise there are at least eight physical lives, including terminal. Two equal preterminal living reads give a forbidden local \(L_6\) contrast; a nonliteral living numerical zero also gives one with the literal anchor, whether or not \(b_1=0\). Hence there are at least two distinct nonzero seeded living clocks in each chronological projection by a clock-invariant pure subspace. The retained true lower-rank/relative residual proof in the [length-two section](https://github.com/dzhang314/RKResearch/blob/4b179c961c0b17c404fbca8f9d0316937f1a41d4/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#the-length-two-three-core-is-detected-through-physical-9) then gives \(F_4=U+\mathbb Rw\). Use just its two strict fourth residuals and low-grade flags, not its two-local/through-nine conclusion. Equal padded incoming rows would merge to width 18, already excluded.

For every clock component \(u^x\in U\), \(h\odot u^x\in L_6\) by the actual grade-\((2+4+5)\) pairing and \(T\)-inertness. It is local, so zero. Thus \(h\odot U=0\) pointwise. At the proper inlet its raw member \(r\) is \(h\)-active: directly for \(r=16\), and for \(r=15\) because \((v_0)_{16}\ne0\) and \(h_{15}(v_0)_{15}=-h_{16}(v_0)_{16}\ne0\). Since \(L_6\) has no local row, the restriction \(E_5+\mathbb RT\) fills this fibre. In particular it realizes the local \(e_r\). There is a living member and the terminal misses this proper fibre, so the scalar part of such a realization is zero on that clock. The raw restriction realizing \(e_r\) therefore comes from \(F_5\), hence from \(U_x+\mathbb Rw^x\). As \(h\) kills \(U_x\) but reads \(e_r\), \(hw^x\ne0\) at the pole.

The six true \(h C^j w=0\) equations, \(0\le j\le5\), have absolute cost at most eleven and now force at least seven **nonzero** clock pools \(h w^x\). Each is witnessed by at least one anchored raw stage: \(w\in F_4\subset F_5\) vanishes at all living reads and at literal origin irrespective of the origin's output weight. The number of available anchored raw coordinates is \(g=19-\ell-\varepsilon\). No chosen witness raw coordinate can support \(U\), by the pointwise \(h\)-guard, so \(3\le g-7\). At equality \(g=10\) the three other anchored raw axes exhaust \(U\), and all seven witnesses are distinct localized head reads. This uses neither a paid common raw-origin fit nor any assertion that these eight or nine output weights are positive.

## Proper nonlocal maximum anchored census: raw literal-origin transfer

**Scope and claim.** Keep real strict width-19 aligned ordinary ERK12, the actual rank-seven sixth bank with \(L_6=W+WC=\operatorname{Ann}(E_5+\mathbb RT)\), the original proper mixed physical 15/16 inlet, no clock-local \(L_6\) line, and the actual wholly raw length-two \(F_5=U+wP_1(C)\) of rank five and spread rank six. In the remaining **maximal anchored** inventory \(\ell+\varepsilon=9\), with \(\ell\) the physical living count and \(\varepsilon=\mathbf1_{\{b_1=0\}}\), the [living-origin branch is closed](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#coverage-of-the-living-origin-proper-nonlocal-nine-living-phase). Here \(b_1=0,\ \ell=8\). The proof transfers all paid measured decoders to this inventory without changing arithmetic. No lower census, general flag, or unrestricted width statement follows.

**Recover the same actual first-living prefix.** The [maximal anchored count](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-length-two-maximal-anchored-census) gives \(F_4=U+\mathbb Rw\), three literal anchored raw axes and seven retained anchored raws at distinct numerical labels with nonzero \(h_iw_i\). Every pure has zero read at literal 1, even though \(b_1=0\); a nonliteral living numerical zero is excluded by its actual local \(L_6\) contrast with literal 1. There is no dependence on \(b_1\) in the first-four scalar/head fit, late \(U\)-block deletion, squared donor hull, or the two-head Radau veto: the first-four fit and the Radau probes use the actual *input* at literal 1, and the invariant deletion removes only later zero-weight axes. Thus the exact prefix through living8, with earlier three raw heads \(x,y,1\) after normalization at \(z=c_8\), the same head calibration, and actual \(F_6|_8=0\), is proved by the same two/four-head fits. In particular \(z\) is a proper \(D_5\)-root, not 0 or 1. The earlier axes and raw heads satisfy exactly the old physical ordering and count constraints; the only altered status is physical 1. There are eight living sites after physical 1 and ten anchored raw stages in both maximum-census inventories.

**The actual seventh trace and the scalar hulls.** After literal 1 and living8, there are seven weighted sites including terminal. The six true moments \(bC^j\tau=0\), \(0\le j\le5\), force their \(\tau\)-reads nonzero and clocks distinct: otherwise at most six nonzero pools would all vanish. Preterminal lives are distinct and none is numerical zero; there is at most one preterminal unit. Hence there would be at least six singleton proper preterminal lives and every one would have \(F_0(c_i)=\tau_i=0\), more than the five proper \(D_5\)-roots. In particular terminal is distinct even in the raw-origin case. The true \(JF_0\) alias and \(C\tau\) thus supply with \(\tau\) the same three seventh living traces, independent using living8 and the later nonzero \(\tau\)-reads at distinct clocks. The five \(bC^j\) moments on the eight genuine living sites bound the living trace by three. Whenever the old proof uses eight distinct preterminal living evaluations, use instead **seven actual preterminal lives plus the literal anchor**. The real scalar polynomials of genuine pure columns are anchored at literal zero. Thus the wholly raw \(F_7\) bank is still \(U+wP_3(C)\) by the scalar degree-seven cap and those eight zeros, with the terminal coordinate separating \(T\). In the true \(E_8\) relation the seven raw heads still detect the zero-scalar head part, and its scalar is the same degree-eight anchored preterminal hull. For this last claim, every displayed head polynomial and literal core has read zero at physical 1, even without a living weight there, and \(T\) stops at 19.

**The same weighted accessory.** Write \(Y=I-C,\ \beta=bY,\ D_*=D_5/(Y-(1-z))\). Strip a cubic multiple of \(h\) from \(\sigma\) on the seven retained *anchored* raw heads: \(h_iw_i\) is the nonzero barycentric vector by six marks, and the three \(\sigma C^jw=0\) marks characterize precisely its cubic multiples. Both rows already kill the literal core and \(T\). Do not require \(\sigma_1=0\). After this normalization \(\sigma\) is supported on the eight anchored preterminal scalar sites (which include physical 1); its scalar marks of degrees zero through six make it their barycentric row. Remove the two anchor factors by marking with \(C(C-z)\). On the six remaining actual preterminal lives, \(\beta C(C-z)D_*(Y)=b(1-C)F_0(C)\) because \(D_5(1-c)=-D_5(c)\), and its five moments through degree four vanish by the true \(\tau\)-moments. The marked \(\sigma\) has the same five zero moments. Neither row is zero there, so \(\beta_i D_*(Y_i)=\chi\sigma_i\) on these same six live reads. This is the exact accessory relation used in every tail elimination. The calibrated weighted affine and cubic formulas only need the true inlet, the opposite end value \(\beta_{18}/h_{18}=-1/Y_{18}\), the actual paid row spaces, and these anchored raw-silent or live accessory reads. At each anchored raw application, including reflected zero if physical 17 is raw, \(\beta=\sigma=0\); none of these applications evaluates that condition at physical 1.

**Check the successor inventory rather than changing a solver.**
- **Living9.** The sixth/seventh detection, both distinct tap zeros and both equal actual sole-donor comparisons use only the unchanged anchored prefix and the genuine \(\tau\)-trace above. The both-raw and distinct-checkpoint mixed tails use the unchanged weighted identities; the equal-checkpoint three moments kill all actual b-preterminal sites and terminal by the same masks, regardless of zero weight at the anchor. The equal/equal anti-diagonal ladder only counts the same later literal reads. The both-living secant is unchanged.
- **Raw9, living10.** The distinct-clock swap neither touches literal 1 nor its weight; it preserves the same replacement prefix and successor. The equal-clock retap and cubic use the same actual \(F_6,F_7\) traces, raw head and weights only later. All 11/12 orders and both checkpoint types use the same actual scalar and weighted cuts. Every ordinary condition here already annihilates literal zero (reflected one), or uses the unchanged total order quadrature, so no additional positive-origin condition is needed.
- **Raw9 and raw10.** The raw11 numerical-zero and actual seventh detection are unchanged. Both 11/12 raw remain impossible by the ten anchored-raw count. For both living, the equal-checkpoint Hankel test and the distinct-checkpoint actual \(E_8\) remainder are unchanged. For mixed, the [paid-pencil provider](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-BOTH-RAW-MIXED-PAID-PENCIL.md) uses exactly the same true affine/virtual half-anchor, three ordinary weighted moments, and actual \(E_8\) linear equation. For the reverse-equal VA-minor test, the ordinary cardinal remains correct on the eight anchored preterminal scalar sites and terminal: the literal anchor has the legitimate weight zero. The \(h\)-cardinal for each suffix living receiver itself has read zero at literal 1, irrespective of \(h_1\); its raw-head shares and terminal factor are handled exactly as before. Thus the actual degree-66 inlet and rank-one remainder minors are unchanged.

This excludes raw literal origin at maximal anchored census. Together the two literal-origin statuses exclude exactly \(\ell+\varepsilon=9\) in the stated proper nonlocal rank-six/length-two phase. The audited counting lemma then gives \(\ell+\varepsilon\le8\) there. No arithmetic assertion or replay mode is changed.

## Eight anchored scalar sites and eight effective heads: proper nonlocal exclusion

**Scope.** Real strict width-19 aligned ordinary ERK12 in the actual sixth bank, with rank-five \(W=hP_3+\mathbb R\sigma\), rank-seven \(L_6=W+WC=\operatorname{Ann}(E_5+\mathbb RT)\), with the original proper mixed physical 15/16 inlet and no clock-local \(L_6\) line. Keep the whole length-two rank-five \(F_5=U+wP_1(C)\) raw, \(CU\subset U,\ \dim U=3\), \(C^2w\notin F_5\), and \(F_6=U+wP_2(C)+\mathbb R\tau,\ \tau=F_0(C)-T/(42b_{19}),\ F_0=XD_5\). Assume \(\ell+\varepsilon=8\), where \(\ell\) is the physical living count and \(\varepsilon=\mathbf1_{\{b_1=0\}}\), and **eight numerical labels with nonzero pooled \(h w^x\)** for \(w^x=\mathbf1_{C=x}w\). No conclusion is made for just eight coordinatewise active \(h\)-reads, or for only seven nonzero head pools.

### Recover the same onset, then the seven exact Lobatto pools

There are eleven anchored raw coordinates. The [true relative quartic and pointwise core argument](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-length-two-maximal-anchored-census) gives \(F_4=U+\mathbb Rw\) and \(h\odot U=0\). Its proof uses only enough surviving nonzero living clocks to seed the two rank-four residuals; here there are at least seven weighted sites with distinct preterminal nonorigin labels. Eight nonzero head pools now require eight distinct anchored raw witnesses, so the other three coordinates are exactly the literal \(U\) axes. All retained raw heads are nonzero at distinct labels.

The [true prefix proof](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-terminal-spill-earning-the-first-living-prefix) uses the literal axes and their late invariant block deletion, the first-four nonzero head contrast, and the two-head Radau veto. It does not use the output weight at literal origin or the total of seven retained heads in the old census. Hence here too the first nonliteral living read is physical 8, at \(z=c_8\) with actual \(F_6|_8=0\) and \(D_5(z)=0\). In \(X=C/z\) the preceding raw labels are \(x,y,1\), \(x+y=1,\ xy=1/5\), with reads \(x,-y,5(y-x)\) in the common head scale. The normalized raw \(1\) is physical7; the literal origin is physical1 with \(X=0\).

There are at most six weighted sites other than literal origin and living8, since \(\ell+\varepsilon=8\). The six actual \(bC^j\tau=0\), \(0\le j\le5\), thus kill all its pools, also when a preterminal unit and terminal coincide. No local sixth contrast permits repeated preterminal lives or a nonliteral living numerical zero. Each nonunit nonorigin live is therefore a singleton proper \(D_5\)-root, and the pooled unit has weight \(1/42\), since \(F_0(1)=1\) and the terminal subtracts \(1/42\) in the \(b\tau\)-pool. Ordinary exactness detects all seven Lobatto labels: use \(X(1-X)(D_5/(X-r))^2\) at a proper root \(r\), and \((1-X)D_5^2,XD_5^2\) at the endpoints in the physical forward variable. These polynomials isolate the indicated label and have strictly positive integrals. In particular **literal origin lives**, already excluding the raw-origin option. There are five singleton proper lives, terminal, literal origin, and one preterminal living unit.

The actual inlet moments force 16–18 proper living. If at most two nonzero \(\beta Av_0\) labels were available there, the quadratic mask at these \(x_0,z_0\) (repeat a sole label) on the three true \(\beta Y^jAv_0=(\beta v_0)a^{j+1}/(j+2)\) moments would give \(3a^2-4a(x_0+z_0)+6x_0z_0=0\), with \(Y=I-C,\ \beta=bY\). Terminal and any unit carry zero \(\beta\). All possible support labels and the proper pole \(a\) are reflected proper \(D_5\)-roots and reduce to 3 at five; the mask has residue 4. Thus 15 is raw, and exactly one more proper life besides 8 occurs before 15.

### The real cuts through 12, with no head-polynomial or seventh-trace assumption

Use \(h_*=\tfrac12,\ Q=5X^2-5X+1,\ B=X^2(X-1)^2,\ F=F_0(zX)\) and normalized integration \(J\). The true fourth \(v_f\) has model \(q_f=X(X-1)Q/5\), clears through8, and its primitive is \(Jq_f=B(2X-1)/10\). A living9 would thus have clock \(z/2\): zero and \(z\) are excluded by the true nonlocal contrasts. This cannot be a proper \(D_5\)-root because all reduce to 3 at five, nor can it be the unit. Hence 9 is raw. The [raw9 two-column comparison](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-terminal-spill-distinct-living-10-after-raw-9-transfers-to-living-9) gives \(Dv_f=0,\ D=AC-CA+A^2\), with its genuine \(w_9=W_*(d),\ (v_f)_9\ne0\), \(d=c_9/z,\ W_*=(10/(y-x))X^2(X-1)(X-h_*)\). A distinct living10 has the same literal adjacent zero-tap and would again be at \(z/2\). For equal living10 the true fifth \((X-d)v_f\) clears through10 and its primitive at the common clock is \(d^3(1-d)^3/30\ne0\). Its true sixth defect requires \(F(d)\ne0\), so the living site must be the unit, \(d=1/z\). The same [equal-live10 two-head fit](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-terminal-spill-the-measured-same-clock-living-10-is-impossible) requires
\[
 4(d-h_*)F(d)+d^3(d-1)^3[25b_*+500\bar F(d-h_*)]=0,\quad
 \bar F+b_*(X-h_*)=\operatorname{rem}_{Q}F.
\]
At \(d=1/z\), \(F(d)=1\). The five p113 values are all units. Thus both 9 and 10 are raw and distinct.

The old raw9/raw10 seventh detection needs the **actual basis**, not the old three-dimensional living trace. Indeed a true pure \(F_7\) profile written in \(E_7=P_7(C)\mathbf1+U+wP_3(C)+\mathbb RT\) has scalar plus terminal model in the polynomials of degree at most seven with zero anchor and five zero ordinary moments. This space has dimension two (the five moments are independent on \(XP_4\) by positivity), spanned by \((X-1)F_0(X),JF_0(X)\) in physical coordinates. They are independent by their different zero orders at the origin. The first is \((C-1)\tau\) on the tableau, and \(JF_0(C)\) is genuinely pure by \(AT=0\). Consequently the numerical \(F_7\) space is
\[
 U+wP_3(C)+\langle\tau,C\tau,JF_0(C)\rangle .
\]
This still holds when \(\tau,C\tau\) have proportional living traces. At living8 the \(JF_0\) read is nonzero and the other pure columns vanish. Thus the [true two-raw seventh cutoff](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#proper-nonlocal-terminal-spill-two-raw-reads-at-910-and-the-next-both-living-case) through 10 is unchanged: \(v=5Av_f/z\) of model \(p_1=B(X-h_*)\) clears through10, \(Av/z=H-wT_2\), \(H=Jp_1-\kappa F,\ \kappa\ne0\), and the seventh kernel has at most one free coefficient, with living trace \((X-h_*)\tau\) and the same cubic raw interpolation. The actual raw11 cutoff, including its separate true zero-clock fit, is unchanged because it uses only this basis and the four old fits at \(x,y,d,e\) plus raw7 at 1. Thus if 11 is raw it detects this line and \(v_{11}\ne0\). If 11 is living, strict zero \(Av\) excludes a proper read: there \(H=Jp_1=X^3(X-1)^3/6\) has no permitted zero. If it is unit, \(\tau_{11}=1\), \(1/z\ne h_*\), and \(p_1(1/z)\ne0\), so it too detects the line and \(v_{11}\ne0\). Hence \(Dv=0\) (it is pure seventh and clears through11), and distinct clocks give the literal \(A_{12,11}=0\). A distinct living12 cannot be proper by the same zero-advance argument.

For equal mixed 11/12 the [true virtual half-anchor identity](https://github.com/dzhang314/RKResearch/blob/572da063c759446cbb6809d72cc4151454defc5b/ai-generated/research/ERK12-BOTH-RAW-MIXED-PAID-PENCIL.md) before its weighted tail applies **with the literal head** \(w^\ast=(y-x)w/10\), not a polynomial extension of \(w^\ast\) to eight heads. Its cubic raw correction is paid by the same four old fits and raw7 at 1 in the actual \(F_7\) basis above. Put \(N=J(Xp_1)-[J(Xp_1)(1)/JF(1)]JF,\ n=N/B,\ T^\ast=(10/(y-x))T_2\), and \(W_{\rm rat}=(6n+24n(h_*)X(X-1))/(X-h_*)\). At the first zero advances the half-anchor identity gives \(\eta/\kappa=W_{\rm rat}(l)/[l(l-1)]\). On a raw the canceled multiplier \((X-1)(W_0-w^\ast)\), \(W_0=(y-x)W_*/10\), is nonzero because \(H-W_0T^\ast\) has only the six old roots and the raw is a new distinct head. On a living unit \(p_1(l)\ne0\). At stage12 the sole donor gives \(A(Xv)_{12}=l(Av)_{12}\). For a proper living12 its advance \(H(l)=Jp_1(l)\) is nonzero. If both equal unit advances vanished, \(H(1/z)=T^\ast(1/z)=0\) by the nonzero raw head, so \(\kappa=Jp_1(1/z)\); the replay checks \(T^\ast(1/z)\) is a unit at precisely this scale. Thus in either mixed equal case the actual nonzero second advance forces \(6n(l)-l^2(l-1)=0\). The replay evaluates this at all ordered distinct proper roles \(l=c/z\) and the five unit roles \(l=1/z\); every value is a unit. No same-clock tap was declared zero.

All possible 11/12 clocks are now distinct and neither stage is proper living. Their \(Av\)-reads vanish by the actual \(Dv\) cutoff, so \(Av\) clears through12. The sole additional proper living site is one of 13/14. The preterminal living unit is either the other 13/14 (both 11/12 raw), or one of 11/12 with the other checkpoint raw.

### A single five-pool tail obstruction

Write \(u=Y_{17},t=Y_{18},q=\) the proper living checkpoint, \(s=1-z\), and \(\xi=\) the other checkpoint clock. Thus \(\{a,u,t,q,s\}\) are exactly the five proper reflected roots. On true \(Av\in E_6\) after12, \(h_{19}=0\) leaves precisely the possible pools \(a,u,t,q,\xi\). They must be distinct: with at most four the true \(hY^j Av=0\), \(0\le j\le3\), would kill at least one singleton of 17 and 18: only the other checkpoint can share one of their distinct proper clocks. Both live \(h\)-reads are active, and both actual scalar advances are nonzero because their proper \(\tau\)-reads are zero and their clocks are not \(0,z\). The same four moments on five labels give the single barycentric vector. At 17 and 18 the actual scalar advance is proportional to \(J_y=(1-y)^3(s-y)^3\), since both are proper and \(\tau\)-silent. For \(G(Y)=(Y-a)(Y-u)(Y-t)(Y-q)(Y-\xi)\), this gives \(h_{17}J_uG'(u)=h_{18}J_tG'(t)\).

The original three-site weighted inlet calibration gives \(\beta_u/h_{17}=(2t-a)/[t(a-2u)]\) and \(\beta_t/h_{18}=-1/t\), with the proper guards also units modulo five. Thus
\[
   \beta_u(a-2u)J_uG'(u)+\beta_t(2t-a)J_tG'(t)=0.
\]
If the other checkpoint is unit, \(\xi=0\). Otherwise it is a raw anchored head, and both checkpoints are fresh/distinct by the preceding pool argument. The genuine \(V\) has support through14; its \(VA\) read is zero at 14 by strictness. The original \(VA=\beta Y(Y-a)^2/4+h(Y-a)R_1\) makes that stage \(h\)-active and \(V_{14}\ne0\) by the calibrated \(D_2\) for a live (or the literal raw read \((Y_{14}-a)h_{14}(1-a/(2t))\ne0\), since \(2t-a\) is a unit at five). The actual \(VD\in W\) loses its accessory on \(Dv_0=0\), and its four active zeros at \(a,u,t,Y_{14}\) give \(VD=0\). Distinct 13/14 now give \(A_{14,13}=0\), hence \(VA\) stops through12. The raw checkpoint then gives \(R_1(\xi)=0\), or \(d\,\xi=n\) with \(d=ut+(a-u)(a-t),\ n=a u t\), by the true inlet ratio \(R_1(0)/R_1(a)=-ut/[(a-u)(a-t)]\). Use \((dY-n)\) in \(G\) to keep the calculation homogeneous; the unit case uses \((d,n)=(1,0)\). This argument never needs \(\sigma\) raw-silent on eight heads or any \((VAA)_{11}\) zero.

All five proper \(D_5\)-roots reduce integrally and separately at the split prime 113; the leading is a unit and the discriminant is protected by five distinct residues. The ordinary \(\beta_u,\beta_t\) computed from the seven effective Lobatto cardinals are the actual singleton proper weights (the unit pool may be shared, but has zero \(\beta\)). The exact companion checks all five early unit roles, 20 proper equal roles (product 40), and the two 120-role inlet/cardinal products 97 and 95 for unit and raw checkpoints. All are nonzero. This excludes the stated eight-anchor **eight-effective-head** chart, not the seven-effective-head complement at the same census.

Exact replay: run `python -B erk12-seventh-phase-six-label-lobatto.py --proper-nonlocal-eight-anchored-eight-heads`. No earlier mode is changed.

## Proper sole-local inlet with the length-two three-core

**Scope.** Keep real strict aligned ordinary ERK12 at width 19, the true earlier reverse rooms and original **proper** physical 15/16 inlet, \(W=hP_3+\mathbb R s_0\), \(L_6=W+WY=\operatorname{Ann}(E_5+\mathbb RT)\) of rank seven, and exactly one local sixth line \(r_a\) at \(a=Y_{15}=Y_{16}\). Here the actual wholly raw flag is \(F_5=U+\langle w,Cw\rangle\), \(\dim U=3,\ CU\subset U,\ C^2w\notin F_5,\ f_6=7\). The local line puts the true terminal pure in \(F_5+CF_5\). Literal origin must live: a separate living zero gives a second local line. Signed concentration fixes \(E_5\) pointwise, and the genuine inlet moments as in the [proper checkpoint](#earn-the-actual-crossed-checkpoint) force proper living16–18 and active raw15. The literal anchor and six paid ordinary marks make \(F_6\) wholly raw. The proof does not use a raw \(F_7\), a measured early cutoff, or a calibrated first-two head ratio.

**Earn the weighted cut.** The [proper sole-local bank](#proper-sole-local-inlet-the-actual-cross-is-nonzero-and-the-taps-are-distinct) is still valid: in \(r_a=hP_4+s_0Q\), \(Q\) cannot vanish because at least five individually active labels lie off \(a\). Use either \(S=h,\ s_0=r_a-hP_4,\ \deg P_4=4\), or \(S\in W,\ (Y-b)S=r_a-\nu h,\ \nu\ne0\), initially allowing \(b=a\). Both give \(L_6=S P_5+\mathbb Rr_a\). The [relative quartic test](#the-length-two-three-core-is-detected-through-physical-9) uses only the forward flag: \(F_3\subset U,\ f_3=2,\ F_4=U+\mathbb Rw\), with \(F_3\) detected through 3. Here \(S Y^j w=0\) through \(j=6\): in the constant bank use the true \(s_0Y^2w=0\) and the six \(h\)-marks, in the reciprocal bank the exact relation. The selected head pools cannot all vanish, since then each clock piece of \(w\) kills \(W+WY\), is pure by the six preterminal living zeros and terminal read, and is locally in \(U\). At least eight head pools are effective. A pure fifth outside \(U\) retains at least seven with its affine head multiplier, more than the six raw positions after 9. The same quartic contradiction applied to \(Au\) for \(u\in U\) invisible through 8 detects \(U\) through **8**.

The [actual reverse checkpoint](#earn-the-actual-crossed-checkpoint) uses just the inlet, the genuine rows \(V,U_A,U_{AA}\) and the bank. A local raw neutral to \(W\) is a true fifth pure, hence core; no such vector can start after 8. With this replacement the same strict double-zero and companion ratio tests earn fresh active \(14,13\), \(VD=0,\ A_{14,13}=0\), then a fresh offpole 12 with nonzero \(S\)-read (possibly a quiet reciprocal living read). The true rank-six suffix gives \(VYD=\kappa Z,\ U_AD=0\), where \(Z=S(Y-a)(Y-u)(Y-t)(Y-Y_{14})(Y-Y_{13})\) reads 12. These are actual paid rows, not projected grade-seven comparisons.

For \(\kappa=0\), \(U_A\) stops at 11 and \(U_{AA}\) at 10. In the constant or uncanceled reciprocal bank the same five distinct double-zero labels annul the nonzero degree-at-most-five \(\ell[(X-a)R_{\rm eff}-4R_1Q_0]\), \(\ell=1\) or \(X-b\), with notation as in the [zero-cross bank](#the-zero-cross-is-impossible). The actual 11 clock \(e\) is not \(a\) by the zero-\(U_{AA}\) raw15 ratio, nor reflected zero: its raw zero \(U_{AA}\)-read gives a sixth root (a quiet such read is a core axis). For the true \(r_0\in E_5\) zero through 10, write \(K=U_A r_0\), \(m_i=\int_0^1y^iP(y)\,dy\) with reflected model \(P\). The supported \(U_{AA}r_0,\ U_{AA}Yr_0,\ U_{AA}Ar_0\) give \(m_4=2am_3,\ 3m_5=10a^2m_3,\ m_6=5a^3m_3\); the three \(U_A Y^j r_0\) moments give \(4K=a^2m_2,\ 4eK=a^2m_3/3,\ 4e^2K=a^3m_3/3\). Hence \(m_2,\ldots,m_6=0\), impossible by the anchored square \(y^2(1-y)[P/(1-y)]^2\). The nonzero \(r_0\) exists by rank and cannot be pure by head debit and detected \(U\). In the canceled bank the offpole ratio \(U_{AA}=4Q_0(Y)U_A/(Y-a)^2\) instead gives the same true \(U_AD=0\) backward induction: \(U_{AA}=0\) everywhere and \(U_A\) supported at numerical \(Y=0\), contrary to its first moment.

For a nonzero equal 11/12 clock the pair must be mixed and proper. Its raw read \(S_r\ne0\); the genuine two-site \(e_\ell-(S_\ell/S_r)e_r\in L_6^\perp\) is the normalized living carrier. A quiet reciprocal \(b\) cannot repeat here, since its raw zero \(U_{AA}\) gives a null axis. The [same-clock primitive and actual adjacent relay](#the-actual-pair-cannot-repeat) use this carrier and no marker premise, hence the same 120-role test applies. Thus the taps are distinct, \(A_{12,11}=0\) by \(U_AD=0\), \(U_{AA}\) stops at 10 and \(U_{AAA}\) at 9.

**One late measure.** For the genuine nonpure \(r_0\) the selected moments \(S Y^j r_0=0\) hold through \(j=5\), by \(s_0Yr_0=0\) in the constant bank or exact recurrence otherwise. Physical 11–18 contain at most seven labels (15/16 repeat) and \(ST=0\). The pointwise zero \(U_{AA}\odot r_0\) would force \(P\) to vanish at all proper sites if all selected probe pools were zero, since \(r_a r_0=0\). Hence all seven are effective. The [genuine primitive pencil and next cutoff](#the-genuine-primitive-pencil) now transfer unchanged through their weighted polynomial calculation: \(P=JP=0\) at an earlier proper living site would use only wholly raw \(F_5,F_6\), and the checked factor \(g+1-2a\) prohibits it. The two raw late factors form \(T_r\), so the proper selected probe has weight proportional to \(1/[D'_5(y)T_r(y)]\). Their true zero-\(U_{AA}\) raw reads give the factor \(T_r\) in the correction, hence exactly the proper atom \(\beta_yP(y)\propto H_2(y)/[D'_5(y)M(y)]\). This argument replaces the earlier affine-marker scalar-class calculation; the genuine scalar \(JF_0\) alias in the primitive pencil is retained.

The same mixed linear or both-raw quartic tail identities therefore recover \(b\) and exclude constant/canceled banks. Their replay checks \(b\) is foreign and distinct from both endpoints and raw factors. The genuine next correction has polynomial factor \(\mathcal B=T_rB_3\) and \(\mathcal B(b),\mathcal B(1),\mathcal B(y)\ne0\) for every proper \(y\); its \(B_3\)-values are the earlier \(y^2(5a^2-6ay+2y^2)P(y)/[(1-y)^2D'_5(y)]\). At actual retained raw10 the zero \(U_{AAA}\) excludes the proper pole (the \((S,r_a)\) raw10/15 columns are independent by the local core test), any later raw repeat, and the other checked forbidden values. Thus \(B_3(Y_{10})=0\).

**Three marker pencils.** Use forward \(P_0=P(1-X)\), \(\rho=1-b,\ h_*=1-a,\ \ell=X-\rho\). The genuine terminal marker is \(F_0(C)\mathbf1=T/(42b_{19})+u+Q_2(C)w,\ \deg Q_2\le2\). For actual clock pools \(H_x=S_x\mathbf1_x,\ J_x=S_xw^x,\ R_x=S_xr_0^x\), the paid \(h\odot w\in L_6\) and \((C-\rho)S=\nu h-r_a\) give \(\ell J=HN\), \(\deg N\le5\), pointwise offhost. The local terms have zero pool. The \(H\)-measure is nonzero (else the eight head pools would all be at \(\rho\)), with at least twelve effective labels by its eleven scalar moments. The actual marker then gives \(\ell F_0=Q_2N\), because the difference has degree at most seven. Thus \(Q_2\) is quadratic; normalize it monic.

There are six retained nonorigin reads through 10. At an offhost clock at most one raw read survives, by the local \(S\)-neutral test. Away from \(\rho\) it is seeded: \(h\odot U=0\) pointwise offhost by the paid product on its invariant pieces, and its \(h\)-read is nonzero. At \(\rho\) the marker itself gives a seeded head ratio if \(Q_2(\rho)\ne0\) (a zero seed and head would give a local row); if \(Q_2(\rho)=0\), then \(N(\rho)\ne0\) and the pointwise product forces \(S_\rho=0\). At most one early retained host is available (local rank \(n_{h_*}-1\le \dim U_{h_*}+2\), and 15/16 survive). It must be a marker root, since otherwise the head is zero and \(P_0(h_*)\ne0\) forces seed zero; such an early local row cannot be \(r_a\), which reads the inlet.

Write \(R=P_0H+A_1J\) with \(A_1\) affine, and allow any legitimate numerical-zero raw echo. If \(Q_2\) does not use \(\rho\), \(R=H(P_0+A_1F_0/Q_2)\) including at \(\rho\), so the degree-five polynomial and six early reads require one host. Another proper marker root would also give the zero \(0\), which cannot be any early echo (then its zero head gives the forbidden literal-origin contrast). Thus \(Q_2=X(X-h_*)\). If \(Q_2\) uses \(\rho\), the mean \(J\)-mark gives \(\sum H_x/(x-\rho)=0\) by polynomial division, since \(N(\rho)\ne0,H_\rho=0\). Twelve effective scalar sites would have nonzero barycentric Cauchy value there, so there are thirteen, and \(\ell P_0+A_1N\) has six zeros from the seven effective probe pools. The second marker root is \(h_*\) with one early host (otherwise six early nonzero offhosts plus the anchor would overfill the degree), or zero with no early host.

Put \(\xi=1-Y_{10}\). The two quartics use \(S_e=F_0/[X(X-h_*)]\), with \(P_e=P_0\) or \(\ell P_0/X\); the quintic uses \(S_e=D_5,\ P_e=\ell P_0\). In every case the remaining offhost roots are those of \(B+\alpha S_e\), where \(B=(S_e(\xi)P_e-P_e(\xi)S_e)/(X-\xi)\). Use \(K_r=(S_e(r)B-B(r)S_e)/(X-r)\) to delete an omitted root.

**Actual fourth read and exact projective cuts.** In the chronological \(U\)-quotient, the lifted primitive differs from its true residual only by \(\pi Av,\ v\in U\subset F_4\), so belongs to \(\omega P_1\) through degree five. The [two genuine first-three fits](#the-quadratic-terminal-marker-closes-the-two-guarded-mixed-receivers) give the first three distinct nonzero seeded clocks: a bad preceding read would pull back an early local sixth row. For their hull \(\Phi\), \(G_*=J[X\Phi]\) has all previous derivative inputs zero through the actual fourth read \(d\). Use \(\bar G_*=G_*,\ell G_*/X,\ell G_*\) in the respective normalized pencils.
* Quintic: \(D=K_r\) is the four-clock hull after omitting the fifth \(r\). Since \(\bar G_*\in\langle S_e,XS_e,D,XD,X^2D\rangle\), its projection off \(S_e,XS_e,B,XB\) is proportional to projected \(D\). The two highest \(r\)-terms of \(K_r\) lie in that fixed bank, giving projected degree at most two.
* Quartic with no host among four: \(D=B+\alpha S_e\), and \(\bar G_*\) projects to zero off \(S_e,XS_e,B,XB\). With a seeded host, \(D=(X-h_*)K_r\) and \(Z=(h_*-\xi)B+P_e(\xi)S_e\) is the true head surrogate. Since \(A_1(h_*)\ne0\), the identity \((h_*-\xi)(X-r)K_r=S_e(r)Z-Z(r)S_e\) replaces \(XD\) by \((X-h_*)S_e\) in the fixed bank \(Z,XZ,(X-h_*)S_e\). The projected \(D\) again has degree at most two. This is an exact span replacement, not a division by a residue of \(Z(r)\).
* If the host is seedless fourth, its actual head is nonzero, so \(A_1(h_*)=0,\ Z(r)=0\). The true primitive affine coefficient vanishes there. With \(\Phi=K_r\), test \(\bar G_*\in\langle (X-h_*)S_e,K_r,XK_r,X^2K_r\rangle\) by degree-at-most-twelve minors and their gcd with \(Z\).

In the first three tests, substitute the synthetic quotient \(\Phi=D/(X-d)\) in both fourth-clock charts. The padded \((4,3)\) Sylvester norms have parameter degrees bounded by \(36,7,29\), respectively; bounded-degree interpolation computes them exactly. At parameter infinity the homogeneous leading banks give the direct gcds in the two fourth charts. In a finite parameter chart both padded norms are necessary even at fourth infinity (the corresponding leading \(D\)-coefficient and homogenized synthetic quotient vanish in that chart); one fourth chart is always finite. No unknown early clock or pencil parameter is assumed integral, taking projective reductions over the unit cubic place.

Run [the shared replay](erk12-seventh-phase-six-label-lobatto.py) with the option **--two-escape-proper-sole-local-length-two**. It reuses the existing same-clock and weighted P/B3 providers, then [checks](erk12_tail_marker_pencils.py) the two quartics and quintic for 20 mixed and 30 both-raw coefficient frames at 1277 (78 irreducible residue factors). The only finite quintic residue has \(Y_{10}=504\), omitted \(r=1163\), and fourth \(d=1242\) after the direct fourth gcd. The first-three cubic has unit leader and coefficients \((250,325,159,1180)\); synthetically removing its true third root and using the two actual first-three fits gives \((368,457,380)\) and \((71,588,211)\), with common gcd one. This excludes the exact **proper sole-local length-two** inlet, not the numerical-zero inlet or unrestricted ERK12.

## Numerical-zero sole-local inlet with the length-two three-core

**Separate scope.** Keep the same real strict aligned width-19 ordinary ERK12 reverse rooms and actual wholly raw length-two flag \(F_5=U+\langle w,Cw\rangle\), \(\dim U=3\), \(CU\subset U,\ C^2w\notin F_5,\ f_6=7\), but now the true physical 15/16 inlet has \(a=Y_{15}=Y_{16}=1\) and is the **only** local sixth clock. This section does not assume a raw sixth or seventh pure space, a calibrated first-two ratio, or an affine marker.

**True numerical geometry.** The late living zero gives the literal-origin contrast, and actual signed concentration fixes \(E_5\). The original suffix gives \(\beta_{18}\ne0\) and the right pivots. The three paid \(Av_0\)-moments force 16 living: otherwise their at most two proper support labels give \(3-4(u+t)+6ut\equiv3\bmod5\), impossible. Thus 16 is the only living zero, literal origin is raw, raw15 is active, and \(r_a=e_{16}^*-e_1^*\) is the sole local line; \(r_av_0\ne0\) from its actual living weight. The terminal pure is in \(F_5+CF_5\) by the local line. Keep the two sole-local bank forms in the [numeric calibrated section](#the-guarded-numerical-zero-sole-local-inlet-is-impossible). The canceled reciprocal \(b=1\) is impossible because \(r_{a,15}=0,\ h_{15}\ne0\). The same seven head moments and relative quartic proof as for the [proper length-two bank](#proper-sole-local-inlet-with-the-length-two-three-core) give \(F_4=U+\mathbb Rw\) and detect \(U\) through **9**: outside \(U\) a pure fifth has seven selected head labels, whereas after 10 only six raw positions are possible even with raw17. The honest local pure test uses living16 at zero, not a weight at literal origin.

For a clock piece \(u\in U\), the paid \(h\odot u\in L_6\) is local and hence zero off \(a\); at \(a\) it is also zero since \(u_1=u_{16}=0\). Thus \(U_a\) misses 1,15,16; the local rank \(n_a-1\le\dim U_a+2\) forces all other zero raw axes into \(U\) and \(w_{15}\ne0\). Offpole a raw-neutral vector to \(S\), supported after 9, is forbidden by the genuine local core test. This proves the needed raw/raw veto but not disjointness from earlier living proper clocks.

The true reverse formulas for \(V,U_A,U_{AA}\) are the same numeric ones. If 17 is raw, the actual inlet ratio \(\beta_u/h_u=(4t-2)/(t(2-4u))\) gives \(t=1/2\), including \(u=0\). At 14 the strict double zeros forbid a quiet raw (then \(S=0\)), quiet proper live (\(\beta L\ne0\)), zero-clock raw (core), or an old tail repeat (raw-neutral, or the incompatible \(R\)-root and nonzero living \(\beta L\)). This earns active fresh \(Y_{14}\) and \(VD=0\) by the inlet and four active roots. At 13 the actual companion \(B_*A=R_*U_A-20U_{AA}\) at zero \(U_{AA}\) forbids a mixed repeat by unequal \(\beta/h\); raw/raw and living/living are already forbidden. Therefore \(A_{14,13}=0\) and 13 is fresh active too. At 12 the same true zero-\(U_{AA}\) tests give a fresh offpole read, allowing quiet proper living \(b\) only with nonzero \(U_A\). The actual rank-six suffix and supports earn \(VYD=\kappa S(Y-1)(Y-u)(Y-t)(Y-Y_{14})(Y-Y_{13})\) and \(U_AD=0\).

Choose actual \(r_0\in E_5\) zero through 10 with nonzero reflected model \(P\) by the head debit. Its six selected moments are the same true \(SY^j r_0=0\), \(0\le j\le5\), by recurrence or \(s_0Yr_0=0\). If \(\kappa=0\) the same three supported \(U_{AA}\) and three single-row \(U_A\) moments as in the proper branch give the positive anchored-square contradiction with \(a=1\). Here \(e=Y_{11}\ne1\) by the true zero raw census; if \(e=0\) is already an unmarked clock, it would repeat a raw unit, forbidden. Otherwise its actual raw zero \(U_{AA}\)-read adds a sixth distinct root to \((X-1)\mathcal H-4\ell RQ_0\), nonzero at 1. No division by \(R(0)\) is used.

If the nonzero 11/12 cross repeats, the six selected moments over at most six late numerical labels (both 11/12 and 15/16 repeat, \(ST=0\)) kill all probe pools. The pointwise \(U_{AA}\odot r_0\) vanishes away from the repeated fibre, so \(P\) vanishes at all other proper living sites. The actual \(U_{AA}Ar_0=0\) then kills a possible lone proper value: the ordinary \(\beta M_1P\) sees neither the living zero (anchor) nor terminal. Hence \(P=0\), a contradiction, with no assertion that an individual sixth living read is scalar. Thus the cross is nonzero and distinct, \(A_{12,11}=0\), \(U_{AA}\) stops at 10, \(U_{AAA}\) at 9. The same zero-second-advance tests make 11 fresh from the other late clocks.

**Transfer the effective quadratic, not the affine marker.** All seven late selected probe labels are nonzero, or the actual pointwise zero \(U_{AA}\odot r_0\) would kill every proper model read. If \(W_g\) is the early proper living hull and \(T_r\) the \(g+1\) distinct late raw factors, at a late proper living \(y\) the genuine selected weight has denominator \((y-1)D_5'(y)T_r(y)/W_g(y)\). This uses only the actual late numerical labels; a late raw and an early living proper label may coincide. Since raw15 earns \(\mathcal H(1)=0\) and every raw cutoff has the zero second advance and nonzero selected read, \(H=30\mathcal H/(X-1)\) is divisible by \(T_r\). Thus the actual proper atom is \(\beta_yP(y)\propto P_2(y)/[M(y)D'_5(y)]\) for \(P_2=W_g H/T_r\), \(\deg P_2\le2\). At an early proper \(y\) simply use \(P(y)=W_g(y)=0\), with no division there. The paid \(U_{AA}Ar_0\) gives the tracked \(\mathfrak m(P_2)=0\), so the [existing late tests](#exact-consumers-for-the-marked-cuts) apply. A raw17 may equal an early proper label, since the actual \(X-u\) cancellation never divides by a difference with that early read.

The only extra inventory is complementary proper \(u,t\), raw checkpoint \(q=1/2\), and the midpoint living early (no late repeat). The case with two early proper nodes fails the same real sign; the mixed taps require exactly the eight new ordered roles. The same padded constant mixed resultant and reciprocal \(K(r_g)=0\) recovery check all eight at 239, with products **5 and 88**. Noncomplementary \(q\) is off proper by the old unit test. The two existing reciprocal raw17 complementary pairings are the only remaining roles; their midpoint/complementarity guards are exact because the proper roots reduce injectively.

**Shared remaining quintic.** In those two roles all five proper sites are late. The [existing exact model reconstruction](#the-two-complementary-pairings-have-one-anchored-polynomial) gives the same anchored \(P_0\) and reciprocal \(b\), but no calibrated early ratio is transferred. The two \(b\)-residues at 1277 are 316 and 656, off ordinary. As in the proper length-two product, \((X-\rho)F_0=Q_2N\) with \(\rho=1-b\), \(\deg N\le5\); \(Q_2\) is quadratic. Its raw15 read forces the root zero. A proper second root would give a quartic head and a degree-at-most-five \(P_0+A_1F_0/Q_2\), with all six distinct early offhost zeros, impossible since the selected probe pools are nonzero. Thus \(Q_2=X(X-\rho)\), the silent absent \(\rho\) earns the same Cauchy count, and the common pencil has \(P_e=(X-\rho)P_0,\ S_e=D_5\). The actual next correction has factors \(Y-1,Y-u\) from the genuine zero raw15/17 reads; its \(B_3\) has the same weighted proper interpolation as above. Retained raw10 is neither a zero-clock core axis nor a raw peer of 17, so \(B_3(Y_{10})=0\).

The [same fourth-read rank engine](erk12_tail_marker_pencils.py) now checks the quintic with \(\xi=1-Y_{10}\); first-three local pullback still uses the early literal anchor with seed one and no local row through 10. All six coefficient frames (two \(b\) values and cubic roots \(Y_{10}=-38,-341,6\)) pass both projective charts, no residual third fit needed. Run the [shared replay](erk12-seventh-phase-six-label-lobatto.py) with **--two-escape-numeric-sole-local-length-two**. This excludes only the stated numerical-zero sole-local length-two inlet; the other numerical, proper, and forward flags retain their separate hypotheses.

## Numerical-zero two-local length-two: detected by nine, and raw17 cannot be the other host

**Scope.** Keep real strict aligned ordinary ERK12 at width 19, the true numerical-zero 15/16 inlet \(a=1\) with original right pivots, \(W=hP_3+\mathbb R(r_a-r_s)\), and the two actual local \(L_6\)-lines. The actual wholly raw flag is \(F_5=U+\langle w,Cw\rangle\), \(\dim U=3,\ CU\subset U,\ C^2w\notin F_5,\ f_6=7\). Use the same paid terminal/local-line concentration as in the [numerical inlet](#numerical-zero-sole-local-inlet-with-the-length-two-three-core): literal origin is raw, proper18 lives by the original suffix, and living16 is the sole zero by the inlet's mod-five test. Raw15 is active and \(r_a=e_{16}^*-e_1^*\). The cutoff below allows 17 living or raw, regardless of the other host \(s\). The subsequent exclusion assumes \(s=Y_{17}\) with 17 raw only.

**Detection through 9.** The [true relative quartic rank proof](#the-length-two-three-core-is-detected-through-physical-9) supplies \(F_3\subset U,\ f_3=2\) detected through 3, and \(F_4=U+\mathbb Rw\). The genuine \(hY^jw=0\) through \(j=5\) require at least seven effective head pools: if all vanished each clock piece would kill \(W+WY\), be pure by the six actual preterminal living zeros and terminal zero, and be in \(U\) by locality. An affine head multiplier therefore retains at least six in any pure fifth outside \(U\). Such a vector after 10 would force every physical 11–15 and 17 raw and \(h\)-active at six distinct clocks. But the true **first** inlet comparison \(U_A=VA=\beta L+h(Y-1)R_1\) is zero at 14 and 17 since \(V\) stops at 14; the distinct offpole raw14/17 would be two roots of the nonzero affine \(R_1\). This uses no subsequent checkpoint. Thus a pure fifth after 10 is in \(U\). If \(u\in U\) vanished through 9, then \(Au\in U\); a nonzero such \(u\) together with \(F_3\) would give \(AU\subset F_4\), contradicting the same true relative quartic rank. This earns **through 9**, not through 6. Any nonzero actual \(r_0\in E_5\) zero through 10 is nonpure.

### Literal host mark and same-clock relay

This calculation applies at the late host in the preceding physical-17/18 cases and below. Let \(*\) be the actual active suffix reference at proper \(s\), with \(U_{A,*}=U_{AA,*}=0\), \(\rho=r_{s,*}\ne0\). On its fibre the true prefix line is \(Z_i=r_{s,i}-\rho h_i/h_*\). Subtract the two actual advance equations at \(*\), obtaining
\[
 \lambda Z_i=M(s)(\beta_i-\beta_*h_i/h_*)-U_{AA,i}
              =\frac{M(s)}{L(s)}U_{A,i}-U_{AA,i}.
\]
Consequently a zero-second-advance crossed peer of opposite raw/living status has the asserted nonzero \(Z_i\) whenever its actual \(U_{A,i}\ne0\). At a late host let \(B=(s-c)(s-d)\); from that crossed read \(\kappa/\lambda=BL(s)/M(s)\). The offhost mark is \(U_A/h=\chi(X-1)(X-r)\), \(r\) the other old tail clock, with \(\chi=-\kappa\rho/[h_*(s-1)(s-r)B]\). The literal \(\lambda\rho=\beta_*M(s)+h_*R_3(s)\) therefore gives the proper host mark
\[
       \chi(s-r)=R(s)-\frac{(s-1)R_3(s)}{4Q_0(s)},\qquad
       N(s)=-4\chi(s-r)Q_0(s).
\]
No sum of the \(h\)-reads or of presumed remaining peers is required.

Once the genuine \(A_{14,13}=0\) and \(VD=0\) are earned, for \(x=Y_{11}=Y_{12}\) write \(B_x=(x-c)(x-d)\), with actual source labels \(c,d\) at 13/14, and \(A_*=A_{12,11}\). The weighted \(VD\) reads at 11 and 12 give the true relay
\[
 (VYD)_{11}=B_x U_{A,11}
          -[(2x-c-d)U_{A,12}+B_xV_{12}]A_* .
\]
It keeps the row-12 term. If the shared clock is the late host \(s\), with \(U_{AA,12}=0\) and nonzero \(A_*,U_{A,12}\), the literal identity on 11 gives \(BL/M=2s-c-d+B V_{12}/U_{A,12}\). If the shared clock is a receiver in the zero-cross case, \(B_x=0\) gives exactly the zero-tap relay used above.

### The other host at raw physical 17

Let \(u=s=Y_{17}\) (possibly \(u=0\)); then the original inlet ratio makes \(t=Y_{18}=1/2\). The [true numerical tail](#the-true-cutoff-and-two-crossed-reads) gives \(V=\beta(Y-1)(Y-t)\), \(R=R_1=k_0(X-u)\), \(R(t)=-1/8\), and \(U_{AA}=\beta M+hR_3+\lambda(r_a-r_s)\), \(\lambda\ne0,\ R_3(1)=0\). A local raw \(L_6\)-neutral is pure fifth and core. At \(a\), \(h\odot U=0\) by the paid local product and the zero literal-origin read; local rank then makes all additional zero raw axes core, with \(w_{15}\ne0\). An extra raw \(u\)-peer at zero \(U_{AA}\) would have the same \(hR_3(u)=\lambda r_s\) ratio as raw17 and give a true two-site neutral after 9. A living \(u\)-peer at zero \(U_A\) is impossible since \(R(u)=0\). No scalar-pool or four-core hypothesis is used.

At strict 14, the double-zero and neutral tests give fresh active \(c\) and \(V_{14}\ne0\). The genuine \(VD\in W\) loses the accessory on the inlet and vanishes at \(1,u,t,c\), so \(VD=0\). At 13 an offhost \(c\)-repeat fails the core, concentration or true companion \(B_*A=R_*U_A-20U_{AA}\) ratio test. Thus \(A_{14,13}=0\), and the same double-zero tests give fresh active \(d\). Both live: a distinct active raw zero \(U_A\) would give another \(R\)-root. If \(\rho=r_{s,17}=0\), \(N=(X-1)R_3-4RQ_0\) has the four true unmarked roots \(u,t,c,d\). Its log derivative at 1, \(1/(1-u)-2\), would leave positive proper reciprocals summing to \(-2\) after cancelling \(u\). Thus \(\rho\ne0\).

The genuine rank-six suffix gives the prefix line \(Z=r_s-\rho hB_u^*(Y)/h_{17}\) with cardinal against \(1,t,c,d\), and \(VYD=\kappa Z,\ U_AD=0\). At 12 the zero-second-advance tests exclude old offhost repeats and any raw \(u\)-peer. A fresh offhost has nonzero \(Z\); at a living \(u\)-peer, \(Z_i=\beta_i M(u)/\lambda\ne0\) by the literal zero \(U_{AA,i}\) and raw17 ratio. The true 12 identity is \((VYD)_{12}=(Y_{12}-c)(Y_{12}-d)U_{A,12}\). For \(\kappa=0\), 12 is a fourth proper \(N\)-root. Proper \(u\) would then satisfy \(20-1/(1-u)=1/(1-u)-2\), forcing \(u=10/11\), impossible at five. For nonproper \(u\) and omitted proper \(g\) one gets \(u=(20-21g)/(21-22g)\); with \(P_3=120Q_0\), the true quadratic is \(P_{\rm raw}=[(X-u)P_3-(1-u)E]/(X-1)^2\), \(E(X)=\prod_{z\ne g}(X-z)/(1-z)\) over proper \(z\). If 11 is raw it is a true root, because its zero \(U_{AA}\) gives \(R_3(e)=0\) at the distinct offhost raw \(e\).

For a nonzero equal **offhost** 11/12 pair, \(r_s r_0=0\) and \(\rho\ne0\) kill the sole late \(u\)-read of \(r_0\), at raw17. The five true \(hY^jr_0\) moments then have at most five numerical labels (both 11/12 and 15/16 repeat), so all pools vanish. The pointwise \(U_{AA}\odot r_0\) away from the repeat kills every other proper model value, and the supported \(U_{AA}Ar_0\) ordinary moment kills the possible remaining value, as in the [six-pool same-clock test](#numerical-zero-sole-local-inlet-with-the-length-two-three-core). A nonzero equal **host** pair is raw11/living12 at proper \(u\). Write \(B=(u-c)(u-d)\), \(A=A_{12,11}\ne0\) (else raw11/17 are zero-second-advance neutrals). The [literal host read and relay](#literal-host-mark-and-same-clock-relay) apply with \(U_{AA,11}=(U_A)_{12}A\). Thus \(BL(u)/M(u)=2u-c-d+4B(u-t)/[u(u-1)]\), forbidden by the twelve cleared p113 tests. Taps are therefore distinct, \(A_{12,11}=0\) by \(U_AD=0\) for nonzero \(\kappa\), and \(U_{AA}\) stops at 10.

For proper \(u\) in that distinct cut, use the three existing [raw17 midpoint selectors](#proper-raw-17-the-midpoint-uses-the-same-crossed-selector). The [literal host mark](#literal-host-mark-and-same-clock-relay) with reference raw17 earns their marked \(N(u)=-4\chi(u-t)Q_0(u)\) at a crossed living \(u\)-read, without an \(h\)-pool premise. The mixed offhost living selector is unchanged even if \(u\) lives through 10.

For nonproper \(u\), all distinct cuts have only raw17 at \(u\) after 10, so \(r_s r_0=0\) kills its probe read. The five \(h\)-moments give six effective remaining probe labels or all zero; the latter is impossible by pointwise \(U_{AA}\odot r_0=0\). If all five proper sites are late, no arithmetic is needed. The actual \(h\odot w\in L_6\) gives pooled \(J_x=H_x B_4(x)\), \(H_x=h_x\mathbf1_x,\ J_x=h_xw^x\), and pointwise offhost. Nonzero head pools and ten scalar \(h\)-moments imply at least eleven nonzero \(H_x\), so the marker gives \(F_0=Q_2 B_4\) with ordinary quadratic \(Q_2\) containing \(X\) (raw15). The six retained early nonorigin reads are all raw. At most one early \(u\)-read is retained: no head feature there because \(u\) is foreign, and local rank \(n_u-1\) leaves at most two coordinates after \(U,T\), including 17. If seedless it would pull back a local \(L_6\) row through 10, impossible since \(r_s\) reads 17. Other early raw reads are distinct offhosts, active and seeded (the local neutral test and paid \(h\odot U=0\) offhost). Thus the six true probe fits give six distinct zeros of \(P_0+A_1 B_4\), a degree-five polynomial which cannot be zero because its scalar \(h\)-weighted pools are the six effective probe pools. This also covers \(u=0\), with the terminal axis accounted for separately.

Otherwise one proper \(g\) is early, one crossed \(e\) raw: two raw distinct crossed reads would force \(R(t)=0\), and with zero cross 12 is living. The six-label selected measure at late proper \(y\) has weights proportional to \((y-g)/[(y-1)(y-e)D'_5(y)]\). The true zero second advance gives \(\beta_yP(y)\propto P_2(y)/[M(y)D'_5(y)]\) with \(P_2=(X-g)R_3/[(X-1)(X-e)]\), using the two literal raw factors. At early \(g\) both sides vanish even if \(g=e\); divide only at late proper reads. Thus the genuine \(U_{AA}Ar_0=0\) gives the tracked \(\mathfrak m(P_2)=0\). For mixed nonzero cross, the true secant makes \(P_2\) proportional to \((X-g)L_{ty}\); for zero cross, use the true root \(e\) of \(P_{\rm raw}\) and \(P_2\propto(X-g)[(P_{\rm raw})_2 X+(P_{\rm raw})_1+(P_{\rm raw})_2e]\). The former linear functional and latter padded \((2,1)\) resultant are nonzero at 113, products 73 and 106. None of these tests uses any individual scalar \(Ar_0\) living read.

Run the [shared replay](erk12-seventh-phase-six-label-lobatto.py) with **--two-escape-numeric-two-local-length-two-raw17-host**. It retains the old proper distinct outputs and checks the three new small tests \(12/30,\ 12/73,\ 4/106\). This excludes the other host **at raw physical 17** in the stated length-two numerical-zero two-local phase; other host locations are not included here.

## Numerical-zero two-local length-two: raw17 and the living-18 host

**Scope.** The actual numerical-zero two-local length-two chart above, with true [detection through 9](#numerical-zero-two-local-length-two-detected-by-nine-and-raw17-cannot-be-the-other-host); original \(a=Y_{15}=Y_{16}=1\) inlet, physical17 raw at \(u\), and the second local clock is \(s=t=Y_{18}\). The true inlet ratio places \(t=1/2\) even if \(u=0\). No four-core calibration or local line at \(u\) is used. This is the adjacent living18-host orientation, not the previously checked \(s=u\) or either backward-new host.

Use the genuine weighted rows \(V=\beta(Y-1)(Y-t), U_A=\beta L+h(Y-1)R,\ U_{AA}=\beta M+hR_3+\lambda(r_a-r_s)\), \(R=k_0(X-u)\), \(R(t)=-1/8,\ R_3(1)=0\). At raw17 \(R_3(u)=0\), since it is offhost. Pure-axis/neutral tests from the preceding raw17-host cutoff only need the through-nine detection: a clock-local raw \(L_6\) neutral is true pure fifth and core. Numerical zero has no further raw slot after 9 because \(h\odot U\) is zero at the local \(r_a=e_{16}^*-e_1^*\) by its origin read and \(U_a\) already consists of the zero axes other than 1,15,16.

At strict 14, \(U_A,U_{AA}=0\). A raw \(t\)-peer would be \(h\)-silent since \(R(t)\ne0\), then \(r_s\)-silent by \(U_{AA}=0\), so core. An offhost \(u\)-raw repeat is neutral, a living \(u\)-peer fails \(\beta L\) since \(R(u)=0\). Usual quiet tests reject a silent fresh raw or live; thus 14 is fresh active \(c\) and \(V_{14}\ne0\), giving \(VD=0\) from the four labels and inlet. At 13 a \(c\)-repeat is forbidden by the actual companion ratio at zero second advance (mixed), raw neutral or concentration. Hence \(A_{14,13}=0\), and the same zeros earn fresh active \(d\). Both live since the unique affine \(R\)-root was already raw17. If \(\rho=r_{s,18}=0\), \(N=(X-1)R_3-4RQ_0\) has the four unmarked roots \(u,t,c,d\) with log derivative \(1/(1-u)-2\) at 1, so the three positive proper reciprocals sum to \(-2\), contradiction.

The genuine suffix rank six gives the prefix line \(Z=r_s-\rho h B_t^*/h_t\), cardinal against \(1,u,c,d\) (\(h_t=h_{18}\ne0\)). At a raw \(t\)-peer with zero \(U_{AA}\), the [literal formula](#literal-host-mark-and-same-clock-relay) gives \(Z_i=-h_i\beta_t M(t)/(\lambda h_t)\). Such a raw peer must be active or it would be a local core axis. At 12 the other possibility is fresh active offhost: no repeat of old \(u,c,d\) by the same zero-\(U_{AA}\) companion/neutral tests, and no numerical-zero slot. Thus \(Z_{12}\ne0\), \(VYD=\kappa Z,\ U_AD=0\) from the same paid cut. The true two-tap identity is \((VYD)_{12}=(Y_{12}-c)(Y_{12}-d)U_{A,12}\). If \(\kappa=0\), 12 cannot be a raw \(t\)-peer with \(U_A=0\); a raw offhost zero would need the repeated \(u\). Hence 12 is a fourth unmarked proper/old-raw collection \(u,c,d,Y_{12}\), giving the same impossible sum of three positive reciprocals.

Suppose the taps repeat offhost. They are mixed proper; \(r_s r_0=0\) forces \(P(t)=0\) at its sole late \(r_s\)-read 18 (all earlier same-clock reads through10 vanish). Thus the five true \(hY^j r_0\) moments see at most five numerical labels, after two repeats and the silent selected probe at 18. The same supported same-clock lemma as in raw17-host now gives \(P=0\). If the taps repeat the host \(t\), both are raw. Write \(B=(t-c)(t-d), A=A_{12,11}\). If \(A=0\), both \(U_{AA}\)-reads are zero and give a raw neutral by equal \(r_s/h\) restrictions, impossible. The [literal host relay](#literal-host-mark-and-same-clock-relay) with \(V_{12}=0\) gives \(BL(t)/M(t)=2t-c-d\), i.e. \(15B-4(1-c-d)=0\). This fails all six proper assignments at 43 (product 5).

The distinct nonzero taps earn \(A_{12,11}=0\), \(U_{AA}\) stopping through 10, and freshness at 11. The same [literal host mark](#literal-host-mark-and-same-clock-relay) gives \(U_A/h=\chi(X-1)(X-u)\) offhost, with \(N(t)=-4\chi(t-u)Q_0(t)\) at a raw \(t\)-peer. Raw offhost crossed \(e\) gives \(\chi=R(e)/(e-u)=k_0,\ R_3(e)=0\). Two such raw marks give four \(R_3\)-roots \(1,u,e_1,e_2\); one with a living mark gives \(\beta L=0\) there, and one with raw \(t\)-mark gives \(R_3(t)=0\) and four roots \(1,u,e,t\). Each is impossible, testing the true living \(c,d\) second zero if \(R_3=0\).

Thus the two marks are either actual living or one actual living and one raw \(t\)-mark. Cancel the true \(X-u\) from \(H=30R_3/(X-1)\), which has the raw17 root. The proper unmarked and marked rows are exactly the “two marks, old raw \(u\)” four-row \([A,xA,-P_3(x),\delta P_3(x)]\) selector in the old numerical living-host replay, \(A=30(x-1)^2\), \(\delta=1\) on the two marks. In this matrix the affine basis is \(R_3/[(X-1)(X-u)]\) after absorbing the nonzero \(R\)-scale, i.e. the displayed \(H/(X-u)\) divided by 30. They give the same nonzero 30-role product 3 at 43. All known proper roles are distinct from the late \(u\), even if \(u\) is itself a proper clock with an earlier living carrier. No early head calibration, no projection of an upper grade, no \(h\)-pool assumption. This closes the actual living18 host with raw17 in the length-two chart only.

Run the [shared replay](erk12-seventh-phase-six-label-lobatto.py) with **--two-escape-numeric-two-local-length-two-raw17-living18**. It retains the old distinct coefficients and checks the six new equal-host roles.

## Numerical-zero two-local length-two: the raw17 backward-new hosts

**Scope.** Keep the actual numerical-zero two-local length-two inlet and its true through-nine detection above, with 17 raw at \(u\), \(t=Y_{18}=1/2\), and the second host \(s\) off \(u,t\). This section treats both actual receiver orders and a repeated 14/13. It uses neither the calibrated head ratio nor the old disjoint scalar-class census.

**Admission and distinct clock cuts.** Use the true numerical rows \(V=\beta(Y-1)(Y-t),\ U_A=\beta L+h(Y-1)R,\ U_{AA}=\beta M+hR_3+\lambda(r_a-r_s)\), with \(R=k_0(X-u)\), \(R(t)=-1/8,\ R_3(1)=R_3(u)=0\). The raw \(u\)-read is offhost. For \(N=(X-1)R_3-4RQ_0\) the true four unmarked roots \(u,x_1,x_2,x_3\) (three proper) are impossible: its log derivative at 1 is \(1/(1-u)-2\), so three positive proper reciprocals would sum to \(-2\). This includes \(u=0\).

At 14, the actual double-zero reads, local neutral and quiet-axis tests as in the [raw17-host cut](#numerical-zero-two-local-length-two-detected-by-nine-and-raw17-cannot-be-the-other-host) prohibit old repeats and require a new active **living** clock (a new raw zero \(U_A\) would be another affine root). The true \(D_2\) test gives \(V_{14}\ne0\) and the four labels give \(VD=0\). If 13 is distinct, \(VD\) gives the actual \(A_{14,13}=0\), followed by the same fresh proper living conclusion. At an offhost 14, its mixed repeat at 13 is forbidden by the true companion ratio, raw/raw neutral or concentration. Thus unless \(s\) occurs at 14 or at distinct 13, the unmarked quartet \(u,t,Y_{14},Y_{13}\) is impossible. This admits both actual orders, without a later-quiet-host assumption.

For distinct receivers let \(d\) be the other clock, \(\rho\) the actual living \(r_s\)-read. If \(\rho=0\), the same quartet fails. The true suffix gives \(Z=r_s-\rho h B_s^*/h_*\), cardinal against \(1,u,t,d\), and \(VYD=\kappa Z,\ U_AD=0\). At a raw \(s\)-peer with \(U_{AA}=0\), the [literal host read](#literal-host-mark-and-same-clock-relay) gives \(Z_i=-h_i\beta_s M(s)/(\lambda h_*)\ne0\) (otherwise core). At 12 fresh offhost or such a peer exhaust the zero-second-advance ratio/neutral tests, and \((VYD)_{12}=(Y_{12}-s)(Y_{12}-d)U_{A,12}\). If \(\kappa=0\), offhost12 gives the forbidden quartet. If it is raw \(s\), \(U_{A,12}\ne0\) and \(VD\) kills the actual tap into the other receiver \(d\). For \(Y_{11}\ne s\), \(U_AD\) gives \(A_{12,11}=0\) and the fourth unmarked root at 11. For \(Y_{11}=s\) the [equal-clock relay](#literal-host-mark-and-same-clock-relay) with \(B_x=0\) is \((VYD)_{11}=-(s-d)U_{A,12}A_{12,11}\), forcing the zero tap and a neutral on the two raw peers. Thus \(\kappa\ne0\), 12 is offhost, and an equal offhost pair is excluded by five selected \(h\)-moments as above: \(r_s r_0=0\) kills the sole late host probe at \(s\), so six numerical pools reduce to at most five, and the true \(U_{AA}Ar_0\) kills the possible remaining proper value. The actual distinct taps earn \(A_{12,11}=0\); 11 cannot be a raw \(s\)-peer because \(Z_{11}\ne0\) but its two-tap factor would vanish.

The two actual fresh offhost marks are therefore \(U_A/h=\chi (X-1)(X-u)(X-t)/(X-s)\). These are the [old distinct receiver tests](#first-backward-new-numerical-zero-host-rows-1413-cannot-be-distinct) with raw17 in either actual order, products \(12/95,\ 24/87\) at 181. The true \(H=30R_3/(X-1)\) has the raw \(u\)-factor; two raw marks would add too many roots. If \(u\) is proper with an earlier living carrier, no division involves that carrier: the actual late marks unmarked/crossed are distinct after the proved cutoff. There is no physical swap of the two receivers.

**Repeated 14/13.** Here 14 lives at \(s\), 13 is raw at \(s\) and \(V_{13}=0\). It is active by its actual zero \(U_{AA}\) (otherwise core), with \(U_{A,13}\ne0\). The literal \(h,r_s\) rank on 13/14 is two: up to orientation its determinant is \(h_{13}\beta_{14}M(s)/\lambda\), by the two zero second advances. It is not a claim about the total \(h\)-pool. Consequently the four labels \(1,u,t,s\) and two independent local reads give rank six on the actual suffix, with prefix line \(h(Y-1)(Y-u)(Y-t)(Y-s)\).

Put \(V_s=V(Y-s)\), \(J=(X-s)L-M\), \(J_2=(X-s)M-2M_1\). The true [cost-six row](#first-backward-new-numerical-zero-host-the-repeated-rows-1413) is \(V_sA^2=\beta J_2+hG+\lambda_a r_a+\lambda_s r_s\). Before any tap conclusion, \(V_s\) stops through12, \(V_sA\) through11 and \(V_sA^2\) through10. Also \(VD=0\) gives the actual \(U_{AA}=(Y-s)U_A-V_sA\).

At \(x=Y_{12}\) the latter first advance is zero. A raw \(s\)-peer is neutral with raw13 by the two zero second advances; a raw \(u\)-peer is offhost neutral. A raw \(t\)-peer is active and gives \(G(t)=0\), so the actual living18 zero gives \(J_2(t)=0\), forcing \(s=3/16\), not proper. A living \(u\)-peer would see \(J(u)=0\), using \(R(u)=R_3(u)=0\); active raw17 gives \(G(u)=0\), so the same proper \(u\)-peer also has \(J_2(u)=0\). No proper clock can annul both \(J,J_2\): \(M^2-2LM_1=-X^4(24X^4-120X^3+225X^2-180X+50)/14400\) and the bracket is nonzero at a proper root modulo five. This also rules out a fresh quiet proper living read; a silent offhost raw is core. Hence \(x\) is fresh active offhost.

Because \(D_{14,13}=0\), the true \(VYD\) stops at 12, where it equals \(s(VD)_{12}=0\). Thus \(V_sD=0\), and \(U_AD=\eta h(Y-1)(Y-u)(Y-t)(Y-s)\). If \(y=Y_{11}=x\), only mixed proper remains and the existing actual zeros of \(V_sA^2\) on 11/12 give \(G(x)=0\) on the raw and \(J_2(x)=0\) on the living, regardless of the 12-to-11 tap. The twelve ordered nonmidpoint proper assignments give nonzero product 80 at 181. Therefore the true \(V_sD_{11}\) earns \(V_{12}A_{12,11}=0\) and \(V_s A\) stops at 10. The above tests excluding old and silent clocks work at 11 as well; it is fresh active offhost. If \(\eta=0\), \(U_AD\) forces \(U_{AA}=U_A=0\) at 12 and \(A_{13,12}=0\) since \(U_{A,13}\ne0\); its actual 11 read gives \(A_{13,11}=0\), hence the same zeros at 11. The unmarked roots \(u,t,x,y\) are impossible. This earns all old raw17 repeated-case scalar inputs, including the allowed tap when 12 is raw.

For the additional old relation at the host, put \(K=G/(X-1)\), \(H=30R_3/(X-1)\), using the true raw15 zeros. On literal raw13 and living14 both \(U_{AA},V_sA^2\) vanish. Eliminating the actual \(r_s\)-read gives
\[
 \beta_i[J_2(s)+(\lambda_s/\lambda)M(s)]
     +h_i[G(s)+(\lambda_s/\lambda)R_3(s)]=0 .
\]
Nonzero \(h_{13}\) and then \(\beta_{14}\) imply \(K(s)=J_2(s)H(s)/(30M(s))\) without any pooled \(H_s\) hypothesis. Hence all the [old raw17 repeated selectors](#first-backward-new-numerical-zero-host-the-repeated-rows-1413) apply unchanged, with the true \(R\)-divisions at distinct actual reads and \(V_{12}=0\) only in its raw branch. The products are \(24/42,\ 12/24,\ 12/12\), with the both-raw nonproper \(7/30\) contradiction independent of residues.

Run [the shared replay](erk12-seventh-phase-six-label-lobatto.py) with **--two-escape-numeric-two-local-length-two-raw17-backward-new** for the old selectors and the new exact \(D_5(3/16)=34475/262144,\ 12/80\) tests. Together with the separately proved physical 17 and living18 hosts this exhausts **raw physical 17** in this actual numerical-zero two-local length-two phase. No exclusion with living17, a different forward flag, or no local lines follows here.

## Numerical-zero two-local length-two: both old tails living

**Scope.** The same original real aligned width-19 numerical-zero **two-local length-two** chart, with actual \(W,L_6\), wholly raw \(F_5\), true 15/16 inlet/right pivots and detection through 9 as above. Physical17 now lives. The true inlet ratios give distinct proper nonmidpoint clocks \(u_0,t_0\) at 17/18 and \(\mu=(2t_0-1)/(2t_0)\ne0\). Literal origin is raw and the sole living zero is 16. Neither a raw sixth space nor an affine head marker is used.

**Other host at either old tail.** The actual old \(R\)-reads at the two living tails are nonzero. At strict 14, the preceding zero-row and core tests exclude old raw peers (the first zero forces quiet \(h\), the second a core axis), repeated lives, and quiet fresh reads. Thus fresh active \(c\) earns \(VD=0\) from the inlet and four labels. At 13 the offhost repeat tests give true \(A_{14,13}=0\) and fresh \(d\). At most one of \(c,d\) is raw (the actual affine root \(q\)), and it may share an *early* proper living label. The living host read \(\rho\ne0\): otherwise the four true unmarked roots \(u_0,t_0,c,d\) would give either three positive proper reciprocals summing to \(-2\) after cancelling the raw root, or four proper reciprocals \(4/3\bmod5\ne0=R'(1)/R(1)-2\bmod5\). The rank-six suffix gives the actual \(VYD=\kappa Z,\ U_AD=0\). At 12 the same zero-second-advance tests permit only new active offhost or an active raw host peer, with nonzero \(Z_{12}\) by the [literal formula](#literal-host-mark-and-same-clock-relay).

If \(\kappa=0\), 12 cannot be that raw peer with \(U_A=0\), and the same log veto applies to the four unmarked roots \(r,c,d,Y_{12}\). In the nonzero cross, an equal offhost pair is mixed proper; the sole late \(r_s\)-read at its living host forces \(P(s)=0\) for the genuine probe zero through 10. Five true \(h\)-moments then see at most five numerical labels and the same supported probe veto applies. At an equal host pair both sites are raw. A zero \(A_*\) would make both second advances zero and give a true raw neutral. The common relay with \(V_{12}/U_{A,12}=\mu/R(s)=2(2s-1)/(s(s-1))\) (the same ratio in either old physical orientation) now gives the cleared equality
\[
 30B(s-1)^2 s(s-1)-(2s-c-d)P_3(s)s(s-1)-2(2s-1)BP_3(s)=0 .
\]
At 239 the 28 both-proper \(c,d\) and 32 one-raw assignments give unit products \(148,195\); complementary \(q=1/2\) is **included** when raw. The affine-root test ensures noncomplementary \(q\) is off proper at this place, so no actual role is pruned by a coincident residue.

Thus the cuts are distinct, the actual \(A_{12,11}=0\) is earned, and both have zero \(U_{AA}\). Offhost marks and raw-offhost roots are unchanged; a crossed raw host mark is the literal \(N(s)\) above. Two raw offhost marks would force \(R(r)=0\), impossible. Use the [old common selector](#one-scalar-selector-for-both-hosts) and actual scalar swap for the original physical-17 host, not a row swap. The only additions are complementary tails with an old raw checkpoint at \(q=1/2\); that proper midpoint must live early, since all late repeats of the old offhost checkpoint were excluded. Hence only pooled-type host plus living mark, raw-offhost plus host mark, or raw-offhost plus actual living mark can remain. The raw-offhost plus host scalar was already checked for complementary pairs. The other two are the very same affine four-row or secant scalar tests, now including the eight missing complementary orders each. Their p113 products are \(95,15\). No new early proper/foreign distinction is assumed for a raw marked clock not among the actual late labels.

**Other host backward-new.** If neither old tail is the host, the same true zeros make 14 fresh active (possibly the affine raw root). If 13 is distinct, the actual \(VD\)-read earns \(A_{14,13}=0\), making it fresh too. Otherwise an offhost repeat would fail the zero-second-advance companion or neutral test. Unless a host occurs at 14 or distinct 13, the actual unmarked quartet gives the same log veto. In the distinct case the actual host read \(\rho\ne0\) by the same four-root veto. The true rank-six suffix earns \(VYD=\kappa Z,\ U_AD=0\) with the cardinal against \(1,u_0,t_0,d\), whether the host receiver is raw or living. An allowed repeat at 12 with zero second advance is genuinely mixed: two raw host reads with the same ratio would give a neutral, and duplicate lives have concentrated. The [literal identity](#literal-host-mark-and-same-clock-relay) makes \(Z_i\ne0,\ U_{A,i}\ne0\) for that peer (the raw-reference case uses the living \(\beta_iL\) at its affine root). If \(\kappa=0\), offhost12 would be a fourth unmarked root; a host12 instead uses \(VD=0\) to kill its tap into the other receiver. At 11 away from the host the true \(U_AD\) gives \(A_{12,11}=0\) and the fourth unmarked root. At 11 on the host the equal relay with \(B_x=0\) kills the tap since \(U_{A,12}\ne0\), making raw11 neutral with the raw member of the host pair, whether it is 12 or the receiver. Thus \(\kappa\ne0\). A possible equal offhost pair is killed by the same five-probe argument: the sole late \(s\)-read of \(r_s\) then forces zero \(r_0\) there, whether this receiver was raw or living. The terminal is silent in these five probes, including when \(s=0\). With distinct taps the actual zero adjacent and literal \(Z\)-test exclude a host11 too. This pays exactly the [old distinct receiver mark](#one-exact-selector-with-the-receiver-mark), including its denominator \(X-s\), in both physical orders.

Only the complementary old **offhost** raw \(d=q=1/2\) was previously omitted. Its required midpoint living read must be early, so neither both-living nor both-raw crosses are possible (the latter gives three distinct roots of the nonzero quadratic \(H\), including \(d\)). The old saturated mixed \((2,3)\) resultant now checks eight more coefficient rows, p181 product \(177\). The complementary *host* raw \(s=q\) mixed tests were already included, and both crossed lives there would make a late midpoint peer, now forbidden by the actual cut.

**Repeated first receiver.** At common \(s=Y_{14}=Y_{13}\) the two strict \(U_{AA}\)-zeros exclude a raw/raw pair by a literal neutral, and the living concentration excludes live/live. Thus the pair is mixed in either order, its raw active. At 13 the first advance is nonzero: it is \(h_{13}(s-1)R(s)\) if raw, or \(\beta_{13}L(s)\) if the raw14 furnished \(R(s)=0\). The literal \(h,r_s\) determinant on the pair is \(h_{\rm raw}\beta_{\rm live}M(s)/\lambda\) up to sign. It yields the exact rank-six suffix without any prior pool condition. The [true next \(V_s A^2\) row](#first-backward-new-numerical-zero-host-the-repeated-rows-1413), \(V_s=V(Y-s)\), has \(\beta J_2+hG+\lambda_a r_a+\lambda_s r_s\); the \(h\)-contribution of \(V_s\) kills \(A^2E_5\) after its two clock marks in \(E_9\). This true row stops at 10 **before** the adjacency test; \(U_{AA}=(Y-s)U_A-V_sA\).

At 12, repeated \(s\) would have zero second advance and give a raw neutral. A raw peer of old living \(u_0\) or \(t_0\) would give \(J(x)=0\) by its true \(U_{AA}=(x-s)U_A\) and the corresponding old living double zero; the true \(V_sA^2\) zeros at the two sites give \(J_2(x)=0\). This is impossible by the already proved proper quartic \(M^2-2LM_1\) modulo five. The same \(J,J_2\) guards a quiet new proper live. Thus 12 is new active offhost. The real equal \(D_{14,13}=0\) gives the true \(V_sD=0\) and \(U_AD=\eta h(Y-1)(Y-u_0)(Y-t_0)(Y-s)\) as above. A mixed equal 11/12 would have \(G(x)=0\) at the raw site and \(J_2(x)=0\) at the live by the **pre-tap** true cost-six zeros. Product \(168\) tests all twenty ordered distinct proper \(s,x\) at 181, including midpoint. Thus \(y\ne x\), and the actual \(V_sD_{11}\) earns only \(V_{12}A_{12,11}=0\). Hence \(V_sA\) stops through 10; the same genuine \(J,J_2\) or local tests exclude old-clock and quiet 11. If \(\eta=0\), the two-tap read at 12 gives \((x-s)^2U_{A,12}=0\). Then \(U_{AA,12}=0\) and \(U_{A,13}\ne0\) give \(A_{13,12}=0\); the actual \(U_AD\)-read at 11 removes its corresponding tap into 13, giving the two zeros at 11. The four unmarked roots \(u_0,t_0,x,y\) are impossible.

The old host scalar relation for \(K=G/(X-1)\), \(H=30R_3/(X-1)\) follows by eliminating the literal \(r_s\)-read between the two zero advances at *both actual* 13/14 members, first using active raw \(h\), then living \(\beta\): \(K(s)=J_2(s)H(s)/(30M(s))\). It holds in either order with no supported pool assumption. The other inherited repeated rows are the genuine \(V_s\)-cut equations: \(V_{12}\ne0\) earns the actual tap zero, \(V_{12}=0\) gives a proper nonmidpoint (the actual \(D_2\)-condition), and does not earn that tap. Thus the existing living17 repeated selectors apply unchanged, including \(s=1/2\) and both mixed orders.

Run [the shared replay](erk12-seventh-phase-six-label-lobatto.py) with **--two-escape-numeric-two-local-length-two-living17**, combining the old coefficient modes with the new \(28/148,32/195;\ 8/95,8/15;\ 8/177,20/168\) checks. Together with the already proved raw17 hosts, these are all second hosts in the stated **numerical-zero two-local length-two** inlet. No exactly-five, sole-local, or no-local assertion is added by this section.


## Coverage of the actual numerical-zero length-two inlet

Keep real strict aligned ordinary order-12 ERK at width 19, the [actual rank-seven sixth bank](#two-clock-escapes-the-exact-sixth-bank-and-its-local-fibres) from the original \(L_2,L_3,L_4\) rooms and the true physical 15/16 inlet with \(a=Y_{15}=Y_{16}=1\). In particular \(v_0\) is clock-local on this pair, \(hv_0=Dv_0=0,\ \beta v_0\ne0\), with the true right pivots and paid inlet moments. The **whole** \(F_5=U+\langle w,Cw\rangle\) is raw, \(\dim U=3,\ CU\subset U,\ C^2w\notin F_5,\ f_6=7\). No wholly raw \(F_6\), measured detection at 6, or four-core calibration is assumed.

There is a local sixth line before any cutoff: a living member \(j\) of 15/16 gives \(e_j^*-e_1^*\), which kills \(E_5+\mathbb RT\) by the equal scalar zero-clock reads, the pure anchor and the later terminal. The sixth-bank calculation puts \(\tau\in V\), so actual signed concentration is available and fixes \(E_5\) pointwise. The original suffix has distinct 17/18 off the inlet and \(\beta_{18}\ne0\). If 16 were raw, the true three \(\beta Y^jAv_0=(\beta v_0)/(j+2)\) moments see at most two proper reflected labels \(u,t\) (repeat the one label if only one is present). Their quadratic mask would give \(3-4(u+t)+6ut=0\), but both labels reduce to 3 at five, giving residue 3. Thus 16 is the sole living zero, literal origin is raw, and anchored raw15 remains \(h\)-active by the actual right-pivot refund.

There are at least five individually active \(h\)-labels, counting numerical labels, not pooled sums. [Exactly five](#exactly-five-active-second-adjoint-labels-a-tight-raw-head-count) is impossible already by the rank-six spread lemma. At six or more active labels there are at most two local lines. The [sole-local case](#numerical-zero-sole-local-inlet-with-the-length-two-three-core) is excluded. With two, the second line's actual host is covered by the [raw17 cutoff and three raw17 host placements](#numerical-zero-two-local-length-two-detected-by-nine-and-raw17-cannot-be-the-other-host) or [both old tails living](#numerical-zero-two-local-length-two-both-old-tails-living), using the independently earned detection through 9. Zero local lines are impossible here by the literal-origin contrast. Thus the stated numerical-zero rank-six-spread **length-two** inlet is excluded. This does not cover a proper nonlocal inlet, another forward flag at six or more active labels, or unrestricted width 19.

## The quadratic terminal marker closes the two guarded mixed receivers

**Scope.** Keep the actual proper 15/16 two-local inlet and the length-two three-core flag \(F_5=U+\langle w,Cw\rangle\), wholly raw. Literal origin lives after concentration. This section retains the measured \(U\)-detection through **6** (not a consequence of the preceding through-nine theorem). It treats exactly the mixed taps at the repeated proper 13/14 checkpoint, and raw11/living12 for the genuinely new final proper host with a nonzero cross. Neither a calibrated fourth read nor projected grade-seven order is used.

Retain the actual weighted cut of the [final host](#proper-two-local-inlet-admission-of-the-other-host-and-exclusion-of-physical-12) or the [proper repeated checkpoint](#proper-two-local-with-living-literal-origin-the-remaining-hosts). The measured ingress includes the five late proper living sites, the six nonzero late \(h r_0\)-pools, the nonzero forward model \(P=P_0\) of the true \(r_0\in E_5\) zero through physical 10, and the paid cubic \(B_3(Y_{10})=0\). The cubic comes from the literal zero read of \(U_A(Y-s)A\) or \(V_sA^2\), respectively. The pure probe is impossible here too: \(w\in F_4\) pays six \(h\)-marks, and its affine coefficient loses at most one of at least seven head pools, leaving six with only five late raw slots. The exact \(B_3\) checks exclude \(Y_{10}=1,a,s\) and common roots with \(P(1-X)\).

**Three actual initial reads.** In the chronological clock-preserving quotient, let \(\epsilon=\pi\mathbf1,\ \omega=\pi w\), and \(B=\pi A\iota\) with zero insertion \(\iota\). For \(j=0,1\), let \(G_j\) be the primitive from zero of \(X^{j+1}(X-x_1)(X-x_2)\), where \(x_1,x_2\) are the first two distinct nonzero seeded clocks. The actual residual is \(\pi[G_j(C)\mathbf1-AG'_j(C)\mathbf1]+\pi Av\), \(v\in U,\ Av\in F_5\). Through the third distinct nonzero seeded read its derivative advances vanish, and the first two value rows have determinant \(x_1^3x_2^3(x_1-x_2)^3/120\) after removing their seeds. These residuals span the two-dimensional quotient \(F_5\). Any earlier seedless read or repeated clock (including zero against the literal origin) therefore pulls back a clock-local \(L_6\) row supported through that read. Neither true local line stops through physical 10 in these cuts: \(r_a\) reads the inlet and \(r_s\) reads the late pair or physical 12. Since six retained nonorigin sites precede physical 11, the first three are truly distinct, nonzero and seeded. At them
\[
   G_j(x_i)=(\omega_i/\epsilon_i)\ell_j(x_i),\qquad
   P(x_i)+(\omega_i/\epsilon_i)A_1(x_i)=0,
\]
with actual affine \(\ell_j,A_1\). A primitive with derivative zero at all three gives the same undivided fit at a fourth read; we use this only in the finite exception below.

**The marker and the early inventory.** The true terminal marker is \(F_0(C)\mathbf1=T/(42b_{19})+u+Q_2(C)w\), \(F_0=XD_5\), \(u\in U,\ \deg Q_2\le2\); its early projected reads give \(\epsilon F_0=\omega Q_2\). If \(Q_2=0\), the first three clocks are proper. The cross-multiplied second divided differences of \(A_1G_j/P\) on that triple give two linear equations on \(A_1\), valid even when a \(P\)-read is zero. The exact determinants are units; thus \(A_1=0\) and three proper values of \(P\) vanish. This contradicts its three nonzero offhost proper values from the true weighted cut.

Otherwise \(h\odot w,h\odot U\in L_6\) at absolute cost \(2+4+5=11\). The \(U\)-pools vanish by clock invariance. The scalar \(h\)-pools cannot all be zero, since the nonzero head pools have the polynomial multipliers of \(h\odot w\) there (the local rows have zero total). At least eleven scalar pools are nonzero by the ten genuine moments. Pooling the actual marker gives \(F_0=Q_2 S\), \(\deg S=4\), with \(Q_2\) a monic product of distinct ordinary roots after head rescaling. The \(h r_0\)-pools are the scalar \(h\)-pools times \(P+A_1S\); exactly six are nonzero, so this polynomial has five distinct roots, none proper. The polynomial part of \(h\odot U\) vanishes by those eleven pools, so the decomposition is pointwise off the hosts. Every early retained offhost raw is \(h\)-active (else its literal axis is core), has seed one and head \(S\). Same-clock offhost raw contrasts belong to \(U\), so their retained labels are distinct. At each proper host the exact local sixth deficit is one and the local quotient has at most a scalar and a head feature. At most one early raw can join the already present late raw and living carriers. Any early host must be a \(Q_2\)-root: otherwise the marker gives seeded head \(S\) at a proper root of \(P+A_1S\), or a seed and head both zero giving an early local row. If both marker roots are proper the offhost literal-zero root is already spent at zero (a raw echo has the forbidden literal-origin contrast), so both hosts occur early. Otherwise precisely one early host \(h\) occurs, and the other marker root is zero.

**One polynomial harness.** Write \(\xi=1-Y_{10}\), a true offhost. If both marker roots are proper put \((P_e,S_e)=(P/X,S/X)\); otherwise put \((P_e,S_e)=(P,S)\). Set \(s_i=S_e(\xi)\ne0,\ p_i=P_e(\xi)\), and
\[
 B=(s_iP_e-p_iS_e)/(X-\xi),\qquad K_r=(S_e(r)B-B(r)S_e)/(X-r).
\]
The other offhost clocks are the roots of the actual pencil \(B+s_i\alpha S_e\), and \(K_r\) deletes its root \(r\). The pencil is cubic with two early hosts and quartic with one. At any proper early host \(h\) used below, \(Z_h=(h-\xi)B+p_iS_e\) gives the same scaled head as at selected offhosts, since \(Z_h(h)=s_iP_e(h)\) and \(A_1(h)\ne0\).

* **Cubic, no host among the first three.** Put \(r=x_3\), and form the genuine \(G_j=J[X^{j+1}K_r]\) without normalizing its quadratic. The first-three fit forces \(G_j/X\in\langle S_e,XS_e,B,XB\rangle\); the two coefficient determinants have degree at most two in \(r\).
* **Cubic, both hosts among the first three.** At their sole offhost \(r\), \(\widehat A(y)=(\xi-y)B(r)-p_i S_e(r)=s_i S_e(r) A_1(y)\). The affine fit scaled by \(s_iS_e(r)\) reads \(s_i G_j(r)/r\) at the offhost and obeys \(P(h)\widehat\ell_j(h)=-\widehat A(h)G_j(h)\) at a host. Its cross-multiplied interpolation equation is identically divisible by both \(r-a_{\rm f}\) and \(r-s_{\rm f}\), using \(\widehat A(r)=-s_iP_e(r)\). The actual factors are nonzero. The quotients have degrees at most two if the hosts are first, and at most three otherwise.
* **Cubic, one host among the first three.** Let \(r\) be the omitted cubic root. The fit is \(G_j/X\in\langle Z_h,XZ_h,(X-h)K_r,X(X-h)K_r\rangle\). After splitting evaluation at \(h\), the remaining three columns span \(B,K_r,S_e\) (using the actual \(A_1(h)S_e(r)\ne0\)). Write \(\Lambda\) for the signed maximal-minor functional of these columns and \(D_h F=(F-F(h))/(X-h)\). Then \(Z_h(h)\Lambda(D_h(G_j/X))-(G_j(h)/h)\Lambda(D_h Z_h)=0\). Here \(\Lambda\) is affine in \(r\) since the quadratic coefficient of \(K_r\) lies in \(\langle B,S_e\rangle\). When \(h\) is third, the two equations have degree at most three. When \(h\) is first or second, the equations are \(L_j(r)x+N_j(r)=0\) with \(x\) a root of \(K_r=q_2X^2+q_1X+q_0\). Use their cross determinant and \(q_2N_j^2-q_1L_jN_j+q_0L_j^2\), of degrees at most \(2,4,4\).

The finite gcd and the true leading forms test both \(r\) charts. The only six surviving residues are finite final-host cases with measured \(h=x_3\). At the fourth site the derivative inputs of \(G_*=G_1-hG_0\) are zero. The fourth clock is \(r\) or the other host \(k\). With \(K_3=(X-h)K_r\), for \(r\) the head is still \(Z_h\) and the hull is \((X-r)K_3\); for \(k\) use hull \((X-k)K_3\) and the actual head surrogate
\[
 W_k=\widehat A(k)K_3(k)Z_h+
       [s_i\widehat A(h)P_e(k)-\widehat A(k)Z_h(k)]K_3 .
\]
The checked \(\widehat A(k)\ne0\) excludes a seedless \(k\) by the true probe. In either case \(G_*/X\) belongs to the span of the head, its \(X\)-multiple and the four-clock hull. A four-column minor excludes each choice.

* **Quartic, no host among the first three.** With omitted root \(r\), the signed maximal-minor functional \(\Lambda\) of \([S,XS,B,XB,K_r]\) is affine in \(r\): the degree-three and degree-two coefficients of \(K_r\) lie in the first four columns. For the first-two quadratic \(\Phi\), the two genuine primitives give coefficient rows \(L_j=(\Lambda(X^{j+k+2})/(j+k+2))_{k=0}^2\) annihilating \(\Phi\). Use the cross product \(\Psi=L_0\times L_1\); all three-column minors of \([\Psi,X\Psi,K_r]\) vanish, also if the cross product is zero. They have degree at most seven and the exact tests eliminate both finite and infinite \(r\).
* **Quartic, one host among the first three.** Let \(\Phi=q_2X^2+q_1X+q_0\) represent the selected offhost pair. The homogeneous pencil determinant \(I=\det[S,B,\Phi,X\Phi,X^2\Phi]\) vanishes. Let \(\Lambda_\Phi\) be the signed maximal-minor functional of \([S,\Phi,X\Phi,X^2\Phi]\). The fit gives \(C_\Phi(G_j)=Z_h(h)\Lambda_\Phi(D_hG_j)-G_j(h)\Lambda_\Phi(D_h Z_h)=0\). If \(h\) is third, use \(G_j=J[X^{j+1}\Phi]\), giving degrees \(3,4,4\) with \(I\). If \(h\) is earlier, those fits are \(L_jx+N_j=0\) with \(x\) the other first clock; use \(I\), their cross determinant, and the two expressions \(q_2N_j^2-q_1L_jN_j+q_0L_j^2\) of degrees \(3,6,7,7\).

For the last chart the homogeneous coefficient ranks in degrees six and eight are 22 of 28 and 33 of 45. The six projective pairs \(\Phi\mid S\) are forced incidental points, supplying six independent evaluations. In the second case they also supply six independent directional derivatives: the three extra forms vanish quadratically there and a nonzero tangent kills the differential of \(I\). Squares of the two other proper-root lines separate these value/tangent functionals. The product of all four lines vanishes doubly at the six points but not at any true offhost \(\Phi\), which avoids all roots of \(S\). Hence a genuine pair would supply a further independent evaluation, contradicting the exact rank bound. This is a projective rank proof, not a lift of an affine or monic-pair residue computation.

**Replay.** The [shared replay](erk12-seventh-phase-six-label-lobatto.py), \(\mathtt{--two-escape-proper-two-head-marker}\), reuses both weighted coefficient constructions. It checks the \(B_3\) ingress and all twelve nonzero-marker cuts in each coefficient fibre: 120 final-host, 120 repeated both-marked, and 162 repeated one-marked residue roles (84 linear and 78 quadratic). The zero-marker determinant products are \(891,664,143\) over \(7200,7200,9720\) ordered tests. Existing selectors and their provider scopes are unchanged. This closes only the two guarded mixed receivers above.

## Exactly five active labels: the critical third clock is impossible

Keep the original proper-pole two-escape five-label phase above, so there are exactly three head labels modulo \(U\) and \(\tau=u+wQ_1(c)\) with \(Q_1\ne0\). Use only the actual \(U\)-quotient and [Hermite gate](ERK12-FOUR-CORE-HERMITE-GATE.md#two-exact-ranks-force-the-gate). The local pullback test and the first-three value basis give distinct seeded first reads \(1,r,s\), and [physical calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md) gives head ratios \(1,k=r^3(6r^2-15r+10)\). Write \(a\ne0\) for the normalization scale, \(G=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2,\ H=JG\). The actual gate gives \(v=\epsilon G-\omega=B\epsilon G'\), \(Cv=B(C\epsilon G'+v)\), and the true sixth pure \(H_*=\epsilon H-Bv\).

Suppose \(s=1/2\). The first three detect the entire projected \(F_6\), and the three-read determinant of \(\omega,C\omega,H_*\) divided by the seeds is \(-5r^3(r-1)(2r-1)L(r)/16\) where \(L=18r^3-39r^2+25r-3\). If \(L=0\), this would give \(H_*=(\alpha+\beta C)\omega\) everywhere. All three first labels then carry a head, since \(G(1/2)=(30r-7)/16\) and \(L(7/30)=352/375\ne0\). The resultant of \(G/X^2,H/X^3\) is \(-200r(108r^4-324r^3+279r^2-18r-5)\); its quartic factor has nonzero quadratic remainder modulo \(L\), which is irreducible modulo 13. Thus \(G,H\) have no common nonzero root in this case. Strictly advancing through the reads now keeps \(v=0\): a new seeded nonhead read would have to kill both \(G,H\), and the only other seeded labels \(0,1,r,s\) kill \(G'\). This contradicts the seeded, head-silent proper living reads, since \(G\) is nonzero at \(1,r,s\). Thus \(L\ne0\), so \(\omega,C\omega,H_*\) are the true sixth pure basis.

Through the fourth read \(v=Bv=0\), as the first three labels kill \(G'\). All sixth pures have seeded scalar reads there, so the local pullback test makes the fourth distinct, nonzero and seeded. Call it \(d\) and the fifth \(e\), in normalized clocks. If \(e\ne d\), the only derivative donor for \(v_5\) is the fourth read; commutation gives \((e-d)v_5=0\). Then the same basis forces \(e\) to be a new distinct seeded clock. All these reads are preterminal. The physical marker there gives \(\epsilon F_0(c)=\omega Q_1(c)\), \(F_0=XD_5\).

* **No head at \(s\).** Then \(r=7/30\), \(G=-X^2(2X-1)^2(6X-7)\), and \(c=a/2\) is proper. A distinct nonhead fourth would give a proper pair in ratio \(7:3\), excluded by product \(38\bmod181\). Thus \(d\) uses the third head, and any distinct \(e\) would be nonhead and give the same forbidden ratio. If \(e=d\), a nonzero \(Q_1(ad)\) would make \(v_5=0\) even with zero fifth seed, producing a forbidden local repeat. Hence \(d_0=ad\) is a proper root of \(Q_1\). With \(a=2c,\ b=7c/15\), its true affine head condition reads \(F_0(b)(a-d_0)-kF_0(a)(b-d_0)=0\), excluded by the product \(97\bmod181\) on the ordered proper pairs.
* **A head at \(s\).** The first three exhaust the heads. Thus \(G(d)=0\) and \(u=ad\) is proper. A repeat \(e=d\) would be headless too and give \(v_5=0\), the same local contradiction. The fifth is therefore distinct, seeded and nonhead, with \(G(e)=0\) and \(w=ae\) proper. Set \(N_t=t(24t^2-45ta+20a^2)\), \(D_t=30a(t-a)^2\); the two cubic roots give \(r=N_u/D_u=N_w/D_w\). Clearing these true nonzero denominators gives
  \[
   C_4(a)=20a^4-45(u+w)a^3+(24u^2+94uw+24w^2)a^2-48uw(u+w)a+24u^2w^2=0 .
  \]
  The marker ratios at \(1,r,1/2\) must be affine. Writing \(\gamma=30r-7\), this gives
  \[
    (2r-1)k\gamma F_0(a)-\gamma F_0(ra)+32(1-r)kF_0(a/2)=0 .
  \]
  Divide exactly by \(ar(r-1)(2r-1)\), nonzero on the retained reads, to obtain the integer polynomial \(M(r,a)\). At 181 the physical proper roots are distinct, nonzero and integral. The leader \(20\) makes \(a\) integral, while \(C_4(0)=24u^2w^2\) and \(C_4(u)=-u^3(u-w)\) are units, making \(D_u(a)\) a unit. Substitute \(r=N_u/D_u\) into \(M\) in the modular quartic quotient. The ten resultants are units, with product \(168\bmod181\).

Run [the exact checks](erk12-seventh-phase-six-label-lobatto.py) with `python3 -B erk12-seventh-phase-six-label-lobatto.py --two-escape-five-critical`. The previous default tests are unchanged. This rules out the critical third in the **proper exact-five two-escape branch** using only genuine sixth profiles; the first-living-zero noncritical case is treated next.

## Exactly five active labels: the first living zero cannot follow a raw literal origin

Keep the proper exact-five two-escape phase above. Suppose literal origin is raw and numerical zero is the first living clock after the following actual concentration. On each same-clock living class the \(E_5\) reads agree. Replace its latest living coordinate by the signed weighted average over that class (its pool is nonzero), and let \(M\) be the resulting invertible lower triangular map. Taking \((MAM^{-1},bM^{-1})\) concentrates the weights and preserves actual order twelve: at most one factor in a rooted product of total grade at most eleven can vary on the class, since each varying factor costs at least six, so every actual stage profile of that grade transforms by \(M\). The map commutes with the clock and fixes the raw core/head and literal terminal. The zero fibre already contains literal origin, so it has at most one living zero by the one local sixth line, and the operation moves no proper living site earlier. There are now seven distinct singleton living Lobatto labels and \(g=11,r=4\). Thus \(F_6\cap\mathcal R=F_5+CF_5\) has rank six. Moreover a true sixth pure vanishing at one living site vanishes at all: its six paid \(bC^j\) moments for \(0\le j\le5\) separate any six remaining distinct living clocks.

**The first five comparison reads.** Use the same true calibrated quotient, \(G,H=JG\), \(v=\epsilon G-\omega=B\epsilon G'\), and \(H_*=\epsilon H-Bv\) as in the critical proof. Denote the first four retained clocks by \(1,r,s,d\) in units of the first physical clock \(a\), and put \(b=ar,\ k=r^3(6r^2-15r+10)\). In the noncritical case the actual \(Cv\) equation gives \(B_{4,3}=0\) if \(d\ne s\). The same Hermite basis and local test then make the fourth distinct, nonzero and seeded. If both \(s,d\) were headless they would be distinct proper \(D_5\)-roots in physical units by the marker, and both kill \(G\). The true secant \(k(s-1)(d-1)+r^2(s-r)(d-r)=0\) and the split-place check below exclude this. Thus there is one proper nonhead \(t\) among them and a third head \(y_0\). The same check with the three-head affine marker excludes \(H(t/a)=0\). So \(H_*\notin\pi(F_5+CF_5)\), by its \(t\)-read. Also \(d\ne1/2\) by the already-proved critical case after exchanging the third and fourth comparison positions: \(B_{4,3}=0\) keeps the simultaneous permuted comparison strict and its actual profiles unchanged except for their indices.

If \(d=s\), the fourth tap is nonzero by the local test even with zero seed, and the repeated Hermite residue from the zero-head proof gives
\[
 E(r,s)=18r^3(s-1)^2+r^2(-12s^3-15s^2+65s-37)
             +r(24s^3-25s^2-21s+20)-12s^3+23s^2-10s=0 .
\]
Here \(G(s)\ne0\). In fact \(G(s)=0\) would give \(r=s(24s^2-45s+20)/(30(s-1)^2)\); the cleared residue then has nonzero factors times \(192q^4+\tfrac52(q+1/2)^2+1235/1024\), \(q=s-15/16\). All three head clocks are now exposed. The repeated clock \(t=as\) is a proper zero of \(Q_1\): otherwise the marker fixes the fourth head ratio, making \(v_4=0\), whereas \(B_{4,3}\epsilon_3G'(s)\ne0\). Its true affine marker gives \(J_t(b)=kJ_t(a)\), where \(J_t(X)=XD_5(X)/(X-t)\). If \(H(s)=0\) then \(r=s(4s^2-9s+5)/(6s^2-15s+10)\), and its residue factors as \(s^2(s-2)(4s-5)(s^2-5s+5)(3s^2-7s+5)\) after clearing the positive denominator cubed. Reject \(s=0\), \(s=5/4\) (gives \(r=0\)), and the nonreal quadratic roots. The same split-place marker below rejects the remaining \(s\). Comparing \(H_*\) on the third/fourth pair therefore shows \(H_*\notin\pi(F_5+CF_5)\): a representative \(\omega(\alpha+\gamma C)\) would have coefficient \(\alpha+\gamma s=0\) by the nonzero fourth contrast, contradicting \(H(s)\ne0\).

Consequently \(\omega,C\omega,H_*\) is the genuine sixth pure basis in either case. A first living zero cannot be fifth. In the distinct case its \(H_*\)-read would be zero by strictness. In the repeated case \((e-s)v_5=B_{5,4}v_4\) at the fifth clock \(e\), so \(e=v_5=0\) likewise gives a zero \(H_*\)-read. Either would force \(H_*\) wholly raw by the one-site sixth trace test, contrary to the basis.

**Physical 11/12.** The actual pivots \(2,3,4,6\) make the sixth retained site 11. At the late end write \(p=Y_{15}=Y_{16},u_*=Y_{17},t_*=Y_{18}\). The original inlet column \(v_0\) satisfies \(\beta Y^jAv_0=(\beta v_0)p^{j+1}/(j+2)\) for \(0\le j\le2\): the three weighted corrections lie in \(L_{j+2}=hP_j\) and kill \(v_0\). Physical 18 lives. If 17 were raw the quadratic mark omitting the other two clocks would give \(2t_*-p=0\), and after ruling that out, if 16 were raw the other quadratic gives \(3p^2-4p(u_*+t_*)+6u_*t_*=0\). The proper reflected roots reduce to 3 over five; at most one possible living reflected root here is 1. The residues are respectively 3 or 4, and 4 or 2. Thus 16–18 live, 15 is raw, and the first living zero must be physical 11 or 12 by counting the six later lives.

For the actual reverse cut, \(h_i(Av_0)_i\) on 16–18 is a nonzero three-point barycentric row by \(hAv_0=hYAv_0=0\). Interpolating the displayed weighted moments then gives \(\beta_{17}/h_{17}=K(2t_*-p)\), \(\beta_{18}/h_{18}=K(2u_*-p)\) with a common nonzero \(K\). Thus \(V=(Y-p)[\beta(Y-p/2)+\mu h]\) vanishes on 15–19 for \(\mu=-K(2u_*-p)(2t_*-p)/2\). Its actual primitive is \(U_A:=VA=\beta Y(Y-p)^2/4+hP_2(Y)\) for some quadratic correction; this follows from its cost-four density. Also \(VD\in W=hP_3+\mathbb Rs_0\) for \(D=AY-YA-A^2\), since \(D:E_6\to F_8\) has zero model and \(V\) costs three. Testing \(v_0\) removes the \(s_0\) coefficient.

If both 13 and 14 live, they are distinct proper sites not at \(p,u_*,t_*\). The cutoff \(U_{A,14}=0\) makes \(h_{14}\ne0\); then \(VD=0\) because it vanishes on the four active labels at 14,16–18. At 13 the only possible later \(V\)-read is 14, and \((U_A A)_{13}=0\); hence \(0=(VD)_{13}=(Y_{13}-Y_{14})U_{A,13}\) and \(h_{13}\ne0\). Including the nonzero local literal-origin/living-zero contrast makes **six** active labels. If the first living zero were 12, both 13/14 would have to live. Hence zero is 11, exactly one of 13/14 lives, and **12 is the first proper living site**, at forward clock \(z\). Nothing here says its \(h\)-read vanishes or that an earlier raw 13 cannot repeat living 14.

**One grade-five probe.** Construct \(r_0\in E_5\) of scalar model \(P\), zero through physical 11, by inserting zeros at the four pivots into the projected columns below. Insertion changes the original lift only by \(U\). Physical 11 is zero and all probes have \(P(0)=0\). Strictness gives \((Ar_0)_{11}=(Ar_0)_{12}=0\). The true sixth pure difference between \(Ar_0\) and its scalar primitive vanishes at living 11, hence everywhere living. Thus **\(JP(z)=0\)** (or \(JP(z/t)=0\) if the probe uses units of \(t\)).

* Repeated fourth: at sixth living zero \(v_6=0\), but \((Bv)_6\ne0\) by the sixth trace on \(H_*\). The actual gate gives \((f-s)v_6=(Bv)_6+(e-s)B_{6,5}\epsilon_5G'(e)\), so the fifth is a new seeded proper nonhead \(u\ne t\) (the other two head clocks kill \(G'\)). Use \(P=X(X-a)(X-b)(X-t)(X-u)\). The test is \(bD_0=N\), where \(N=I_2-aI_1,\ D_0=I_1-aI_0,\ I_j=60z^{-2}\int_0^z X^{j+1}(X-t)(X-u)\,dX\). Substitute \(N=bD_0\) homogeneously in \(a^3 E(r,t/a)\) and \(J_t(b)-kJ_t(a)\), using only the exact nonzero factor \(a\) in the first projection. This gives a degree-at-most-seven polynomial and the homogeneous marker, both still zero if \(D_0=0\).
* Distinct fourth: \(v_5\ne0\). Otherwise the sixth basis reads seeded scalars through five, forcing a fresh seeded nonzero fifth. The \(v,Cv\) equations kill both fifth taps from \(s,d\), since \(G'(s),G'(d)\ne0\). The true Hermite representative \(\mathcal T(P')=C\omega\), \(P\in X^2P_4,\ P'(1)=P'(r)=0\), then fits \(XG\) at five distinct nonzero clocks and to double order at zero, hence equals \(XG\), contrary to its derivative at 1. Thus the fifth is either a new seeded proper nonhead \(u\ne t\), or a repeat at a proper head \(u\in\{a,b,y_0\}\) with \(Q_1(u)=0\), even if the fifth seed is zero.

  Use units of \(t\): \(v_*=a/t,\ B_*=b/t,\ S_*=y_0/t,\ U_*=u/t,\ Z=z/t\). From \(G(t/a)=0\) and the true secant, \(B_*=B_n/B_d,\ S_*=S_n/S_d\) as in the replay. Explicitly \(B_d=30(v_*-1)^2,\ B_n=20v_*^2-45v_*+24\); putting \(L=B_*(6B_*^2-15v_*B_*+10v_*^2)/v_*^3\) gives \(S_*=[v_*L(1-v_*)+B_*(1-B_*)]/[L(1-v_*)+(1-B_*)]\), with nonzero denominator by distinctness. Put \(g=B_dv_*^5G(X/v_*)\) and \(q=X(X-v_*)(B_dX-B_n)(X-1)(S_dX-S_n)\). For a new fifth take \(P=(g-g(U_*)q/q(U_*))/B_d\) and subtract the genuine head \(v_*^5w\) before insertion: the seeded first-four reads and the fifth zero head match exactly. Thus \((Jg)(Z)q(U_*)-g(U_*)(Jq)(Z)=0\), of degree at most fourteen. For a repeated fifth use \(P=q\); then \(Jq(Z)=0\) and one of the degree-at-most \(1,2,7\) head-clock projections \(v_*-U_*, B_n-U_*B_d,S_n-U_*S_d\) is zero.

  The shared marker is collinearity of the three actual \(F_0/G\) head reads at \(a,b,y_0\), \(F_0=XD_5\). With \(y=y_0/a\), its numerator is
  \[
  (r-y)kG(y)F_0(a)+(y-1)G(y)F_0(ar)+(1-r)kF_0(ay).
  \]
  The replay divides by the nonzero \(ar(r-1)y(y-1)(y-r)\), clears the secant substitution, and removes only an exact factor \(180v_*^4(v_*-1)(10v_*^2-15v_*+6)(15v_*^2-30v_*+16)B_n\), nonzero by distinctness, positivity and \(b\ne0\).

**Exact closing tests.** Run [the shared replay](erk12-seventh-phase-six-label-lobatto.py) with `--two-escape-five-first-living-zero`. The five proper roots split distinctly and nonzero over \(1277\). For the early two-nonhead guard the degree-seven clock projection \(S_n-(u/t)S_d\) has gcd one with \(g(u/t)\) in all twenty distinct roles. For the distinct \(H\)-guard, \(Jg(1)\) retains degree four and is coprime to the affine marker; for the repeated \(H\)-guard the degree-three remaining factor \((2v_*-1)(5v_*^2-5v_*+1)\) is coprime to the repeated marker, using \(b/t=(4-9v_*+5v_*^2)/(6-15v_*+10v_*^2)\). For the final probe, the respective degree-seven and degree-fourteen projections and homogeneous markers are coprime in all \(100\) ordered roles \(t,u,z\) with only \(t\ne u\) (products \(371,73\)). In the repeated-fifth case all \(300\) degree-\(1,2,7\) head-clock roles have three-polynomial gcd one. The early determinant/resultant products are \(60,1084,462\). The degree assertions are at the characteristic-zero upper bounds, so their unit leaders make the unknown clock integral at an extended place before reducing any cleared equation. Equal \(z=t,u\) are included and no denominator is divided after reduction. This excludes only the stated proper exact-five first-living-zero chart.


## Exactly five active labels: the concentrated literal living origin is impossible

Keep the same real proper exact-five two-escape phase, now with literal 1 **still living after signed concentration**. There are seven singleton living Lobatto nodes, including zero at 1 and unit at 19. The ledger gives \(g=12,r=5\), so \(F_6\) is wholly raw. Once the three nonzero head labels have been read, each further retained raw site is an individually active \(h\)-read at a label that has not yet spent its one raw \(h\)-slot. Indeed an off-head quotient has just its one \(h\) direction; at a head, the earlier nonzero head and the later raw exhaust the two raw coordinates and \(h_xw^x=0\) forces a nonzero later \(h\)-read. This counts retained raw coordinates, not living/raw clock coincidences. The four \(U\)-pivots are 2,3,4,6.

**The proper living landing is 11, 12 or 13.** The first four retained reads are raw: the head reads are raw, the distinct proper nonhead \(t\) has nonzero \(H_*\)-read by the earlier \(H(t/a)\) guard, and a repeated fourth at \(t\), if living, would read \(H(t/a)\ne0\) as well. A fifth proper living \(u\) would give \(H(u/a)=0\) in the distinct case. The same degree-four \(Jg(u/t)\) and distinct marker exclude all 25 roles including \(u=t\). In the repeated case the true fifth equation instead gives \(H(u/a)=(u/a-t/a)G(u/a)\). The equal case contradicts \(H(t/a)\ne0\). For \(u\ne t\) this gives \(bD_1=N\), where
\[
 N=(20tu-15u^2)a^2+(-45tu^2+36u^3)a+24tu^3-20u^4,\qquad
 D_1=(30t-20u)a^2+(-60tu+45u^2)a+30tu^2-24u^3 .
\]
The same homogeneous repeated residue and marker exclude all 20 proper distinct roles, with degree ten and no division by \(D_1\). Thus the first five post-origin reads at 5,7,8,9,10 are raw. The inlet mod-five argument above again puts living stages at 16–18 and raw at 15. Two other proper living sites must occur before 15, so the first lies in 11–13.

**Reuse the actual probe.** Use exactly the preceding probes \(r_0\in E_5\), now zero through **10**. In the repeated fourth case, both raw copies at \(t\) have already spent its head and \(h\)-slots. At \(a,b\) the nonzero \(Q_1\) fixes the fifth ratio, so a repeat would give \(v_5=B_{5,4}v_4=0\) and a forbidden local contrast on the seeded sixth basis; a new zero seed or zero clock is likewise forbidden. Thus the fifth is a new proper nonhead, as required for the repeated probe. In the distinct case the earlier \(v_5\ne0\) test gives the same new or repeated proper fifth. In every case \(P\) kills two distinct proper forward clocks \(t,u\) and each has already spent its active raw slot. Physical 15 spends the third slot at forward \(1-p\), \(p=Y_{15}\). On any living site \(Ar_0\) reads the scalar primitive exactly, since \(F_6\) is wholly raw. Its value cannot vanish at a proper fixed clock by the preceding p1277 probe test, so strictness excludes landing 11 and forces \(A_{12,11}r_{0,11}\ne0\) if the landing is 12.

**One shared moment for the two remaining landings.** Use the actual weighted comparison above, with \(V\) zero above 14, \(U_A=VA=\beta L+h(Y-p)R_1(Y)\), \(L(y)=y(y-p)^2/4\); the active raw pole forces the factor \(Y-p\). Its next true density is \(\beta M_p\), \(M_p(y)=y^2(6y^2-15py+10p^2)/120\). Both \(VYD\) and \((VA)D\) kill \(E_5\) by the actual zero-model step \(D:E_5\to F_7\) and the paid \(4+7=11\) pair.

If the first proper living stage is **13**, both checkpoints 13/14 live. As previously, \(VD=0\) and \(U_A\) stops at 12. Both 11 and 12 are raw at distinct spent slots, so the genuine adjacent read gives
\[
 0=(U_A D)r_0=(Y_{11}-Y_{12})U_{A,12}A_{12,11}r_{0,11}
              =(Y_{11}-Y_{12})(U_AA)r_0.
\]
Thus the unmarked \(U_AA\)-moment is zero; no nonzero tap at these two raw sites is assumed.

If the first proper living stage is **12**, exactly one of 13/14 is raw. It cannot be at the pole, whose remaining raw slot is at 15. The affine \(R_1\) has no proper-root zero: its tail zeros give \(4(y-p/2)R_1(y)-\mu y(y-p)=\delta(y-Y_{17})(y-Y_{18})\ne0\), and evaluation at \(0,p\) yields \(R_1(y)/R_1(p)=((1+m)y-p)/(pm)\), \(m=(1-p/Y_{17})(1-p/Y_{18})\). All three tail clocks are proper. The quartic factor of \(D_5\), translated by 3, becomes \(66X^4+660X^3+2460X^2+4050X+2485\). At \(X=\pi x,\ \pi^4=5\), division by 5 gives squarefree reduction \(x^4+2\); the normalized central root \(1/2\) reduces to zero. Thus distinct proper roots differ with valuation \(1/4\), and \(v_5(m)=1/2\) rules out \(1-p/y=-m\) at every proper \(y\).

If raw 14, or raw 13 with a different clock from living 14, the reverse cut first gives \(VD=0\) and \(U_A=0\) at the raw and living checkpoints: for raw 14 use \(U_{A,14}=0\) and its new offproper \(R_1\)-root to get the fourth active clock; for raw 13 use the active living 14 and then distinctness in \((VD)_{13}\). The five active labels are then the three tail labels, the offproper raw checkpoint and the proper living one. Living 12's whole label is quiet, so \(U_{A,12}\ne0\) and its clock differs from active raw 11. The same adjacent identity contradicts \(A_{12,11}r_{0,11}\ne0\).

It remains that raw 13 and living 14 share a proper reflected clock \(x\); put \(e=Y_{11}\). If \(e=Y_{12}\), the mark \(Y-e\) kills both sites directly. If \(e\ne Y_{12}\), \(VD=0\) and the lone strictly later \(V\)-clock \(x\) make \(VYD\) stop at 11. On \(r_0\) this gives \((VYD)_{11}=0\); subtracting \(x(VD)_{11}=0\) gives \((Y_{12}-x)V_{12}(e-Y_{12})A_{12,11}=0\). So \(V_{12}=0\) and its nonzero proper scalar part forces \(h_{12}\ne0\). In either case \(e\) is proper: in the equal case it is the clock of living 12; in the different case all five active labels are proper. The five spent raw slots are at the distinct forward clocks \(t,u,1-e,1-x,1-p\). In the different-clock case the active living 12 must have forward clock \(t\) or \(u\), since the other three active labels are either \(1-e\) (already split off) or distinct living clocks. Its scalar probe value is zero. Hence in **both** cases \((Y-e)r_0\) is zero through 12. Since \(U_AA\) stops there, its marked moment is zero.

The paid equation in both landings is \(\int_0^1 yM_p(y)Q(y)\widetilde P(1-y)\,dy=0\), where \(\widetilde P\) is the physical scalar model, with \(Q=1\) at 13 and \(Q=y-e\) at 12. Reuse the same three homogeneous probes, replacing primitive evaluation by this linear functional. The repeated fourth again has \(bD_0=N\) from integrating \(X(X-t)(X-u)(X-a)(X-b)\); the other two use the same cleared \(g,q\) and affine marker. At 1277 there are 60 unmarked ordered roles with \(t,u,1-p\) distinct, and 120 marked roles with \(1-e\) also distinct. The degree-seven, degree-fourteen, and \(1,2,7\) leading coefficients remain units, and every relevant polynomial gcd is one. The [shared mode](erk12-seventh-phase-six-label-lobatto.py) `--two-escape-five-living-origin` also replays the proper-fifth and stage-11 guards. This excludes the stated concentrated literal-living-origin chart; the remaining raw-origin chronology is treated next.


## Exactly five active labels: the remaining raw-origin order is impossible

Keep the same proper exact-five phase after actual signed concentration. Suppose literal 1 is raw and a proper living site occurs before the unique living zero. There are seven singleton living sites, \(g=11,r=4\). The true sixth-pure living trace is the line of the shifted Legendre polynomial \(\mathcal L_6(c)\): the six paid \(bC^j\) moments, \(0\le j\le5\), have rank six on seven distinct nodes and annihilate \(\mathcal L_6(c)\) by scalar quadrature. Also \(\mathcal L_6(0)=1\).

**The same probe works without a raw sixth space.** All three heads appear by the fourth retained read, none at zero. The numerical-zero \(h\)-line is the literal-origin/living-zero contrast, so neither a head nor an active anchored raw slot occurs there. Use the same grade-five probe \(r_0\) and zero insertion through 10 as in the living-origin argument. For the repeated fourth, the only new fifth possibility to check is another \(t\) if one of the two earlier \(t\)-sites lives. Then \((e-s)v_5=B_{5,4}v_4=0\) makes \(H_*\) seeded on the three retained same-clock reads. On that fibre the entire genuine \(E_6\) basis sees only the two features \(\epsilon,\omega\), giving a forbidden local annihilator. The other repeated-fifth, seed and new-nonhead checks are the same. Thus \(P\) still kills distinct proper \(t,u\). At each of those labels without an early living read the first five have already spent its one active raw slot; a living one instead cannot repeat any later living clock. Every later retained raw is \(h\)-active in a different remaining slot.

Write \(P_{\rm phys}\) for the true scalar model of \(r_0\). If \(Ar_0\) vanishes at two preterminal living clocks \(z,w\), the true sixth-pure trace gives
\[
  \mathcal L_6(w)JP_{\rm phys}(z)-\mathcal L_6(z)JP_{\rm phys}(w)=0 .
\]
If either is zero this is the old proper primitive veto. For two proper clocks the same encoder replaces primitive evaluation by this two-point functional. At 1277 its degrees \(7,14,1,2,7\) are preserved and every gcd is one in the \(200,200,600\) respective ordered-\((t,u)\)/unordered-\(\{z,w\}\) roles, including overlaps. Thus \(Ar_0\) can vanish at **at most one preterminal living site**. It is strictly zero through 11, so there is at most one living site through 11, which must be proper if present. Proper 15/16 inlet still puts 16–18 living (allowing either 17 or 18 to be numeric zero) by the same three mod-five tests, and raw 15 spends the forward \(1-p\) slot. Thus three lives lie before 15, at least two among 12–14. Also \(1-p\ne t,u\), by the spent slots or distinctness of living clocks.

**Cutoff and one moment.** Use the original \(V,U_A,VD\in hP_3\) and the paid \(VYD,(VA)D\) as above; these kill \(E_5\) in the relevant pairings even though \(F_6\) is not wholly raw. Write \(e=Y_{11},z=Y_{12}\). If both 13 and 14 live, the same reverse cut gives five active labels at 13,14,16–18, \(VD=0\) and \(U_A\) stopping at 12. For \(e\ne z\), \((U_A D)r_0=(e-z)(U_AA)r_0=0\) gives the unmarked moment. For \(e=z\), the only possibility is living 11/raw 12: distinct raw slots forbid raw/raw, living clocks are distinct, and living 12 would have a quiet label distinct from all five active living labels. Thus \(1-e\) is proper and distinct from \(t,u,1-p\) (the first five were all raw and their \(t,u\)-slots are spent). Here \((Y-e)r_0\) is zero through 11 and \(U_AA\) stops at 11, giving the marked moment.

Otherwise 12 and exactly one of 13/14 live, with one earlier proper living site through 11. The raw checkpoint cannot repeat the pole slot spent at 15, nor be numeric zero. We use the same affine \(R_1\) test, now allowing one late reflected clock \(u_*=Y_{17}\) or \(t_*=Y_{18}\) to be 1. The quadratic \(4(y-p/2)R_1(y)-\mu y(y-p)=\delta(y-u_*)(y-t_*)\) is nonzero by its value at \(p/2\) (the half guards mod five still hold); at 0 and \(p\) it gives \(R_1(0)/R_1(p)=-u_*t_*/((u_*-p)(t_*-p))\). A proper-root zero would therefore give \((y-p)u_*t_*+y(u_*-p)(t_*-p)=0\). At a proper tail read the zero \(U_A\) already forbids this; at other distinct proper clocks the p113 check has \(120+120\) roles, with neither or one late reflected 1, products \(4,2\).

If raw 14, or raw 13 distinct from living 14, the preceding reverse proof gives \(VD=0\), a new offproper active raw \(R_1\)-root, and a zero \(U_A\) at the other (living) checkpoint. The five active labels are the tail, the offproper raw label and the living checkpoint. Living 12 differs from all of them, and either raw 11 is active or living 11 is distinct, so \(e\ne z\). Again the adjacent identity gives the unmarked moment.

It remains that raw 13 precedes living 14 at their shared proper reflected clock \(x\). Then \(U_AA\) stops at 12. The following alternatives make \((Y-e)r_0\) zero through 12 with \(1-e\) proper and distinct from \(t,u,1-p\).

* If \(e=z\), the mark kills both rows directly. Site 11 is raw; its active slot is proper (late raw zero is forbidden), distinct from any already spent early slot and from any early living \(t,u\) by distinct living clocks.
* If \(z=1\) (numerical zero at 12), the probe already has zero scalar/actual read there. The five active labels are zero and the four proper sites 14,16–18. If 11 is raw, its proper slot differs from any spent early slot, and any early living \(t,u\) is quiet. If 11 lives, \(1-e=t\) or \(u\) would give \(r_{0,11}=0\), and hence a second forbidden zero read of \(Ar_0\) at living 12. Thus the mark again uses a distinct proper slot.
* Otherwise \(e\ne z\) and \(z\) is proper. Zero lies at 17 or 18. Living 14 gives \(VD=0\) and, since \(x\) is the sole later \(V\)-clock at 12, \(VYD\) stops at 11. Thus
  \[
  0=(VYD)r_0=(z-x)V_{12}(e-z)A_{12,11}r_{0,11}.
  \]
  The adjacent advance is nonzero since a zero \(Ar_0\)-read here and the earlier proper living read would violate the trace veto. Thus \(V_{12}=0\) and its proper scalar part forces \(h_{12}\ne0\). The four proper active labels are now the living ones at \(p,x,z\) and the sole proper late 17/18. If 11 lives, \(t,u,1-x,1-p\) exhaust their active raw slots, so \(1-z=t\) or \(u\). The same nonzero adjacent advance precludes \(1-e=t,u\). If 11 is raw, the earlier proper living site was through 10 and at one of \(t,u\), a quiet label. The other early slot and \(1-e,1-x,1-p\) exhaust the four active proper slots. Thus \(1-z\) is that other early label (since \(e\ne z\)), and \(1-e\) is a distinct proper slot. In each case \(P_{\rm phys}(1-z)=0\) as required.

Thus the repeat case pays the marked moment as well. For both choices the actual equation is \(\int y M_p(y) Q(y)P_{\rm phys}(1-y)\,dy=0\), \(Q=1\) or \(y-e\). Its 60 or 120 role lists are the same as before. The [shared replay](erk12-seventh-phase-six-label-lobatto.py) `--two-escape-five-raw-before-zero` verifies the new two-proper and affine guards and reuses those moment checks unchanged.

**Exact-five coverage.** The inlet cannot have \(Y=0\); the tight-ledger argument above excludes numerical zero (reflected \(Y=1\)). At a proper pole, after signed concentration literal origin either lives, or is raw with numerical zero first, or is raw with a proper living stage before numerical zero. The three preceding proofs exclude those alternatives. Thus the stated actual aligned two-escape wholly raw fifth-space phase requires \(n_h\ge6\), with no exclusion here of the six-or-more-label phase or arbitrary aligned width 19. The unrestricted real stage interval remains 19–20.


## Causal stationary-accessory refund in the true seventh-rank-sixteen chart

**Scope.** Original real strict width nineteen, ordinary order twelve, aligned \(bA=b(I-C),\ h=2b(I-C)A-b(I-C)^2\), true \(\dim E_7=16\),
\[
 L_4=hP_2(C)=\operatorname{Ann}E_7,\qquad
 L_5=W=hP_3(C)\oplus\mathbb R\sigma=\operatorname{Ann}E_6,
\]
with a genuine late \(\sigma\) supported at one numerical clock and at least five active \(h\)-labels (the genuine late nonunit localized chart has at least six). Let \(p\) be its last physical support. No \(E_7\)-insertion along \(\sigma\) is assumed.

**Rank constraint.** The \(p\)-th column of the paired row bank
\[
                         \begin{bmatrix}bP_4(C)\\ hP_2(C)\end{bmatrix}
\]
is independent of its strictly later columns. In particular \((b_p,h_p)\) cannot lie in the span of later pairs \((b_i,h_i)\) at its own clock. For a raw \(p\), three later \(h\)-active raw labels are impossible, as is a later \(h\)-active raw at the pole. The simultaneous raw/h-silent case is excluded as well.

Indeed a dependence gives a column \(v\) supported from \(p\) onward with \(v_p\ne0,\ hP_2(C)v=0,\ bP_4(C)v=0\). It is genuine \(E_7\) by the exact fourth annihilator; its degree-seven scalar model has zero literal-origin read and all five ordinary moments zero. The terminal-alias saturation makes this model a true alias, so \(v\in F_7\). Normalize \(\sigma v=1\). Define the actual correction
\[
                              A'=A-v(\sigma A).
\]
It is strict: \(\sigma A\) is supported strictly before \(p\). Since \(\sigma A E_5=0\), original advances of inputs through grade five are unchanged, and later advances change only by a genuine pure grade-seven vector. Extending and multiplying profiles inductively therefore gives the same true original grades and scalar models through order twelve for \(A'\), with original output \(b\). No commutation of a reconstruction with products is needed. The clocks are fixed, alignment is unchanged, and so are all primitive seeds through grade five, because \(b(I-C)^jv=0\) for \(j\le4\). Right advances of any original row in \(L_4\) are unchanged because \(L_4v=0\). Thus the genuine backward rooms through grade five are unchanged.

Now \(\sigma A'=0\) exactly. Delete \(p\) by its actual same-clock reconstruction \(S\pi=I-e_p\sigma/\sigma_p\). For every row \(R\) one has \((RS)(\pi A'S)=(RA')S\), so **all tested backward words**, not just the currently paid marks, restrict exactly. For the genuine first Beta row \(\beta=b(I-C)\), its retained \(h\)-row is \(hS\) and the true zero-density word differences through costs one to four lie in \((hS)P_{d-1}\): the original lower rooms are the consecutive marks of \(h\), and in the last room \(S\) kills \(\sigma\). The three required weighted scalar sums are unchanged, and \(\beta S\) vanishes on all unit peers. The offpole \(h\)-reads are unchanged, leaving at least four active numerical labels. The existing four-cost weighted minimum-band obstruction gives a contradiction. This proves the rank constraint independently of any forward comparison at grade seven.

**Late-cut consequence.** In the one-spill forward chart, actual \(E_6\) on the first fourteen positions has rank thirteen, with only the terminal axis as prefix kernel. Thus a raw \(L_4\)-silent stage at 15–18 is also ruled out by the literal pure-axis deletion guard (there can be no independent sixth read at those indices). In the localized scope, any remaining \(h\)-silent position at 15–18 must be on the pole, since otherwise it is a literal \(E_6\) axis by \(W\) and violates the late-fibre test. It must live. In the nonunit-pole case, position 17 cannot be such a quiet receiver: its true reflected degree-three primitive would rely on only the two later clocks, one terminal, whereas the normalized polynomial \(X(X-t)^2\) vanishes on those donors and has positive integral. Hence in the nonunit-pole case only 15 or 16 can be quiet in that tail. These are new restrictions, not exhaustion of the rank-sixteen chart.


## Exact physical tail of the late localized phase

Use the preceding stationary-perturbation result with the known nonunit active localized pole, the real one-spill forward prefix/late-fibre restrictions, and \(\beta_{18}=b_{18}y_{18}\ne0\). Write \(y_i=1-c_i\) for the reflected clock. The pair exclusions use clock-local contrasts that have zero ordinary weight and zero image under \(A\).

**Result.** The physical rows 16,17,18 are \(h\)-active at distinct reflected clocks. Row 15 is either \(h\)-active at a fourth distinct clock, or it shares the nonunit pole clock of 16; in the latter case the tap \(A_{16,15}\ne0\), at least one of the pair lives, and their literal \(h\)-neutral column \(v\) below has \(\beta v\ne0\) and \((AY-YA-A^2)v=0\). In particular a latest pole at 16 or 17 has no later same-clock nonterminal peer. This is a rank-sixteen phase restriction on original physical coordinates, not a folded reverse comparison.

### Last three distinct

**Inert contrast test.** If a clock-local column \(v\) has \(Av=0\) and \(bv=0\), it kills every true backward seed: \(bY^{j-1}Av-bY^jv/j=0\). Right \(A\) and \((I-C)\) marks preserve this property on the generated row space since \(Av=0\) and \(Yv\) is a scalar multiple of \(v\). Thus \(L_5v=0\), impossible for a nonzero clock-local contrast among the last six positions by the late-fibre test. When the only scalar read left in \(Av\) is at the living terminal, alignment \(bAv=bYv=0\) makes it zero there as well.

The terminal \(h_{19}=0\), and \(h_{18}=-\beta_{18}y_{18}\ne0\). If \(h_{17}=0\), the true \(hA\in hP_1\) gives \(A_{18,17}=0\); the defining \(h\)-equation then gives \(b_{17}y_{17}^2=0\). Raw is excluded by the pure-axis phase deletion (no chronological sixth novelty after physical 14), and living unit by the late-fibre test because the pole is nonunit and the literal axis would lie in \(E_6\). Thus \(h_{17}\ne0\).

If \(y_{17}=y_{18}\), comparing the normalized \(hA\)-reads gives \(A_{18,17}=0\), and hence equal ordinary \(b/h\)-ratios by the defining equation. Their common clock is necessarily the pole, since \(W\) has independent columns on a late same-clock pair. The \(h\)-neutral same-clock pair column \(v\) is then ordinary-neutral and has \(\sigma v\ne0\) by late-fibre independence. The zero cross-tap gives \(Av=0\) off the terminal, and the inert contrast test finishes.

If \(h_{16}=0\), the \(hA,hYA\) equations at 16 force both taps to the distinct active 17,18 zero. Then \(b_{16}y_{16}^2=0\) is excluded just as at 17. If y_{16}=y_{18}, the same two equations via equality of normalized reads at those sites force both cross-taps from 16 zero and equal ordinary \(b/h\)-ratios. If y_{16}=y_{17}, subtract \(y_{18}\) times the \(hA\)-comparison from the \(hYA\)-comparison to get \(A_{17,16}=0\) and \(A_{18,16}/h_{16}=A_{18,17}/h_{17}\). The defining \(h\)-equations then give equal \(\beta/h\) ratios, hence equal ordinary \(b/h\) because the repeated clock is the nonunit pole. In both cases use \(v=e_{16}/h_{16}-e_j/h_j\) for \(j=17\) or \(18\). The displayed tap equations give \(Av=0\) at all three of 16–18: in the 16/17 case the 18-read cancels by the ratio equation, and in the 16/18 case both cross-taps from 16 are zero. The equal \(b/h\)-ratios give \(bv=0\), so the inert contrast test applies. No support claim on \(\sigma A\) is needed.

### Exact physical inlet at 15

If \(h_{15}=0\) take \(v=e_{15}\). The late-fibre and raw phase guards imply \(b_{15}\ne0,\ y_{15}\ne0,\ \sigma_{15}\ne0\). Otherwise, if row 15 repeats one of 16–18, say \(j\), take \(v=e_{15}/h_{15}-e_j/h_j\). The repeat must be at the nonunit pole by late-fibre independence. In both cases write \(a=y_{15}\ne0\); \(v\) is supported at \(a\) and kills \(L_4\). The genuine primitive rows and their paid advances give, for \(w=Av\),
\[
 h\,w=hYw=hAw=0,\qquad
 \beta (I-C)^i w=(\beta v)a^{i+1}/(i+2)\ (0\le i\le2),\qquad
 \beta (I-C)^i Aw=(\beta v)a^{i+2}/[(i+2)(i+3)]\ (0\le i\le1).
\]
For example the extra advance uses \(\ell_{i+2}A\in L_{i+3}\subseteq L_4\) for the indicated \(i\).

If \(\beta v=0\), the three marked weighted \(w\)-reads separate the distinct 16–18 clocks (terminal \(\beta\) is zero), so \(w_{18}=0\); the two \(h\)-tests then give \(w_{16}=w_{17}=0\). Alignment forces \(w_{19}=0\). This subcase occurs only for the active pair \(15,j\). Thus \(Av=0\) and \(bv=0\), and the inert contrast test again contradicts late-fibre independence.

Otherwise \(w\) is a nonzero three-node barycentric contrast under \(h\) at 16–18, hence all three reads are nonzero. The \(hAw=0\) equation and the zero first strictly-later read of \(Aw\) give \(Aw=\kappa((I-C)-y_{16})w\) on those three labels. Taking its first two weighted moments gives
\[
 \kappa(2a/3-y_{16})=a/3,\qquad
 \kappa(3a/4-y_{16})=a/4 .
\]
Thus \(\kappa=-1,\ y_{16}=a\), and \(w_{16}\ne0\) makes \(A_{16,15}\ne0\). Also \(Dv=0\) on the three labels for \(D=AY-YA-A^2\); its remaining terminal read vanishes because \(bD=-h\) by alignment and \(hv=0\). This proves the asserted original inlet and also excludes repeats with 17 or 18. No root sorting, normalization of repeated stages, or later ordinary-rank assumption is used.

### The resonant pair is mandatory; Lobatto consequence

The all-distinct \(h\)-active alternative for 15–18 is excluded by the existing **weighted three-cost terminal obstruction** (erk12-nineteen-five-pure-distinct-active-exit §1) on \(\beta=bY\). Removing physical 19 is exact for the true tested weighted words, since all their rows through cost three have zero read there: \(\beta_{19}=h_{19}=0\). The remaining last four would all be active and distinct, and the true costs through three are the requisite consecutive \(h\)-marks because \(L_4=hP_2\). Therefore the original physical 15/16 pair is mandatory. Its late-fibre independence forces some \(\sigma\)-support on these two, and 17/18 are at distinct other clocks. Thus the last \(\sigma\)-support \(p\) is **15 or 16**.

In addition, if there are exactly seven physical living stages including the literal origin and terminal, they are the distinct Lobatto clocks. Then all of 16,17,18 are living. At least one of 15,16 is living, so the nonunit pole reflection \(a\) is proper and \(y_{18}=t\) is proper. If 17 were raw, the degree-two marked moment of \(w=Av\) against \(((I-C)-a)((I-C)-t)\) would give
\[
                      0=(\beta v)a^2(2t-a)/12 .
\]
This is impossible because \(a,t\) both reduce to 3 over five. Thus 17 is living, of proper reflected clock \(u\). If 16 were raw, the same test with \(((I-C)-u)((I-C)-t)\) would give
\[
                  0=(\beta v)a(3a^2-4a(u+t)+6ut)/12 .
\]
The polynomial factor reduces to \(3^2(3-8+6)\ne0\), also impossible. Finally \(h\odot d\in\operatorname{Ann} E_7=L_4=hP_2(C)\) by the paid \(2+7+2=11\) product. The last three nonterminal living reads at distinct \(h\)-active clocks are clean, forcing that quadratic identically zero. Hence \(h\odot d=0\) in this seven-living branch.

## One extra backward cost propagates the physical inlet beyond five labels

**Scope.** Use the true late-localized phase and physical resonant 15/16 inlet of the preceding exact physical tail. If \(\dim L_6=6\), there must be **at least seven** \(h\)-active labels. If moreover \(L_7=hP_5((I-C))+\mathbb R\sigma\) (the minimum marked extension when \(h\) has at least seven labels), there must be **at least eight**. More generally, the induction below applies at each genuinely paid room \(L_{5+j}=hP_{3+j}((I-C))+\mathbb R\sigma\) in succession. It does not claim such a room without the stated rank hypothesis.

The actual inlet column \(v\) has \(hv=0,\ \beta v\ne0,\ \sigma v\ne0,\ Dv=0\), where \(D=AY-YA-A^2\). Use a lower triangular clock-equivariant change of basis on physical 15/16 to take \(v\) as its first axis and keep the second. This preserves *all* linear words and models; transpose the moment functional accordingly. All rows we use vanish at the original terminal, so omitting that weighted zero-read has no effect. No earlier copy-fold is invoked, since it need not preserve the extra paid cost. The same three active-tail calibration now applies as in §§1–2 of erk12-nineteen-aligned-fifth-localized-four-five, with \(p\) there denoting the nonunit pole clock, and gives the same actual \(V,T,U=VA,TA\) and the identities (1)–(4) of that note.

At a row with later \(U\) reads zero, \(TA=R((I-C))U\) there. Thus previously calibrated active repeats remain calibrated, quiet offpole scores are impossible, and at the pole one has \(U=0\) directly. The nonzero quadratic sign guard in §2 is unchanged. The original cost-four proof gives \(VD=0\) and calibrates the first two new active labels before the three tail labels, with \(U=TA=0\) through this measured part. In particular each repeated measurement up to the second new label has later \(V\) support only on the already seen new labels; \(V\) itself is zero at the three tail labels.

**One inductive step.** Suppose \(VY^iD=0\) for \(0\le i<j\), and \(U=TA=0\) through the first \(j+1\) new active labels, scanning backwards, and on their intervening repeats. The row \(VY^jD\) is genuine \(L_{5+j}\): \(V\) costs two above the first Beta density, the marks cost \(j\), and the final commutator costs two and has zero scalar density for any polynomial input. If that room is \(hP_{3+j}+\mathbb R\sigma\), testing \(v\) eliminates its \(\sigma\)-coefficient. On the three tail labels and those first \(j+1\) new-label measurements it is zero: at each such measurement the strict later \(V\)-support has at most \(j\) distinct labels, so \((I-C)^j\) on that support interpolates by a combination of \(1,\ldots,(I-C)^{j-1}\), already zero after \(D\) at the measurement. This gives \(j+4\) roots, hence \(VY^jD=0\) globally.

At the next new clock \(x\), the later \(V\)-support lies on the \(j+1\) new labels \(a_i\). Put \(q_i=(V|_{a_i}A)_x\). The zero commutator rows imply \((VY^mA)_x=x^m U_x\) for \(m=0,\ldots,j+1\): induct using
\[
 VY^{m+1}A=(VY^m A)(I-C)-(VY^m A)A
\]
and the same identities on all later rows, where \(U\) is zero. Hence
\[
                  \sum_i (a_i^m-x^m)q_i=0,\qquad 1\le m\le j+1 .
\]
Factor \(a_i-x\) in each column; the resulting polynomials in \(a_i\) are monic in degrees \(0,\ldots,j\). Vandermonde gives every \(q_i=0\), hence \(U_x=TA_x=0\). The old repeat guard propagates again until the next new clock.

For \(j=1\) the required \(L_6=hP_4+\mathbb R\sigma\) follows from \(\dim L_6=6\) and the independent genuine marked rows. Thus six labels would give \(U=0\) everywhere. For \(j=2\) the given \(L_7\) shape similarly excludes seven labels. Both contradict the same positive genuine scalar sum of \(VA\) as in the older proof. We do not claim any additional cost survives an arbitrary copy-fold, or that the higher row-shape hypotheses are automatic.


## Six active second-adjoint labels cannot support the seven-living late phase

**Result.** In the true \(E_7\)-rank-sixteen, aligned late-localized case
\[
  L_4=hP_2(C),\quad W=L_5=hP_3(C)\oplus\mathbb R\sigma,\quad
  F_5=U+\mathbb R w\text{ wholly raw},\quad CU\subset U,\ \dim U=4,
\]
there is no real width-19 order-12 tableau with \(f_6=7\), exactly six \(h\)-active numerical labels, and exactly seven living physical stages including the literal origin. \(\sigma\) is the actual nonunit clock-local fifth surplus. This uses the physical terminal inlet and only **grade-six** forward comparison rules. It does not transfer grade-seven ranks, and it does not cover an eight-living or raw-origin inventory.

### The terminal pure is one-clock modulo the four-core

Use the phase refund and physical last-four result: rows 15/16 are the resonant pair at the pole and the latest \(\sigma\)-support is 15 or 16; in the seven-living literal-origin case 16–18 are the last three proper living sites \(x_3,x_4,x_5\), respectively. All living clocks are distinct Lobatto and \(F_6\) is wholly raw by the six ordinary moments and anchor. Write \(x_1,x_2\) for the earlier proper living. \(h_{x_2}\ne0\): otherwise \(e_{x_2}\in E_6\) since \(x_2\) is off the pole and \(W\) would vanish there. The paid reflected degree-four primitive would then use only its four later living sites \(x_3,x_4,x_5,19\). Their normalized reflected hull has nonzero integral at a place over five (five times its primitive reduces to the monic contribution). Thus \(x_2,\ldots,x_5\) are four distinct \(h\)-active proper overlaps.

There are at least six nonzero \(h\)-head pools \(a\mapsto \gamma_a=\sum_{c_i=a}h_iw_i\) by the wholly raw localization argument and the five paid moments on \(w,Cw\). Hence **all** six \(h\)-labels have raw head support. At the pole, \(\sigma\) has an actual nonzero raw read: there is only one living site at that clock and \(\sigma\mathbf1=0\). On those raw pole coordinates the \(h,\sigma\) restrictions are independent, since proportionality would give \(\gamma_{\rm pole}=0\) by \(\sigma w=0\) and \(w\) vanishing on living sites. The direct sum of the separate raw \(W\)-neutral kernels therefore has dimension \(12-(5+2)=5\), all in \(F_6\) by anchored separation. It contains \(U\) and supplies a genuine clock-local pure \(\eta\notin U\) at one label \(z_0\). No clock-local \(u+(A+BC)w\) of \(V=F_5+CF_5\) can be outside \(U\), by testing its other effective \(h\)-head pools. Thus \(F_6=V+\mathbb R\eta\).

Use the actual terminal model \(XD_5(X)\) (the terminal weight is \(1/42\) here) and its pure \(\tau=XD_5(c)-e_{19}\). On every raw at a proper living clock, \(\tau=0\). Off \(z_0\), its decomposition in \(U+(A+BC)w+\mathbb R\eta\) has \(h\)-pool \((A+Ba)\gamma_a\). In particular that affine multiplier vanishes on at least three of \(x_2,\ldots,x_5\). Hence \(A=B=0\) and \(\tau\in U+\mathbb R\eta\).

Remove the actual latest \(\sigma\) read and the usual four-core pivots. All required primitive lifts stop at grade six: \(\sigma E_6=0\) suffices. The projected \(E_6\) has annihilator \(\bar hP_3\), with all six head labels active, so it contains no nonzero clock-local row. The first three post-origin reads are thus seeded distinct nonzero by Hermite onset and detect the three-dimensional projected \(F_6\). The original early calibration is unchanged (the pole is later). The projected terminal pure is either zero or is supported at one of these three labels, necessarily a **nonzero read of \(T\)** there. Here \(z\) is the original first clock,
\[
  T(X)=XD_5(zX),\quad H=JF,\quad
  F=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2,\quad
  F'=-60X(2X-1)(X-1)(X-r).
\]
Every seeded nonzero comparison label other than the one support label, if any, has physical clock a proper root of \(D_5\) as long as it precedes the terminal.

### Three tests of the first fourth read

Write \(1,r,s,d\) for the first four post-origin comparison clocks; use \(a,b,c,d_0\) for their original physical clocks.

1. **\(d=s\).** The same three-label Hermite functional as in the calibrated repeated-third proof annihilates \(H,T\):
   \[
      \lambda R=\sum_{Q(i)=0}\frac{R'(i)}{Q'(i)^2}
               =\sum_{Q(i)=0}\frac{Q''(i)R(i)}{Q'(i)^3},\qquad
      Q=X(X-1)(X-r)(X-s).
   \]
   Only grade six is used: the repeat must have nonzero within-pair tap or there is a local sixth-profile relation; the primitive of \(\epsilon F-\omega\) vanishes through the fourth, and the terminal is later. Clearing \(\lambda H=0\) gives the polynomial
   \[
      E(a,b,c)=\sum_{\rm cyc}\Phi(a)(b-c)^2=0,\quad
      \Phi(t)=-24t^3+(30b+45a)t^2-(60ab+20a^2)t+30a^2b.
   \]
   Only the evaluation arguments/differences cycle. If the terminal pure projects to zero, all three are proper roots, and this equation fails by the replay. Otherwise \(\lambda T=0\) forces \(Q''\) to vanish at the unique supported label. In physical clocks this is \(3u^2-2(v+w)u+vw=0\), where \(u\) is that label and \(v,w\) are the other two proper roots. The replay rules out this quadratic together with \(E=0\), for any choice of the unknown slot.

2. **\(d\ne s,\ s\ne1/2\).** The grade-six gate gives zero first interchange and a seeded distinct fourth read. Its secant is
   \[
       b(6b^2-15ab+10a^2)(c-a)(d_0-a)
                              +a^3(c-b)(d_0-b)=0 .
   \]
   If the terminal pure projects to zero, this fails on four proper roots. Otherwise the four-label functional \(\lambda\) annihilating values of \(R\in X^2P_4,\ R'(1)=R'(r)=0\) has nonzero coefficients at both \(s,d\): the test \(X^2(X-1)^2(X-r)^2\) forces them to vanish together, and independent values at \(1,r\) forbid that. Therefore the supporting label must be \(a\) or \(b\), since the nonzero \(T\)-read is annihilated. Call it \(u\); let \(v\) be the other first-two physical clock. The vanishing coefficient at \(u\) means the three remaining seed-divided reads of the Hermite family fail to detect it. Its degree-six null polynomial must be proportional to \(X^2(X-v)^2(X-c)(X-d_0)\). Its derivative at \(u\) gives
   \[
       2/u+2/(u-v)+1/(u-c)+1/(u-d_0)=0 .
   \]
   Clear denominators (all are nonzero). This is a cubic with leading coefficient six in \(u\). Neither unknown slot admits a common root with the secant at the three fixed proper roots, by the replay.

3. **\(d\ne s,\ s=1/2\).** The two-to-one clock test on proper pairs rules out the zero marker and the support label \(r\). Thus the support is \(1\) or \(s\). The first-three reads of \(\omega,C\omega,\tau\) are independent: for support \(s\) use \(F(1)F(r)\ne0\), and for support \(1\) also \(F(1/2)=(30r-7)/16\ne0\) by the \(15b-7c\) guard on proper roots. The gate lift \(v=\epsilon F-\omega\) vanishes through the fourth since \(F'(s)=0\). All sixth pure reads are therefore seeded through the fourth in this basis, forcing a distinct nonzero seeded \(d\). The corresponding \(H\)-pure reads as \(\epsilon H\) through it, since \(Bv\) vanishes there. Its identity in this basis forces \(H=(\alpha+\beta X)F\) at the other three (proper) nodes, since the marker vanishes there. The two direct modular tests (unknown \(a=2c\) or unknown \(c=a/2\)) rule out these three-row determinants.

All proper roots reduce distinctly modulo 181 because the Jacobi polynomial has five simple roots there and its leader is a unit. The unknown in each gcd test is algebraic and integral at an extended place by the displayed unit-leading quadratic/cubic. The critical unknown is just twice or half a tested proper root. Thus no implicit reduction of a possibly infinite clock occurs. All tests are exact and leave the more-than-six-label and non-seven-living cases open.

## Raw literal origin extension of the six-label Lobatto exclusion

The preceding six-label phase exclusion also works with a **raw literal origin and seven living stages whose clocks include a separate numerical zero**. Keep late-localized actual \(E_7=16\), six active \(h\)-labels, rank-one wholly raw \(F_5\), and the exact 15/16 physical inlet. The seven distinct living clocks are again the Lobatto grid. We only need to supply the same local-terminal-pure conclusion; the grade-six comparison and the p=181 prefix replay are unchanged.

First, physical 16 is living. If it were raw, 15 would be living by the inlet, and 17 would be living too: otherwise \(\beta Av\) is supported only at 18 and its first two marked ratios \(2a/3,a^2/2\) cannot be powers of a single reflected clock. Taking the degree-two hull of the 17/18 clocks as the test on \(\beta Av\) gives
\[
                    3a^2-4a(u+t)+6ut=0,\qquad a=y_{15},\ u=y_{17},\ t=y_{18}.
\]
At a place above five, \(a,u,t\) are all proper reflections (residue 3) except at most one numerical-zero reflection (residue 1). The three possibilities (none, \(a=1\), or one of \(u,t=1\) in residue) give nonzero residues \(4,3,2\). Thus 16 is living.

If 17 is living, 16–18 already give three active living nonterminal labels. If 17 is raw, the degree-two test eliminating \(a,t\) gives \(a=2t\), which on this grid requires \(a=1\) (numerical-zero living at 16) and \(t=1/2\). The four living stages before 15 are proper; the last two of them are \(h\)-active. Indeed they are offpole. A zero \(h\)-read would give a literal axis in \(E_6\), and their reflected degree-four quadrature hull over the later living sites has either degree four (nonzero monic residue after multiplication by five), or degree three with reduced normalized hull \(X(X-1)(X-2)\) of integral \(1/4\). This is the exact extension including the reflected numerical-zero donor. Thus in either case there are at least three \(h\)-active nonterminal living labels (including numerical zero when it is one of these).

Let \(\kappa XD_5(X)\) be the original degree-six scalar of \(e_{19}\). The pure \(\kappa XD_5(c)-e_{19}\) vanishes on every living nonterminal, including numerical zero. Its ordinary zero moment forces \(\kappa=1\), so the terminal pure is wholly raw and anchored (its literal origin read is zero independently of its zero weight). There are eleven anchored raw positions and all six \(h\)-labels have effective head pools.

* If \(\sigma\) has an anchored raw read, its raw restriction is independent of \(h\) at the pole by \(\sigma w=0\) and the nonzero pole head pool. The anchored raw \(E_6\) kernel has rank \(11-5=6\), hence is \(V\). Decompose the terminal pure in \(U+wP_1(C)\). Its \(h\)-pool vanishes at the at least three effective living nonterminal labels (all raw reads at each are zero). The affine head multiplier is zero, so the projected marker vanishes.
* If \(\sigma\) has no anchored raw read, its only possible support is the physical origin and the living numerical-zero stage. The anchored raw \(E_6\) kernel has rank \(11-4=7\), and its separate local neutral spaces sum to dimension \(11-6=5\). Hence \(F_6=V+\mathbb R\eta\) with a clock-local spill \(\eta\notin U\), just as before. At the at least three effective nonterminal living labels except possibly the spill label, the same zero-pool test gives at least two roots of the affine head multiplier. Thus the terminal pure is in \(U+\mathbb R\eta\).

The same grade-six local marker contradiction from the preceding six-label proof applies. This does not cover a raw literal origin with seven living nodes on the non-Lobatto one-parameter pencil (no living numerical zero).

Run `python3 -B erk12-seventh-phase-six-label-lobatto.py` to reproduce the exact split-place checks.

## Six distinct seeded clocks in the raw-origin prefix

Keep the original real, strictly explicit, ordinary order-twelve, width-nineteen tableau with aligned \(\beta=b(I-C)=bA\), \(h=2\beta A-\beta(I-C)\), true \(E_7\) rank sixteen and \(L_4=h\mathcal P_2(C)=\operatorname{Ann}E_7\). Keep \(W=h\mathcal P_3(C)+\mathbb R\sigma=\operatorname{Ann}E_6\), the late nonunit localizer of the exact physical inlet, and the wholly raw rank-one fifth space \(F_5=U+\mathbb Rw\) with invariant four-dimensional \(U\). Assume exactly six active \(h\)-labels, seven distinct living sites including the literal terminal, and no living numerical zero. We show that the first six retained nonorigin comparison positions have nonzero seeds and distinct nonzero clocks. Only true grade-six reconstruction is needed.

### The actual clock indicators and terminal pencil

Write \(I_a=\mathbf1_{\{c_i=a\}}\). **Every \(I_a\) already belongs to actual \(E_6\)**: the six distinct active \(h\)-pools separately vanish by \(h C^j\mathbf1=0,\ 0\le j\le5\) and Vandermonde. The genuine local \(\sigma\) also kills every \(I_a\), since \(\sigma\mathbf1=0\). Thus \(W I_a=0\), using the exact sixth annihilator rather than only a fourth backward rank. Off the six active clocks the \(h\)-pool is zero for the same stated reason (no nonzero entries). The literal \(e_{19}\) has the true sixth model \(42b_{19}T_0\), \(T_0=XD_5\), by the ordinary unit-terminal lemma.

As in the original proof, the anchored raw \(W\)-kernel is exactly \(V=U+wP_1(C)\). In detail there are 11 anchored raw axes. Wholly raw head localization gives six nonzero \(h\)-head pools \(\gamma_a=\sum_{c_i=a}h_iw_i\) on all six active labels. The \(\sigma\) row must touch an anchored raw axis: it is supported at its nonzero single pole, at most one living stage is there, and \(\sigma\mathbf1=0\). (The nonzero pole follows from the physical inlet and the absence of a living numerical zero.) On the raw pole its read is independent of \(h\): proportionality would give \(\sigma w\ne0\) since \(\gamma_{\rm pole}\ne0\). The four \(h\)-marks are independent on the raw axes and none of their combination equals \(\sigma\), by the five effective offpole labels. Thus the anchored raw kernel has dimension six, contains \(V\), and is pure by anchored ordinary separation. **Any local member of \(V\) belongs to \(U\)**: the separate \(h\)-pools of invariant \(U\) vanish (its clock restrictions remain in \(U\) and kill \(h\)); the remaining pool at \(a\) is \((\alpha+\beta a)\gamma_a\). Locality forces this affine multiplier to vanish at at least five distinct labels. This proves the local claim without any disjointness of anchored raw supports or coordinate-axis assumption on \(U\).

Take the literal origin-class indicator \(\xi=I_0\), without a gauge. It is raw and in \(E_6\); it has anchor 1 and six zero ordinary moments, so its scalar model is the shifted \(L_6\) with \(L_6(0)=L_6(1)=1\). Let \(\kappa=1/(42b_{19})\) and \(\tau=T_0(c)-\kappa e_{19}\in F_6\). The six ordinary moments on the seven distinct living positions show that the living trace of \(\tau\) is \(\mu L_6(c)\), \(\mu=1-\kappa\), by evaluating their common one-dimensional trace kernel at the terminal. Thus all six nonterminal living labels are roots of \(N=T_0-\mu L_6\). They are distinct and nonzero, so \(\mu\ne0,1/7\); also \(\kappa\ne0\), and \(T_0,L_6\) are coprime as before.

Now put \(u=N(c)+\mu I_0-\kappa e_{19}\). All its living reads vanish; its literal origin read is zero since \(N(0)=-\mu\). Its separate numerical clock components are actual \(E_6\) by the indicator property and the terminal axis. **Each component is therefore anchored raw in \(V\), and then in \(U\)** by the preceding local argument, including the component at one where the terminal read was explicitly removed. Hence \(u\in U\) and
\[
                    \pi N(c)=\kappa e_{\mathrm{term}}-\mu\pi I_0.
\]
The chronological invariant-core and latest-\(\sigma\) maps respect clocks. Consequently every seeded nonzero comparison label before terminal is a root of \(N\).

### Six required prefix labels from one paid moment

Let \(j_6\) be the row where the sixth distinct active \(h\)-label is first reached in a backward scan of actual physical rows. Counting at and after \(j_6\), the silent physical terminal and the 15/16 repeated label cost two slots: hence \(j_6\le12\). Use the exact physical inlet’s actual comparison rows \(V,\ U_A=VA\). Their calibrated reverse proof gives \(U_A=0\) on every row strictly after \(j_6\): the scan starts with three labels \(a,u,t\), calibrates the first two new labels with zero advances, and extends zero through the intervening repeats until the third new label. The same-clock contrast basis change, when used, is only on physical 15/16, so this support statement also holds on the original coordinates. Strictness gives \(\operatorname{supp}(U_A A)\subset\{i:i<j_6\}\).

For any nonterminal living label \(\alpha\) let \(I_\alpha=\mathbf1_{\{c=\alpha\}}\), an actual \(E_6\) indicator by the six zero \(h\)-pools and the local zero-sum \(\sigma\). Subtract its chronological \(U\)-interpolant: \(z_\alpha=I_\alpha-u_\alpha\) with \(u_\alpha\in U\) matching its reads at the four local core pivots. The maps are clockwise, so \(u_\alpha,z_\alpha\) are local at the same label. \(U\) is **wholly raw**; therefore this changes no living read, and \(\beta z_\alpha=b_{\ell(\alpha)}(1-\alpha)\ne0\): the living label is unique and nonunit. \(\alpha\ne0\), so \(z_\alpha\) is anchored. It is actual \(E_6\), not merely the lift of a scalar mass.

Use \(U_A=\beta J_V(Y)+hP_2(Y)\), where \(J_V(Y)=Y(Y-a)^2/4\). For \(y=1-\alpha\ne0\), the genuine degree-three marked \(\beta\)-primitive on \(E_6\) and \(hP_2 A\subset W\) give
\[
 U_A A z_\alpha
   =(\beta z_\alpha)\frac1y\int_0^y YJ_V(Y)\,dY
   =(\beta z_\alpha)\frac{y^2(6y^2-15ay+10a^2)}{120}\ne0.
\]
The formula is valid for either orientation of the signed interval: the polynomial is written after division by the original nonzero \(y\). Its quadratic factor has positive leader and discriminant \(-15a^2<0\). There is no assumed sign of \(b_{\ell(\alpha)}\). Since \(U_AA\) is supported strictly before \(j_6\), \(z_\alpha\) must have at least one nonzero read there. It is already zero at each core pivot. On the surviving coordinates its reads are exactly the seed times \(\mathbf1_{\{c=\alpha\}}\), since chronological interpolation respects clocks. Consequently all six distinct nonterminal living labels must have a seeded occurrence before \(j_6\).

By grade-six Hermite onset and the original calibration bridge, the four core pivots are physical \(2,3,4,6\) and the first two retained positions are \(5,7\). The actual late \(\sigma\)-removal at 15 or 16 does not change these ranks or any retained read before \(j_6\). Since six nonorigin retained positions already exist there, certainly \(j_6>7\); the physical origin and all four core pivots must be subtracted from the \(j_6-1\) positions before that row. There are at most \(j_6-6\le6\) retained nonorigin reads. Therefore \(j_6=12\) and they are exactly the six distinct seeded root labels at physical \(5,7,8,9,10,11\). The literal origin remains a separate zero read.

### The critical third clock

The first six retained labels are now distinct and seeded, and the exact late removal leaves the original first two calibrated reads unchanged. Divide clocks and \(B\) by \(z\ne0\), the first retained nonzero physical clock, and scale the head to obtain
\[
 F=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2,\qquad
 F'=-60X(2X-1)(X-1)(X-r),\qquad H=JF .
\]
The two gate identities are \(v=\epsilon F-\omega=B\epsilon F'\) and \(Cv=B(C\epsilon F'+v)\). The **true** terminal pure gives seeded \(T(X)=XD_5(zX)\) before the terminal, up to a nonzero scalar; it is not the pencil polynomial with its origin refund. In particular the fourth comparison row is still before the terminal. Recast the pencil in normalized coordinates as
\[
                 P(X)=T(X)L(z)-T(1)L(zX), \tag{2}
\]
whose six roots are exactly the six proper living clocks divided by \(z\). The first retained nonzero seed is one of them, so eliminating \(\mu\) here is valid; \(L(z)T(1)\ne0\) by coprimality and \(\mu\ne0\).

**Critical \(s=1/2\).** Equation (2) at \(s\) implies \(\mathcal C(z)=0\), where \(T_0(z)L(z/2)-T_0(z/2)L(z)=-z\mathcal C(z)/16\) with irreducible degree-ten \(\mathcal C\). At the simple split place \(p=277,\bar z=119\), all six original roots reduce distinctly to \(95,105,119,152,198,209\), all nonzero. The normalized reading determinant of \(F,XF,H\) at \(1,r,s\) is nonzero for every one of the four possible \(r\)'s. Since \(v=0\) through the fourth by \(F'(s)=0\), the three corresponding sixth pures have exactly these seeded polynomial values through the fourth (use \(Bv=0\) there for \(H\)). They span the entire projected sixth pure space by the first-three determinant. The all-six test already proves the fourth is distinct, nonzero and seeded. But the true terminal pure adds \(T\) to these readings and the four-by-four determinant at \(1,r,s,d\) is nonzero for each choice of \(r,d\), a contradiction.

The [exact replay](erk12-seventh-phase-nonlobatto-pencil.py) gives products 202 and 214 modulo 277. Since the anchor polynomial is irreducible in characteristic zero, each possible anchor admits the same simple place after identification with the abstract number field. The degree-six pencil has unit leading coefficient and splits into six distinct roots at that place, so its characteristic-zero roots have distinct reductions. The replay also retains a separate repeated-fourth check; the all-six support test makes that check unnecessary here. This rules out the critical third clock; the noncritical distinct prefix is handled below. No grade-seven reconstruction or ordinary order of the comparison is asserted.

### Noncritical distinct fourth in the six-label non-Lobatto pencil

**Result.** Keep exactly the true real ERK12 scope of the clock-indicator terminal-pencil ingress: aligned strict width 19, \(E_7=16\), \(W=hP_3(C)+\mathbb R\sigma\) with its actual late nonunit pole, \(L_4=hP_2(C)\), wholly raw invariant rank-one \(F_5\), six \(h\)-active clocks, seven distinct living clocks including the literal unit terminal and none at numerical zero. The earlier grade-six critical-third test and the all-six prefix together leave only \(s\ne1/2\) with distinct seeded \(1,r,s,d\). That last case is also impossible. This proof needs only the first four comparison rows, the true terminal marker, and the indicator pencil; no grade-seven projection, sixth tap condition, or later support inventory is involved.

Put \(T(X)=XD_5(zX)\), \(L_z(X)=L_6(zX)\) and \(P(X)=T(X)L_6(z)-T(1)L_z(X)\). Here \(z\) is the original first nonzero seeded clock, and all four labels are roots of \(P\) by the actual clock-indicator ingress. \(T(1)L_6(z)\ne0\): \(T_0(z),L_6(z)\) are coprime and \(T_0(z)=\mu L_6(z)\) with \(\mu\ne0\). Let \(Q=6r^2-15r+10>0,\ k=r^3Q,\ \Sigma=s+d,\ \Pi=sd\). The calibrated true grade-six Hermite gate gives \(B_{d,s}=0\) and
\[
 k(\Pi-\Sigma+1)+r^2(\Pi-r\Sigma+r^2)=0.
\]
On \(X^2P_4\), the four-label functional killing the three-space of sixth pure reads is normalized as \(D\mapsto D'(r)-kD'(1)\): this derivative difference kills the Hermite family and descends to values on the four labels by exactly the secant. On \(XP_5\) extend it as
\[
 \Lambda D=D'(r)-kD'(1)+\nu D'(0),\qquad \nu=T'(r)-kT'(1)
\]
since the actual grade-six terminal pure has seeded values \(T\) there and \(T'(0)=-1\). The extension compares only seeded scalar values (the rows are before the terminal), not the pencil temporarily replacing the terminal pure.

Apply \(\Lambda\) to the evaluation-null \(X(X-1)(X-r)(X-s)(X-d)\). Its derivatives at \(0,1,r\) are \(r\Pi,(1-r)(\Pi-\Sigma+1),r(r-1)(\Pi-r\Sigma+r^2)\), respectively, so the secant gives \(r^2\Pi\nu+k(r-1)^2(\Pi-\Sigma+1)=0\). Put \(v=\nu/(r-1)\) and eliminate \(\Sigma,\Pi\) linearly:
\[
 D_0=(Q+1)v+Q(r-1)^2,\quad
 D_0\Sigma=(Q+r)v+(1+r)Q(r-1)^2,\quad
 D_0\Pi=rQ(r-1)^2 .
\]
The right side in the last equation is nonzero, hence \(D_0\ne0\). Call the second and third right sides \(S_0,P_0\). Thus \(D_0X^2-S_0X+P_0\) divides \(P(X)/(X-1)\) at the alleged solution, since \(s,d\) are different and neither equals 1.

**Exact two-variable check.** In \(\mathbb Q[r,z]\) form \(A=P(r)/(r-1)\) and the two pseudo-remainder coefficients \(B,C\) of \(P(X)/(X-1)\) modulo \(D_0X^2-S_0X+P_0\) (each elimination step multiplies by \(D_0\), a known unit at the alleged solution). Remove only factors \(r,r-1,z,D_0,T(1),L_6(z)\), all nonzero by the stated guards, and take primitive integral coefficients. Degrees in \((z,r)\) are \((10,5),(25,24),(29,24)\). The exact replay gives
\[
 \gcd(\operatorname{Res}_z(A,B),\operatorname{Res}_z(A,C))=r^{55}
\]
up to nonzero content, with first resultant degree 365. The only factor is **linear \(r\)**, of multiplicity 55. A finite common root kills both Sylvester determinants also when leading coefficients specialize to zero. No exceptional specialization is dropped except the explicit nonzero guards; even if \(z\) is transcendental, the resultant evaluations vanish whenever the common zero equations hold. Contradiction to \(r\ne0\).

See the [paired exact replay](erk12-seventh-phase-nonlobatto-distinct.py). Together with the actual all-six prefix (which excludes every repeat) and the independently frozen \(s=1/2\) split-place determinant, this closes exactly the **six-active-label, seven-distinct-living, no-living-zero** late-localized branch. It does not close the more-than-six-label, eight-living, or other true-rank-sixteen branches, and does not replace the separate Lobatto inventories.

## The raw local-rank bound on more than six h-labels

**Purely actual, no clock-reduction claim.** In an aligned real width-19 late-localized one-escape phase use the true \(W=hP_3+\mathbb R\sigma=\operatorname{Ann}E_6\), a **proper** pole with the true physical inlet \(v\) (clock-local, \(hv=0,\ \sigma v\ne0\), at least one living on its clock), a wholly raw \(F_5=U+\mathbb R w\) with invariant \(\dim U=4\), and distinct living clocks. Let \(g\) count the anchored raw axes (raw, excluding literal physical 1), \(n_h\) the active numerical h-labels, and \(n_r\) the numerical labels with an active h-read on anchored raw axes. In this note “proper” means nonzero and nonunit, so the physical origin is not a pole coordinate.

If \(n_h\le10\), all clockwise total h-pools vanish: the true \(hE_9=0\) supplies ten ordinary scalar moments through degree nine and Vandermonde separates at most ten labels. The pole has a single living position, and both \(\sigma\)'s zero sum and its locality are actual. It therefore has a nonzero anchored raw \(\sigma\)-read. If the raw pole restrictions of \(h,\sigma\) were proportional, their full pole restrictions would have the same ratio by pooling and the single living position. This contradicts \(hv=0,\ \sigma v\ne0\). (The raw h restriction itself is nonzero, since the full pole is h-active, there is only one living there, and the h-pool is zero.)

Thus the *separate* local raw ranks of \(h\) at each label, plus the pole \(\sigma\)-read, total \(n_r+1\). Invariant \(U\) is a sum of its individual clock components, is anchored raw, and each component kills \(W\). Consequently
\[
                       4=\dim U\le g-n_r-1,\qquad n_r\le g-5.
\]
At any active h-label with no anchored raw read, the vanishing total pool would require a cancellation between two non-anchored-raw sites on that one label. Distinct living clocks permit this only at a **raw literal origin with a separate living numerical zero**. In particular:
* **Eight distinct living including literal origin**: \(g=11\), and \(n_h=n_r\le6\). So 7–10 active h-labels are impossible. Combined with the ordinary wholly-raw head-pool bound \(n_h\ge6\), the range through ten is exactly six.
* **Seven distinct living, none numerical zero**: \(g=11\), the same conclusion, even with raw literal origin.
* **Seven distinct living including literal origin**: \(g=12\), so \(n_h\le7\), excluding 8–10, not the seventh label.

This rank count does not require the all-six cutoff, a terminal model pencil, or separate disjoint head supports. It does not exclude \(n_h\ge11\) or silently include the special raw-origin numerical-zero alias.

**Companion observation without the ten-label ceiling.** For eight distinct living including literal origin, still at a proper pole, \(\sigma\) necessarily reads an anchored raw axis by locality, its zero sum, and the single living pole. Without assuming h-pool zero, the separate raw rank is at least \(n_r\), so \(n_r\le7\); if the raw \(\sigma\)-read adds one rank beyond the raw \(h\)-read then \(n_r\le6\). Thus \(n_h\ge11\) gives at least four distinct h-active living labels **off the pole**. When the raw \(\sigma\)-read adds no rank the pole has a nonzero raw h-read (otherwise the nonzero sigma read adds a rank), so the \(n_h-n_r\ge4\) living-only labels are all off pole. When it adds rank there are at least five living-only labels, losing at most the pole. Therefore in either case the genuinely paid \(h\odot F_3\subset W\) rows have their cubic h-multiplier zero (it vanishes at four distinct offpole active living labels). In particular \(h\odot F_3\) is pole-local. If the low four-core hull \(U=\operatorname{span}\{C^jF_3:j\ge0\}\) is used (from the standard grade-three/four invariant-intermediate debit), \(U\) is h-silent off pole. This is a reduction of the large-label chart, not its exclusion.

## One local-core argument for the seven-label Lobatto inventories

**Result.** Retain the true real strict aligned width-19 ordinary ERK12 one-escape late-localized phase with exact \(W=hP_3(C)+\mathbb R\sigma=\operatorname{Ann}E_6,\ L_4=hP_2(C)\), original localized pole inlet (nonunit; one living member and an h-active raw member of the resonant physical 15/16 pair, \(hv=0,\sigma v\ne0\)), and rank-one wholly raw \(F_5=U+\mathbb Rw\), \(CU\subset U\), \(\dim U=4,\ (f_4,f_5,f_6)=(3,5,7)\). Suppose seven distinct living clocks **include numerical zero** and the literal unit terminal. This includes a living literal origin or a raw literal origin with a separate living zero. Then \(n_h=7\) is impossible and the same rank count already rules out \(8\le n_h\le10\). Here \(n_h\) counts numerical labels with at least one nonzero actual \(h\)-read. This uses no true seventh comparison.

For \(n_h\le10\), the order-\(12\) \(hE_9=0\) scalar moments through degree nine split all h-pools to zero. The active living clocks are seven-point Lobatto, by testing the proper quintic hull against \(X(1-X)P_4\). Write \(g\) for the anchored raw census and \(n_r\) for the active labels on those raw axes. The sum of their separate local \(W\)-neutral spaces has dimension \(g-n_r-\delta\), where \(\delta=1\) if the local raw σ-read is independent of the local raw h-read, and zero otherwise. It contains invariant anchored raw \(U\), so the rank allowance is \(n_r+\delta\le g-4\).

* **Literal origin living.** \(g=12,\ n_r=n_h\) by distinct living and total h-pool zero. The pole is proper, and raw proportionality would extend to its single living peer by the two zero sums, contradicting the inlet. Thus \(\delta=1\), giving \(n_h\le7\), with equality \(g-n_r-\delta=4\) at \(n_h=7\).
* **Literal origin raw, pole proper.** \(g=11\), and \(\delta=1\) by the same physical inlet argument. The sole possible active h-label without an anchored raw h-read is numerical zero, where the literal raw origin can cancel the late living zero. Thus \(n_r\ge n_h-1\), giving \(n_h\le7\); again equality \(n_h=7\) forces \(n_r=6\) and neutral dimension four.
* **Literal origin raw, pole numerical zero.** \(g=11\), and the known h-active raw member of the resonant pair anchors label zero. No label can now lack an anchored raw h-read by the zero-pool and distinct-living guard, so \(n_r=n_h\) and \(n_h\le7\) whether \(\delta=0\) or 1. Equality \(n_h=7\) forces \(\delta=0\), again neutral dimension four. This makes no separate claim that the literal-zero σ contrast has a nonzero anchored raw read.

In each equality branch the full separate local neutral bank therefore **equals U**. Every numerical clock indicator is genuine \(E_6\): h pools zero and the genuinely supported one-clock \(\sigma\) kills each indicator (at the pole its total sum is zero; elsewhere its read is zero). Put \(T_0=XD_5(X)\) for the fixed terminal polynomial. Regardless of whether all sixth pures are raw, actual ordinary quadrature gives \(b_{19}=\int_0^1T_0=1/42\) since all other living clocks are its roots. Thus the true terminal pure \(\tau=T_0(c)-e_{19}\) is anchored raw. Its every numerical clock piece is actual \(E_6\) by the indicator property and the actual terminal axis, and is anchored raw. Each such piece belongs to local \(U\); consequently \(\tau\in U\).

The chronological latest-\(\sigma\) reconstruction is exact on \(E_6\), even if the removed pole stage lives; it is at the late physical pair. The subsequent invariant-core quotient therefore gives a zero projected terminal pure. Every seeded **nonzero** preterminal label must be a proper Lobatto root. Effective raw head pools survive both deletions: the original \(w\) obeys \(\sigma\), and every \(U\) correction has zero \(h\)-pool at its own clock. If all \(h\odot w\) pools vanished, every actual clock piece of anchored raw \(w\) would kill \(W\) and lie in \(U\), contrary to the fifth-space decomposition. The five paid head moments therefore require at least six nonzero head pools. So the projected true sixth annihilator has no single-clock row, giving the first-three seeded distinct onset and the unchanged original calibration. The [tracked exact check](erk12-seventh-phase-six-label-lobatto.py) gives three obstructions. The proper Lobatto labels are distinct and nonzero at the split place \(p=181\), and the two-to-one product 10 forbids a critical third label \(s=1/2\) in the normalized clocks. If the fourth label differs from \(s\), the grade-six Hermite gate forces a zero third-to-fourth tap; a zero seed or a repeated clock would then give a forbidden local sixth annihilator, so all four labels are distinct proper roots. The calibrated secant gives product 108, ruling this out. If the fourth label repeats \(s\), the tap must be nonzero by the same local-annihilator argument. The repeated-third Hermite functional must vanish on \(JF\), since \(\epsilon F-\omega\) vanishes through the third read. The resulting three-label test has product 145, again nonzero. These are the zero-marker uses of the existing checks, and need only the actual comparison through grade six.

Thus the upper small-label count \(n_h\le7\) and the \(n_h=7\) exclusion have a single invariant local-core mechanism across these Lobatto inventories. The distinct \(n_h=6\) one-local-marker proof remains its own existing branch (where the local neutral dimension can be five), and no \(n_h\ge11\) closure is claimed.


## The original repeat ingress with a living literal origin

Keep the stated rank-sixteen late-localized physical-tail
phase, \(W=hP_3+\mathbb R\sigma,\ L_4=hP_2\), six active
\(h\)-labels, a wholly raw \(F_5=U+\mathbb Rw\) with the
invariant four-core and \(f_6=7\), and eight distinct living
sites including the literal origin and terminal. In this
phase the original measured 11/12 repeat and its commutator
ingress follow; the subsequent exclusion therefore needs no
extra measured assumptions in this living-origin case.
This does not assert the physical-tail hypotheses globally.

### Weighted cutoff, calibration and literal fork

The exact physical inlet gives a proper reflected pole
\(a=Y_{15}=Y_{16}\), with one member living, distinct active
\(u=Y_{17},t=Y_{18}\), and the true contrast \(v_0\).
The [pinned weighted calibration, §§2–3](https://github.com/dzhang314/RKResearch/blob/506de17a9e04f08a8de71b261048d97f28c8eecc/ai-generated/research/erk12-nineteen-aligned-fifth-localized-four-five/README.md#2-the-two-comparison-rows-and-their-nonzero-quadratic)
applies through the second new active label, as in the
preceding physical extra-cost argument. Use the original
same-clock triangular basis with first pole column \(v_0\)
and omit only the terminal's zero weighted read; no copy
fold is needed. This yields true \(V,T,VD=0\) and
\(U_A=VA=\beta L+hP_2\), \(L=y(y-a)^2/4\).
\(V\) vanishes on 15–19 and is nonzero at the first two
new active labels, which have nonzero reflected clocks.
\(U_A\) vanishes strictly after the reverse sixth label
\(j_6\), and \(j_6\le12\) because the pole repeats and
the terminal's \(h\)-read is zero.

The invariant-intermediate debit gives \(Cw\notin F_5\),
hence \(F_4\subset U\) and \(f_3=2,f_4=3\) by the
lower debits. Remove the actual latest \(\sigma\)-read,
then the chronological \(U\) pivots, for **grade-six**
comparison only. On the pole \(h\) cannot be proportional
to \(\sigma\), by \(hv_0=0,\sigma v_0\ne0\) and active \(h\);
so the retained \(hP_3\) has all six labels. \(U\) is killed
by each mark and removes no label. There is no clock-local
annihilator. Choose the first three distinct nonzero visible
labels (there are at least five untouched proper living
sites). The Hermite primitive family detects the three
projected sixth pures there. A zero-seed, numerical-zero
or repeated read before these would be zero or proportional
to a same-clock read on all \(E_6\): on the earlier
predecessors the corresponding Hermite derivatives vanish.
This contradicts the clock-local annihilator test.
Thus the [original calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md)
gives pivots 2,3,4,6 and first retained reads 5,7.

The [paid all-label indicator argument](#six-required-prefix-labels-from-one-paid-moment)
uses only the six separate zero \(h\)-pools, local zero-sum
\(\sigma\), and the same actual \(U_A A\). Apply it at the
six proper living clocks here. They need six seeded reads
strictly before \(j_6\), so occupy exactly 5,7,8,9,10,11
and \(j_6=12\). If \((U_A)_{12}=0\), \(U_A A\) would
be supported through 10 and have only five such slots,
impossible. Consequently 14,13,12 are the three new reverse
labels. \(V_{14} A_{14,13}=(U_A)_{13}=0\) forces
\(A_{14,13}=0\). At 12, \(VYA=U_A Y-U_A A\) gives
weighted mean \(x=Y_{12}\) of the two terms
\(V_i A_{i,12}\) for \(i=13,14\), with nonzero sum
\((U_A)_{12}\). Since their clocks \(v=Y_{13},w_*=Y_{14}\)
differ from \(x\), both taps are nonzero. The corrected
indicator at the sixth seeded label sees just the read
at 11 in \(U_A A\), so \((U_AA)_{11}=(U_A)_{12}A_{12,11}
\ne0\). This has not assumed a repeat.

### Actual injections, repeat and commutator

A true \(F_7\) vector zero through 11 pairs to zero with
\(U_A,V,VY\) at costs at most \(4+7=11\). The first kills
12, the last two kill 13 and 14 using their distinct
nonzero \(V\)-reads. Its true \(bP_4\) moments then kill
the at most four distinct living suffix reads (one pole
member, 18, terminal, and possibly 17). Its only possible
other reads are the active raw pole member and raw 17;
\(hP_2\) kills these by distinct labels even at numerical
zero or unit. The literal origin was cleared in the
prefix. Thus this is actual \(F_7\) injectivity, not a
seventh-grade reconstruction.

If a true \(E_5\) vector is supported from 12, use the
five original rows supported through 11:
\[
 U_A A,\quad (U_A A)Y,\quad U_A Y A,\quad
 U_A(Y-x),\quad U_A(Y-x)Y .
\]
At cost at most six their scalar densities against \(\beta\)
are \(M,yM,\mathcal J(yL),(y-x)L,y(y-x)L\). Their determinant
on \(y,\ldots,y^5\) is \(a^6x(x-a)/5529600\). If \(x=0\)
replace the last by \(VY(Y-v)(Y-w_*)\) (also supported
through 11), giving \(-a^6vw_*/2764800\ne0\).
Both are in the [exact shared replay](erk12-seventh-phase-raw17-living11.py).
Thus \(\int y^2P(y)q(y)=0\) for every \(q\in P_4\) for
its true model \(P\). The literal anchor gives \(P(1)=0\),
so test \(q=P/(y-1)\) to get \(P=0\) by the fixed-interval
Gram. The column is then pure, and the actual \(F_7\)
injection above proves the \(E_5\) injection.

In units of the first retained clock, write the six true
seeded proper labels \(1,r,s,d,e,f_0\). The calibrated
\(F-\omega\) vanishes through the fourth by its Hermite
commuting identity (also at the critical third clock).
Subtract a multiple of \(X(X-1)(X-r)(X-s)(X-d)\) to
clear the fifth (\(e\) distinct and seeded). Its true
grade-five lift, clearing the \(U\)-pivots, is \(r_0\)
zero through 10; the nonzero head coefficient makes
it nontrivial. The actual \(E_5\) injection gives
\(r_{0,11}\ne0\). The genuine \(D r_0\in F_7\) is zero
through 11 by strictness and hence identically zero.
Its physical 12 read is
\((Y_{11}-Y_{12})A_{12,11}r_{0,11}\), proving their
proper-clock repeat. Both cannot live by distinctness;
both raw would give a local anchored raw \(W\)-neutral
contrast outside the four cleared pivots. It would be
in \(U\): the raw kernel is \(U+wP_1\) by the actual
six head pools and independent proper raw \(\sigma\),
and a local vector has zero affine head multiplier
on five other labels. Thus exactly one lives.

Now \(Z=(Y-f)r_0\) is zero through 12. The actual zero
\(A_{14,13}\) makes \(AZ\) and \(DZ\) zero through 14.
The genuine \(DZ\in F_8\) has four true \(bP_3\)
moments and at most four distinct living suffix reads,
so Vandermonde kills them all, including terminal.
Then \(hP_1\) kills the active raw pole member and
possible raw 17. This gives \(DZ=0\) on the original
tableau. Each measured guard of the subsequent repeat
exclusion has now been obtained without a seventh
comparison.

## The distinct eight-living phase with a raw literal origin

Keep the exact same physical-tail and pure-space hypotheses
but now literal origin is raw. The grade-six invariant debit
gives the six-dimensional \(V=U+wP_1(C)\) inside the
anchored raw \(W\)-kernel: \(w\) is anchored and \(Cw\notin F_5\).
There are ten anchored raw axes, so \(W\) has rank at most
four there. The six nonzero \(h\)-head pools are all anchored
raw, hence \(hP_3\) already has rank four on these axes.
The restriction of \(\sigma\) is therefore a marked \(h\)-row;
the five offpole active raw labels force its polynomial
to be zero. A nonzero local zero-sum \(\sigma\), with no
anchored raw read and at most one living site per clock,
must join literal origin to a living numerical-zero site.
Its late support is on the actual matched 15/16 pole.
Therefore the original reflected pole is \(a=1\).
The anchored raw member of the pole has nonzero \(h\)
but zero \(\sigma\); in particular the pole's \(h\)-label
survives genuine late-\(\sigma\) deletion.

The preceding original ingress argument applies with these
adjustments. The weighted cutoff uses \(a\ne0\), not
\(a\ne1\). Replace the late living zero via its true
\(\sigma\) relation to the earlier literal origin in the
grade-six comparison. Literal origin retains seed one
because \(U\) is anchored and the deletion is late; this
does not use \(b_1\). Along with terminal, the living
numerical zero leaves six proper living sites. The
same six paid proper-label indicator tests through physical
11 and the raw \(U\) pivots give exactly the same six
seeded proper slots, and the same true fork. The five
supported densities still test \(P(1)=0\) at the **literal
stage anchor**, which does not depend on its zero weight.
For the both-raw repeat guard the anchored raw kernel is
again \(V\), now by rank \(10-4=6\). The exact \(F_7\)
and \(DZ\in F_8\) suffix proofs used only at most four
distinct living suffix nodes (their true \(bP_4\) and
\(bP_3\) tests, respectively), so cover a numerical-zero
living pole as well. This proves the actual proper
one-living 11/12 repeat and \(DZ=0\) in the raw-origin
case, not a transported seventh-order relation.

Use the common tap below, whose actual coefficient
identity, marked support tests and divisions require
\(a\ne0\) and distinct \(a,f,v_*,w_*,u,t\), not that
\(a\ne1\). This portion precedes and does not need
the endpoint pencil. It gives \(G=0\) on original
reads for either placement. At \(a=1\) the primitive
positive-leading normalization of \(-G/f\), \(f\ne0\), is
\[
 1332f^6-4312f^5+5578f^4-3675f^3+1494f^2-217f+10.
\]
The [shared exact replay](erk12-seventh-phase-raw17-living11.py)
finds Sturm signs \((+,-,+,+,+,-,-)\) at minus infinity and
\((+,+,+,-,+,+,-)\) at plus infinity, three variations
each. There is no real zero. This separately excludes
the raw-literal-origin distinct eight-living case under
the stated actual rank-one phase hypotheses.

## A reflected pole cut in the guarded eight-living phase with raw stage 17

**Scope.** Keep the actual real width-19 aligned order-12
rank-sixteen late-localized phase, \(W=hP_3+\mathbb R\sigma
=\operatorname{Ann}E_6,\ L_4=hP_2=\operatorname{Ann}E_7\),
exactly six active h-labels, a rank-one wholly raw fifth and
exactly eight living stages at pairwise distinct clocks, including
the literal origin and terminal. Use the true physical 15/16 inlet above, with
\(a=Y_{15}=Y_{16}\) proper. In the original physical
11/12 repeat subchart, keep the following measured ingress:
\(f=Y_{11}=Y_{12}\ne a\) is proper, \(A_{14,13}=0\);
a true \(r_0\in E_5\) with nonzero scalar model starts at 11;
and \(Z=(Y-f)r_0\) satisfies \(DZ=0\),
\(D=AY-YA-A^2\). The true \(\beta\)-row
\(U_A=VA=\beta\,y(y-a)^2/4+hP_2\) is supported through
12 as in the weighted cutoff, and \(Y_{13},Y_{14}\)
are distinct from each other and the three initial tail labels.
Here no grade-seven reconstruction or ordinary-order claim for
a comparison is made. These are *original-data ingress
guards*, not conditions inferred merely from an endpoint fit.

**Result.** If physical 17 is raw, then physical 15 is raw,
16 lives, \(Y_{18}=a/2\), and \(d_1<a<2d_5,\ a\ne1\),
where \(d_1<\cdots<d_5\) are the proper roots of \(D_5\).
The final common tap below excludes its remaining interior under the
one-living repeat ingress.

### The original support and the extra four-node moment

Write \(v_*=Y_{13},w_*=Y_{14},t=Y_{18}\). Strictness
gives \(Z=0\) through 12 and \(AZ=0\) through 14.
The three independent \(hP_2\) tests on the distinct
late labels \(a,Y_{17},t\) give \(S=AZ=\delta v+\chi
e_{19}\) with the actual late contrast \(v\) from the
[physical inlet](#exact-physical-inlet-at-15). In particular
\(Dv=0,\ \beta v\ne0,\ v_{15}\ne0\).

Let \(P(y)=(1-y)R(y)\), \(R\in P_4\), be the true
scalar model of \(r_0\) in reflected coordinates, and
\(m_j=\int_0^1 y^j P(y)\,dy\). Put \(L=y(y-a)^2/4\),
\(\mathcal JQ=y^{-1}\int_0^y tQ(t)\,dt\).
The original rows \(U_A(Y-f),\,U_A(Y-f)Y,\,
(U_A A)(Y-f),\,U_A A^2\) are supported through 10.
Their \(\beta\)-densities are
\((y-f)L,\ y(y-f)L,\ (y-f)\mathcal JL,\ \mathcal J^2L\),
of true absolute grades \(5,6,6,6\); their paid tests on
\(r_0\) are zero. The four independent equations on
\((m_2,\ldots,m_6)\) have the projective solution
\[
\begin{split}
 (m_2,\ldots,m_6)=\big(&a^2(a-2f)(a^2+2af-2f^2),\
 a^3 f(a^2-10af+6f^2),\\
 &-2a^4 f^2(7a-4f),\ -10a^5 f^2(2a-f),\
 -5a^6 f^2(5a-2f)\big).
\end{split}
\]
This is the signed-minor vector of the four densities;
its last two entries cannot both vanish. The moment map
from \(R\) is the positive Gram of \(y^2(1-y)\);
the nonzero model permits the displayed scaling. Hence
\[
 F:=\beta S=(m_3-fm_2)/2
   =-a^2 f^2(5a^2-6af+2f^2)<0.
\]
The sign is a choice of model scale, not a sign restriction
on stage weights. In particular \(S_{15}\ne0\).
The genuine marked primitives for \(Z\in E_6\) give
\(bY^jS=bY^{j+1}Z/(j+1)=a^{j-1}F\) for \(1\le j\le4\).
Thus \(bY^2 q(Y)Z=F[2q(a)+a q'(a)]\) for \(q\in P_3\).
Taking \(q=(Y-a)\) times the hull of at most two
contributing offpole labels shows that at least three
of 13,14,17,18 live with nonzero \(Z\)-reads. Thus
when 17 is raw, 13,14,18 all live.

Set \(X=Y-a\). From \(DZ=Dv=0\),
\(AXZ=\delta Av-a\chi e_{19}\) and
\((X+A)AXZ=a^2\chi e_{19}\). Therefore
\(Q=D(XZ)=AX^2Z-a^2\chi e_{19}\) is true \(F_9\),
supported from 15. At 15 only the 13/14 donors enter;
the zero \(AXZ\)-read and nonzero \(S_{15}\) give
\(Q_{15}=-(v_*-a)(w_*-a)S_{15}\ne0\).
If 15 lived, the only living suffix sites would be
the three distinct clocks at 15,18,19; the paid
\(bP_2 Q=0\) would kill their reads. Thus 16 lives.
Test the genuine weighted primitive \(Av\) with
\((Y-a)(Y-t)\) on its two weighted living reads 16,18.
It gives \(0=(\beta v)a^2(2t-a)/12\), hence \(t=a/2\).

Put \(G_4=(y-v_*)(y-w_*)(y-a)(y-t)\) and
\(I_1=m_2-fm_1\). The paid \(bYG_4(Y)Z=0\)
(grade \(5+6=11\)) follows from the above support.
Applying the marked moment to
\(q=(G_4-G_4(0))/y\) therefore yields
\(0=G_4(0)I_1+F[G_4'(a)-G_4(0)/a]\), or
\[
       \frac{H}{F}=\frac{(a-v_*)(a-w_*)}{v_*w_*},
                \qquad H=F-aI_1.                 \tag{1}
\]
The true fixed-interval Jacobi orthogonality also gives
\(m_1=20m_2-120m_3+300m_4-330m_5+132m_6\)
by \(\int y(1-y)R(y)D_5(y)\,dy=0\).

### The reflected Jacobi frame

All h-pools separately vanish at six labels and the true
one-clock \(\sigma\) kills every indicator, so \(I_0\in E_6\).
Its degree-six scalar model in physical clock \(x\) is
\((1-42b_1)L_6-42b_1(1-x)D_5\), by anchor and the
six ordinary moments. Both this model minus \(I_0\) and
\(\tau=xD_5-e_{19}/(42b_{19})\) are pure and anchored.
Their traces on the seven nonorigin living clocks belong
to the same one-dimensional six-moment kernel. The terminal
trace of \(\tau\) is nonzero, since six distinct proper
living clocks cannot all be roots of \(xD_5\). If
\(1-42b_1=0\), the first trace is zero at terminal and
hence everywhere, making its degree-six model vanish at
seven distinct labels despite its nonzero anchor. Thus
after subtracting a multiple of \(\tau\) and reflecting,
the six proper living clocks are roots of a nonzero
pencil \(L_6(y)+\ell(y)D_5(y)\), \(\ell\) affine.
In particular neither \(a\) nor \(t=a/2\) is a root of
\(D_5\), by coprimality of \(D_5,L_6\).

Use \(L_6=(7y-7/2)D_5-\tfrac52D_4\), with both
\(D_j\) orthogonal for \(y(1-y)\). Subtracting the affine
interpolant at \(a,t\) shows that the four other roots
are the zeros of
\[
  D_5(y)\sum_{i=1}^5
    \frac{\rho_i}{(a-d_i)(a/2-d_i)(y-d_i)},\qquad
  \rho_i=D_4(d_i)/D'_5(d_i)>0 .
\]
The residue sign is strict interlacing of the consecutive
orthogonal polynomials with positive leaders. If \(a<d_1\)
or \(a>2d_5\), all displayed residues are positive, so
there is one root in each successive \(D_5\)-interval
(the rational part decreases from \(+\infty\) to
\(-\infty\)). Those four roots include \(f,v_*,w_*\).
The explicit \(D_5=(2y-1)[66u^2-18u+1]\), \(u=y(1-y)\),
gives \(1/12<d_1<17/200,\ d_2>1/4,\ d_5>7/8\).
Sorting only the two numerical values, not their stages,
we have \(v_*>1/12,\ w_*>1/4,\ 1/12<f<1\).

* For \(a=-A<0\), the right side of (1) is less than
  \(B=(1+12A)(1+4A)\).
* For \(a>2d_5>7/4\), it is less than
  \(B=(12a-1)(4a-1)\).
* For \(0<a<d_1\), normalizing the residues by the first
  makes each later ratio decrease with \(a\) from \(a=0\).
  At \(y=1/5\in(d_1,d_2)\) the later denominators are
  negative, so the normalized rational part is at least
  its value at \(a=0\), whose sign is that of
  \((D_4/D_5+1+6y)/y^2=6760/357>0\).
  The first of the four roots is therefore greater
  than \(1/5\). With \(a<17/200\) all factors are
  positive and the right side of (1) exceeds
  \(B=(1-5a)(1-4a)\).

The [finite exact coefficient check](erk12-seventh-phase-raw17-pole.py)
gives \(H/F>B\) in each of the first two ranges and
\(H/F<B\) in the third. It clears positive denominators
and uses \(F<0\) in the cofactor scale. This contradicts
(1) in all three ranges. The endpoints \(a=0,1\)
are already forbidden by properness, and \(a=2\) would
give \(t=1\), a second living numerical zero. The values
\(a=d_1,\,2d_5\) are forbidden by the pencil and
\(D_5,L_6\) coprimality.


## One actual tap excludes both placements of the guarded raw-17 repeat

Use the measured one-living 11/12 repeat of the preceding chart
and the genuine \(V\) of its weighted cutoff (cost three, density
\(\beta(y-a)(y-a/2)\), supported through physical 14), with
\(U_A=VA\). Write \(u=Y_{17},t=Y_{18},v_*=Y_{13},w_*=Y_{14}\).
The common tap below uses only the actual cutoff, the proper
living/raw pole pair, and the reverse label census: the six
labels \(a,u,t,v_*,w_*,f\) are distinct and \(t,\beta_{18}\ne0\).
In particular it does not require \(u\) raw or \(t=a/2\) until
the final raw-17 elimination.

### A placement-independent original tap

The cost-three residual is in \(hP_1(Y)\): \(L_3\subset L_4=hP_2\)
and its \(Y\)-mark is in \(L_4\), ruling out a quadratic term
at six active labels. The measured sixth distinct active read
at physical 12 makes all five later labels, in particular
\(u,t,v_*,w_*\), active for \(h\). At the raw stage of the
pole \(a\), \(V\) and \(U_A\) vanish and the \(h\)-read is
nonzero by the inlet. Therefore, for a
constant \(\mu\) and affine \(R_1\),
\[
 V=[\beta(Y-a/2)+\mu h](Y-a),\qquad
 U_A=\beta L+h(Y-a)R_1(Y).
\]
The polynomial \(D_2(y)=4(y-a/2)R_1(y)-\mu y(y-a)\)
vanishes at \(u,t\) by the zeros of both rows there. At a
raw read the two zeros instead give \(\mu=R_1(u)=0\).
It is nonzero: if \(\mu\ne0\), test \(a/2\); otherwise
\(R_1\ne0\) from \(U_A=0\) at 18 and \(\beta_{18}L(t)\ne0\).
Thus \(D_2=\delta(y-u)(y-t)\) with \(\delta\ne0\), and
\(2aR_1(a)=D_2(a)\ne0\).

Put \(B(y)=(y-v_*)(y-w_*)\), \(J_4(y)=(y-u)(y-t)B(y)\),
\(M=\mathcal J L,\ Q_0=M/y\), and
\(c_0=R_1(a)Q_0(a)/J_4(a)\ne0\) (here \(Q_0(a)=a^3/120\)).
The genuine \(U_A A=\beta M+hR_3+c_*\sigma\) is supported
through 11: the correction is in \(\operatorname{Ann}E_6\)
by the weighted primitive and \(hP_2 A E_6=0\).
The \(\sigma\)-term is zero off the pole. At the four offpole zeros \(u,t,v_*,w_*\), a living read
gives \(R_3=4R_1Q_0/(y-a)\) from \(U_A=U_A A=0\);
at a raw read both \(R_1,R_3\) are zero. Interpolation gives
\[
 R_3(y)=4\,[R_1(y)Q_0(y)-c_0J_4(y)]/(y-a).
\]
This is a polynomial. Define
\[
 q(y)=\frac{4(y-a/2)B(y)-\delta Q_0(y)/c_0}{y(y-a)}.
\]
At any offpole nonzero clock the two coefficients of \(\beta,h\)
give the identity of reads
\[
 V B(Y)-U_A q(Y)
    =(U_A A)\frac{\delta(Y-a)}{4Yc_0} .
\]
Indeed the \(\beta\)-coefficient on the left is
\(\delta(y-a)M/(4yc_0)\); the \(h\)-coefficient is
\(\delta[R_1Q_0-c_0J_4]/(yc_0)\) by \(D_2 B=\delta J_4\).
In particular it holds at physical 12, where the right side
is zero, without dividing by either its \(h\) or \(\beta\) read.

The true rows \(U_A\) and \(VB(Y)\) are supported through 12
(the mark kills 13 and 14), so each sees only the physical
12 read of \(Ar_0\), namely \(A_{12,11}r_{0,11}\).
The paid tests cost \(4+6\) and \(5+6\). Put
\(K_3^\#=(y-a/2)B(y)\) and \(G_4^\#=(y-a)K_3^\#\).
Their scalar tests are
\[
 \int yP\mathcal JG_4^\#=q(f)\int yPM,\qquad
 q(f)=\frac{f-a}{L(f)}\left[
 K_3^\#(f)-K_3^\#(a)\frac{Q_0(f)}{Q_0(a)}\right].
\]
The second equality follows from \(\delta/(4c_0)=K_3^\#(a)/Q_0(a)\)
by \(D_2(a)=2aR_1(a)\). Also \(V B(Y)Z=0\) by support,
and its correction is in \(hP_3\), killing true \(Z\in E_6\).
The same Hermite calculation as in (1), now with the
artificial root \(a/2\), gives \(S_*=v_*+w_*=a+(I_1/F)W_*\)
with \(W_*=v_*w_*\ne0\). No clock is assumed at that root.

In the cofactor scale with common \(a^2\) removed, write \(I=I_1\).
The replay gives \(\int yPM=a^4f(a-f)/12\). Expanding the
difference of the two tap tests after multiplying out \(q(f)\)
gives
\[
 \int yP\mathcal JG_4^\#+\tfrac{a^4}3
   [K_3^\#(f)-K_3^\#(a)f(6f^2-15af+10a^2)/a^3]
 =-\tfrac{a^2}{12}\{af A_*(S_*-a)+C_*W_*\},
\]
where \(A_*=-20a^2+29af-12f^2\) and
\(C_*=-a^3+22a^2f-30af^2+12f^3\). Hence at either living
placement the actual necessary equation is
\[
                      G=F C_*+af I A_*=0 .
\]

### Exact elimination when stage 17 is raw

Now \(t=a/2\) is an actual clock by the preceding raw-17 cut.
In the reflected endpoint pencil, interpolate \(L_6/D_5\)
at \(a,t\), which are not \(D_5\)-roots. Let
\(K=k_4y^4+\cdots+k_0\) be the primitive integer scaling of
\[
 \frac{(a-t)D_5(a)D_5(t)L_6(y)
 -[L_6(t)D_5(a)(a-y)+L_6(a)D_5(t)(y-t)]D_5(y)}
 {a(y-a)(y-t)} .
\]
It has roots \(f,g,v_*,w_*\), so \(k_4\ne0\). For
\[
 S_n=-(k_3+k_4f),\qquad T_n=k_2+k_3f+k_4f^2,\qquad
 P_n=-(k_1+k_2f+k_3f^2+k_4f^3),
\]
Vieta gives \(S_n=k_4(g+S_*),\ T_n=k_4(gS_*+W_*)\),
\(P_n=k_4gW_*\ne0\). From \(S_*=a+(I/F)W_*\) one gets
\[
 k_4Fg^2-(S_n-ak_4)Fg+IP_n=0,\qquad
 ak_4Fg^2+(IP_n-T_nF)g+FP_n=0.
\]
With \(E=aI-F,\ D_n=a(S_n-ak_4)F+IP_n-T_nF\),
subtracting \(a\) times the first equation from the second
gives \(D_n g=EP_n\). By (1),
\(E=-F(a-v_*)(a-w_*)/W_*\ne0\), so \(D_n\ne0\).
Substitute and divide \(P_n\) to obtain
\[
 B_*=k_4FE^2P_n-(S_n-ak_4)FE D_n+I D_n^2=0 .
\]
Then \(K(f),G/f,B_*\) vanish, with bidegrees at most
\((8,4),(8,6),(31,18)\) in \(a,f\); \(G/f\) is integral
and \(f\ne0\). The [exact modular replay](erk12-seventh-phase-raw17-living11.py)
checks the formal Sylvester norms with \(K(f)\). Modulo
1009 they attain their degree bounds 80 and 268 and have
gcd 1. Since the first norm retains its degree, any common
rational factor would retain its degree too, impossible.

Thus stage 17 must live in this guarded one-living 11/12
repeat. The tap is a necessary condition in the complementary
phase; the next cut uses it to exclude its raw-16 part.
For the historical separate tap proofs and older exact checks,
see the pinned revisions 236c53a104e48723dc978e2ed43d4fb7f408ef76
and 88a9c7375187119895107af14806ea820323c94b.


## The guarded live-17 repeat also requires physical 16 living

Keep the original weighted cut, measured one-living 11/12
repeat and the all-six seeded prefix (core pivots 2,3,4,6;
first six retained proper labels at 5,7,8,9,10,11). With
17 living, suppose 16 raw and hence 15 living. The Hermite
support guard above requires at least three living reads among
13,14,17,18. Thus **two raw 13/14 are already impossible**
since 18 lives; only both living or exactly one raw remain.
The six active labels are still \(a,f,v_*,w_*,u,t\).
No late raw-stage tap is read as a scalar value.

The actual \(Av_0\) weighted reads are now only at 17 and 18
with labels \(u,t\) (16 raw, terminal reflected zero, and
strictness gives zero through 15). Its three true inlet
moments tested against \((Y-u)(Y-t)\) give
\[
                   3a^2-4a(u+t)+6ut=0.                 \tag{4}
\]
Use the common necessary equation \(G=0\) and
\(v_*+w_*=a+(I/F)v_*w_*\) without any restriction on the
living 11/12 placement. Set \(B_0=2af A_*\),
\(r_n=-2C_*,\ s_n=3f A_*\). Then \(B_0\ne0\)
(\(a,f\) are proper and \(A_*\) has negative discriminant),
and the pair sums satisfy
\[
       v_*+w_*=a+(r_n/B_0)v_*w_*,
       \qquad u+t=3a/4+(s_n/B_0)ut .                  \tag{5}
\]
The endpoint pencil uses the same actual indicators and
eight distinct living clocks, not their late physical
order. Interpolating it at its proper roots \(a,f\) gives
the quartic \(K_{af}=k_4y^4+\cdots+k_0\) on the other
four proper living labels. Its formula is the preceding
one for \(K\) with \(t\) replaced by \(f\), and \(a-f\)
in place of \(a\) in the denominator (scalar normalization
only). The divided factors are exact polynomial factors;
\(a,f\) are distinct, not \(D_5\)-roots, \(k_4\ne0\),
and the coefficient bidegrees are at most \((4,4)\).

### Two numerical pairs

If both 13 and 14 live, the roots of \(K_{af}\) are
\(v_*,w_*,u,t\). The same numerical case applies if one
of 13/14 is raw but its label is the remaining earlier
proper living label \(g\). With \(W_*=v_*w_*, Q_*=ut\),
the first and third Vieta equations in (5) give
\[
 \begin{split}
 4k_4r_n W_*+4k_4s_n Q_*&=X_1=B_0(-4k_3-7ak_4),\\
 3ak_4 B_0 W_*+4ak_4 B_0 Q_*&=X_3=-4[B_0k_1+(r_n+s_n)k_0].
 \end{split}
\]
Set \(D=4aB_0k_4(4r_n-3s_n)\),
\(W_n=4(aB_0X_1-s_nX_3)\), \(Q_n=4r_nX_3-3aB_0X_1\).
Thus \(DW_*=W_n,\ DQ_*=Q_n\), **without dividing by \(D\)**.
The fourth and second Vieta coefficients give
\[
 \begin{split}
 H_1^0&=k_4W_nQ_n-k_0D^2=0,\\
 H_2^0&=D(4B_0^2k_2-3a^2B_0^2k_4-4r_ns_nk_0)
   -k_4[(4B_0^2+3aB_0r_n)W_n+10B_0^2Q_n]=0 .
 \end{split}
\]
The replay divides exactly by \(f A_* k_4\) and
\((af A_*)^2 k_4\) respectively, all nonzero. The two
formal Sylvester norms against \(G/f\) have modular gcd \(a^{36}\);
the second exact norm has degree 133, valuation 36 at
\(a=0\), and retains its degree modulo 1009. After its
guarded division by \(a^{36}\), the coprime modular
reductions exclude this numerical case.

### One raw 13/14: determine one quartic root

Write \(z\) for the raw label and \(l\) for the living
label of 13/14. The quartic now has roots \(l,g,u,t\),
where \(g\) is the earlier proper living label.

* **11 living, 12 raw.** The genuine \(E_6\) indicator at
  \(f\) minus its chronological \(U\)-interpolant has read
  1 at 11 and no other read on the support of \(U_A A\):
  all four pivots are cleared and the six early retained
  labels are distinct. The true grade-five row gives
  \((U_AA)_{11}=\beta_{11}M(f)\). Acting on \(r_0\) gives
  \(\int yPM=\beta_{11}M(f)P(f)\), since 11 lives.
  Ordinary quadrature and \(P(g)=P(1)=0\) leave the
  \(a,l,u,t\) sum when this \(f\)-term is subtracted.
  Interpolate \(Q_0/(y-f)\) on those four labels as
  \([Q_0(y)-Q_0(f)G_l(y)/G_l(f)]/(y-f)\), where
  \(G_l=(y-a)K_l,\ K_l=(y-l)(y-u)(y-t)\). The true
  Hermite test on \(Z\) has zero value there. Using
  \(2Q_0(a)+aQ_0'(a)=0\) yields
  \(K_l(a)/K_l(f)=Q_0(a)/Q_0(f)\). Thus
  \[
    [Q_0(a)K_{af}(f)-Q_0(f)K_{af}(a)]g
       =aQ_0(a)K_{af}(f)-fQ_0(f)K_{af}(a).
  \]
  The left coefficient is nonzero: otherwise the
  right side is \((a-f)Q_0(a)K_{af}(f)\ne0\).
  This route does not suppose \(U_{12}=0\).

* **11 raw, 12 living.** Use the actual anchored raw \(W\)-kernel
  \(U+wP_1(C)\) from the indicator argument: the four \(h\)-marks
  on six effective raw head pools and the independent proper
  pole \(\sigma\)-read have rank five on eleven anchored raws.
  Any local member is in \(U\) by its five off-label pools.
  The [four-core calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md)
  has disjoint indicator masks in the four-dirty case. In the
  one-dirty case \(U=\langle d,u_c,Cu_c,C^2u_c\rangle\),
  \(u_c=Ad\) has exactly three support labels (pivots 3,4,6;
  invariance and \((u_c)_2=0,\ d_2\ne0\) give the upper bound).
  The raw \(u_c^{\odot2}\) is in \(U+wP_1(C)\), and its
  three-label support clears the affine head multiplier.
  Row two clears \(d\), so \(u_c^2=u_cP_2(C)\) fixes its
  nonzero amplitude on each label. The local \(d\,u_c\in F_5\)
  belongs to \(U\); row 2 then the clean matching pivot show
  \(d\,u_c=0\). Thus these four masks are also disjoint.
  The nonzero seed at 11 implies \(U_{11}=0\): an earlier
  mask pivot would otherwise clear its constant seed.

  For \(u_0\in F_3\), the actual \(r_0\odot u_0\in F_8\)
  is supported only at raw 16 and the raw \(z\)-read.
  The true \(hP_1\) tests kill both. The coefficient of the
  fifth head in \(r_0\) is nonzero (without it the scalar
  model vanishes at the first five seeded proper reads and
  the origin). Its pool at \(z\) therefore does not vanish,
  and only the raw \(z\)-read can contribute. So \(r_{0,z}\ne0\),
  \(F_3|_z=0\), and its invariant hull \(U|_z=0\).
  A second active raw at \(z\) would give a local anchored
  \(W\)-neutral contrast reading at \(z\), contrary to this
  vanishing. Its zero \(h\)-pool now requires a living mate.
  This is \(g\) or literal origin with reflected label 1.
  The former is the two-pair case already excluded. For
  \(z=1\), (5) gives \(l=B_0(a-1)/(B_0-r_n)\), with
  nonzero denominator since \(B_0(a-1)\ne0\).

### One residual triple test

In either of the remaining one-raw placements, the preceding
equations give a true root \(n/d\) of \(K_{af}\) with
\(d\ne0\) (it is \(g\) for living 11 and \(l\) for living 12).
The other three roots include \(u,t\). Let their elementary
symmetric coefficients be \(\Sigma_3/(k_4d)\),
\(\Lambda_3/(k_4d^2)\), \(\Pi_3/(k_4d^3)\) from synthetic
division. For their shifts \(x_i=3y_i-2a\), one pair
satisfies \(x_i x_j=-a^2/2\) by (4). The clearing form
of \(\prod_{i<j}(x_ix_j+a^2/2)=0\) is
\[
       8P_N^2+4a^2S_N P_N d^2+
          2a^4k_4L_Nd^4+a^6k_4^2d^6=0 ,
\]
where \(S_N,L_N,P_N\) are the shifted symmetric numerators
with denominators \(k_4d,\ k_4d^2,\ k_4d^3\). This one
test and \(d^4 K_{af}(n/d)=0\) give both exact checks.

The [shared replay](erk12-seventh-phase-live17-raw16.py) uses
\(G/f\) for all three norm pairs. For the origin mate, its
first integer norm has degree 200 and exact \(a\)-valuation 72;
the modular gcd is \(a^{72}\). For the living-11 root,
remove \(f-a\) from numerator and denominator and divide the
first polynomial exactly by \(K_{af}(a)K_{af}(f)\), both
true units. Its first integer norm has degree 308 and exact
\(a\)-valuation 48; the modular gcd is \(a^{48}\). In
each test the first norm retains its degree modulo 1009.
Removing its exact power of \(a\ne0\) leaves coprime
modular reductions, so no common real zero survives.
No specialized degree drop is thrown out.

Thus in the measured repeat, stage 17 lives and physical
16 must also live. The following further cut concerns the remaining
live-16 phase; the unrestricted ERK12 interval is unchanged.


## In the guarded repeat at least one of 13 and 14 is raw

Retain the measured all-six prefix and common actual tap.
By the preceding cuts, 16 and 17 live. Suppose 13 and 14
also live. Then the six proper living labels are exactly
\(a,f,v_*,w_*,u,t\); the affine endpoint pencil and \(K_{af}\)
are the same exact frame as above, with its quartic roots
\(v_*,w_*,u,t\). Neither living 11/12 placement is assumed.
For the arithmetic below abbreviate \(v_*,w_*\) to \(v,w\).
Use the true common equations \(G=0\) and
\(v+w=a+(I/F)vw\). Here \(F\ne0\) and
\(1-aI/F=(a-v)(a-w)/(vw)\ne0\); the definite \(A_*\) is
nonzero since \(a\ne0\). The calculations are in the existing
[exact replay](erk12-seventh-phase-live17-raw16.py) with
\(\texttt{--live16-both}\), leaving its default raw16 mode unchanged.

Let \(W_*=vw,\ b_0=af A_*,\ r_n=-C_*,\ h_n=b_0-a r_n\).
These are auxiliary scalars, not original weights. Thus
\(r=I/F=r_n/b_0\), and \(b_0h_n\ne0\).
Set \(c_j=(-1)^j k_{4-j}/k_4\), \(1\le j\le4\), and
\(D_0=-k_3-ak_4\). The other pair sum is \(c_1-a-rW_*\)
and other product \(c_4/W_*\). The second and third Vieta
equations give a quadratic and a cubic in \(W_*\):
\[
 \begin{array}{lll}
 q_2=b_0k_4h_n,&
 q_1=b_0^2(aD_0-k_2)-r_n^2k_0-b_0r_nk_1,&
 q_0=b_0h_nk_0,\\
 t_3=-r_nk_4,&t_2=b_0D_0,&t_1=r_nk_0+b_0k_1,\quad
 t_0=ab_0k_0 .
 \end{array}
\]
Indeed the cubic before clearing is
\(-rW_*^3+(c_1-a)W_*^2+(r c_4-c_3)W_*+a c_4=0\);
subtract \(r\) times this cubic from the cleared second
Vieta equation to get the displayed quadratic (first in
rational coefficients, then clear denominators). Define
\[
 L=t_3(q_1^2-q_2q_0)-t_2q_1q_2+t_1q_2^2,\qquad
 M=t_3q_1q_0-t_2q_2q_0+t_0q_2^2 .
\]
The nondivided cubic pseudo-remainder is \(LW_*+M=0\),
so \(E=q_2M^2-q_1LM+q_0L^2=0\), with no division by \(L\).
The replay divides \(E\) exactly by
\(q_2^2 a^2 f^2 k_4 A_*^2 k_0\) before taking its primitive part
\(E_0\); each removed factor is a true nonzero number.
Write \(G_0=\operatorname{prim}(G/f)\) (integral before
normalization). Thus \(G_0,E_0\) have an actual common
finite \(f\)-root and their integer \(f\)-resultant vanishes.
The replay computes its exact degree 384 and exact
\(a\)-valuation 108; remove this factor since \(a\ne0\).
The residual primitive polynomial \(R(a)\) has degree 276.

### A good place checks the actual first-two calibration

\(R\) is irreducible over the rationals by exact modular
factor degrees: it retains degree at primes 19 and 29,
with respective factor degrees \((7,36,233)\) and
\((17,259)\), counting multiplicities. The two subset-sum
sets intersect only in 0 and 276. A proper primitive
rational factor would retain its degree at both primes,
contradiction. The replay uses finite-field factorization,
not numerical factorization.

Modulo 79 the polynomial \(R\) retains its degree and
has the simple root \(a=34\). Because \(R\) is irreducible,
use the place of the actual \(a\)-field that sends \(a\)
to the integral lift of 34 (Hensel at the simple root),
and extend it to the field of \(f\) and the clock roots.
This extension is legitimate: \(G_0(a,f)\) is nonzero in
\(f\), its leading \(f\)-coefficient a unit at this place,
so \(f\) is algebraic and integral there. Both \(G_0\)
and the already exactly divided integer polynomial \(E_0\)
reduce to polynomials whose monic gcd is \(f-51\).
Thus \(f\) reduces to 51. The quartic \(K_{af}\) now has
unit leading coefficient and splits simply at
\(7,8,49,68\), so all four actual roots are integral and
reduce distinctly to this list. The exact divisions
forming \(E_0,R\) happened in characteristic zero, not
in the residue field. The replay checks the leading
coefficients and reductions explicitly (the leading residues of
\(G_0\) in \(f\) and \(K_{af}\) in \(y\) are 30 and 40).

The early labels are actual, not fitted endpoint nodes.
For each of the six proper living labels \(y\), take its true
\(E_6\) clock indicator and clear the four \(U\) pivots by its
clock-local interpolant. Its living \(\beta\)-read is unchanged.
The true \(U_A A\) test on this column is the nonzero
\(\beta_i M(y)\), supported through 11. As in the
[paid all-label cut](#six-required-prefix-labels-from-one-paid-moment),
the cleared pivots and clock locality force a seeded retained
read at that label. There are exactly six positions \(5,7,8,9,10,11\),
so all six proper living labels occur there, with \(f\) sixth.

It remains to use the actual first-two head ratio. The true \(r_0\)
has zero reads on the first five retained seeded rows
and nonzero coefficient of the fifth head: without that
coefficient its original degree-five model would vanish
on those five distinct proper labels and at the origin.
In the chronological comparison a scalar polynomial
reads as seed times that polynomial, and the \(U\) part
projects to zero. Therefore at the first two retained
labels \(y_A,y_B\) the calibrated head ratio is exactly
\(P(y_B)/P(y_A)\), with both nonzero. The true four-core
calibration (first retained physical 5,7) gives
\(P(y_B)=\varrho^3(6\varrho^2-15\varrho+10)P(y_A)\) with
\(\varrho=(1-y_B)/(1-y_A)\). The early labels are distinct among
\(a,v,w,u,t\), since \(f\) is sixth in the actual seeded
prefix. This uses only the common true comparison
through grade six.

Use the integer primitive scaling of the cofactor
polynomial \(P(y)=(1-y)R_4(y)\), reconstructed by the Gram
matrix \(1/((i+j+3)(i+j+4))\) from \(m_2,\ldots,m_6\).
The real projective scale cancels before taking the
residue, so no unknown tableau coefficient is claimed
algebraic. Cross multiply the necessary calibration
with \(X=1-y_A,\ Y=1-y_B\):
\[
        P(y_B)X^5-P(y_A)Y^3(6Y^2-15XY+10X^2)=0 .
\]
The integer cofactor polynomial reduces at
\((a,f)=(34,51)\) to readings \(64,71,2,58,39\) on the
ordered list \(34,7,8,49,68\).
None of the twenty ordered distinct pairs has a zero
cross-multiplied read; their product is 63 modulo 79. This
contradicts the true first two head readings at the chosen place. All five labels
also stay distinct from one; no illegal division occurs
in the test.

Thus in the measured live16/live17 repeat exactly one of
13 and 14 must be raw: both raw are excluded by the paid
Hermite support guard, and both living by this test. The
next check treats the guarded one-raw phase.


## The last one-raw live16 inventory

Keep the same measured repeat and all-six seeded prefix. With
16 and 17 living, 15 is raw because it shares the clock of 16;
exactly one of 13/14 is now raw. Let \(z\)
be its label, \(l\) the other label of 13/14, and \(g\) the
earlier proper living label. The six proper living labels
are \(a,f,l,g,u,t\). They occupy the six earlier seeded
positions by the same paid indicator test, so the actual
first two have distinct labels among \(a,l,g,u,t\).

Reuse **only the first substituted-root polynomial** of
the corresponding preceding raw16 calculation:

* **11 raw, 12 living.** The disjoint actual \(U\)-masks
  still give \(U_{11}=0\). The true grade-eight product
  \(r_0\odot F_3\) can now read only at raw 15 and the
  raw \(z\)-read, rather than raw 16 and that read.
  Both are active with different clocks, so \(hP_1\)
  kills both. The same nonzero \(h\)-pool at \(z\)
  gives \(r_{0,z}\ne0\), hence \(U|_z=0\); the local
  anchored raw kernel prohibits a second active raw
  there. Thus the living mate is \(g\) or literal origin
  with reflected clock 1. At \(z=g\), the numerical
  roots are again \(a,f,v_*,w_*,u,t\), so the preceding
  p79 good place already excludes them. At \(z=1\),
  the two common tap equations give
  \(l=B_0(a-1)/(B_0-r_n)\) as before. Its nonzero
  denominator and actual membership in \(K_{af}\)
  give just the first origin-mate norm.

* **11 living, 12 raw.** The \(E_6\) indicator at \(f\),
  corrected at the four core pivots, still measures
  solely the living 11 tap in \(U_A A\).
  The four-node Hermite interpolation on \(a,l,u,t\)
  again recovers \(g=n/d\), with nonzero \(d\), from
  \(K_l(a)/K_l(f)=Q_0(a)/Q_0(f)\), \(K_l=(y-l)(y-u)(y-t)\).
  In particular \(d^4K_{af}(n/d)=0\) gives just the
  first living-11 norm, with the same actual nonzero
  factors \(f-a,K_{af}(a),K_{af}(f)\) removed.

These are conditions on the actual recovered root, not the
second triple test that used the two-node moment (4). In
particular both first norms still apply with 16 living.
Neither placement assumes \(U_{12}=0\).

The [same exact replay](erk12-seventh-phase-live17-raw16.py)
with \(\texttt{--live16-one}\) uses the exact \(a\)-valuations
of the two first integer norms to obtain their residuals
of degrees 128 and 260. Each irreducibility certificate is
by degree-preserving modular factorization and intersection
of possible factor degrees as above. For degree 128 use
primes 13,19,43; for degree 260 use 13,23,47.
At a simple residue of the actual irreducible \(a\)-field,
the unit-leading \(G_0\) makes \(f\) integral and the
linear specialized gcd with the first substituted-root
polynomial fixes its reduction. The unit-leading
\(K_{af}\) splits simply, so all four roots reduce
distinctly. The exact residues are
\[
\begin{array}{c|r|r|r|c|c}
 &p&\bar a&\bar f&K_{af}\text{ roots}&
   (\operatorname{lc}_f G_0,\operatorname{lc}_y K_{af})\\
 z=1&137&16&93&7,40,87,108&127,30\\
 \text{living 11}&43&35&19&2,9,22,42&30,24 .
\end{array}
\]
On \(\bar a\) followed by the four quartic roots,
the same integer cofactor model has readings
\((66,61,119,135,88)\) and \((7,3,21,1,39)\)
respectively. The true first-two calibration tests have
twenty ordered distinct candidates in each case. The
product of their cross-multiplied differences is 106
modulo 137 and 42 modulo 43. Neither place permits a
fit. All exact polynomial divisions were made before
reducing, and the unknown true scalar scale cancels.

This finishes the **measured six-active-label,
eight-distinct-living 11/12 repeat** in the actual
rank-sixteen wholly raw rank-one fifth chart. It does
not assert that the measured original-data ingress holds
in every width-19 method; the unrestricted interval
remains 19–20.

## Exhaustion of the six-label late phase

Keep the **actual** late-localized rank-sixteen phase and inlet above:
\(W=hP_3+\mathbb R\sigma,\ L_4=hP_2\), a nonunit late pole,
\(f_6=7\), exactly six active \(h\)-labels, and the wholly raw
\(F_5=U+\mathbb Rw\) with invariant four-core. Then no tableau
remains. This excludes the stated phase, not unrestricted width
nineteen. Below a living site is a physical nonzero \(b_i\);
an effective label has nonzero **pooled** ordinary weight.

### Rank and effective inventory

There are at least ten anchored raw axes: \(V=U+wP_1\) has
dimension six on them, and the six nonzero anchored \(h\)-head
pools \(\gamma_x\) give rank four to \(hP_3\) there. These are
head pools, not ordinary masses. Write \(g\) for the anchored
raw count and \(\delta=1\) when \(\sigma\) reads those axes.
Such a read adds one local rank at the pole, since
proportionality to its raw \(h\)-read contradicts
\(\sigma w=0,\gamma_{\rm pole}\ne0\). Thus the direct sum of
the separate anchored raw, true \(E_6\) kernels by clock has
dimension \(g-6-\delta\) and contains \(U\). In particular
if \(g=10\) it equals \(U\), \(\sigma\) has no anchored raw
read, and the full anchored raw \(E_6\) kernel is \(V\).

At least six effective labels are required by the square of a
hull of at most five nodes. At six, neither endpoint can be
effective: multiply the squared hull of the other five by
\(X\) or \(1-X\) and use its strictly positive integral. The
literal terminal lives, so six effective labels would require
at least eight physical lives, and at least ten if literal
origin also lives. Thus at most seven physical lives means
exactly seven distinct effective labels; there is no repeated
terminal or separate ineffective endpoint to check. The
[original Lobatto proof](#six-active-second-adjoint-labels-cannot-support-the-seven-living-late-phase)
covers living literal origin; for raw literal origin use
[the distinct living-zero extension](#raw-literal-origin-extension-of-the-six-label-lobatto-exclusion)
if numerical zero lives, or
[the critical](#the-critical-third-clock) and
[noncritical pencil tests](#noncritical-distinct-fourth-in-the-six-label-non-lobatto-pencil)
otherwise. These raw-origin consumers use the literal anchor
even when \(b_1=0\).

The rank count permits at most nine physical lives, with
literal origin necessarily living at nine. The two distinct
eight-living inventories are already excluded above. With
eight physical lives and a repeat, six effective labels is
also impossible for raw literal origin: it would spend two
lives at a canceled unit and six singleton lives off the
endpoints. But \(g=10\) then leaves only these lives and the
literal raw origin available to the nonzero local zero-sum
\(\sigma\); no nonunit label has two such sites. Hence
repeated eight has seven effective, all distinct living
labels effective. Nine lives have \(g=10\), so the nonunit
\(\sigma\)-pole has at least two living sites. There are at
most eight distinct living labels, and seven or eight
effective labels.

### Seven effective pools with eight or nine physical lives

All numerical indicators are true \(E_6\), by the six separate
zero \(h\)-pools and the local zero sum of \(\sigma\).
Use \(\tau=T_0(c)-\kappa e_{19}\), \(T_0=XD_5\),
\(\kappa=1/(42b_{19})\). In the true grade-six chronological
comparison the retained \(h\) keeps all six head pools:
the actual same-clock \(\sigma\)-insertion fixes each \(I_xw\)
and the clockwise \(U\)-correction is killed by \(h\).
Thus \(h_{\rm ret}P_3\) has no local annihilator; the actual
three-read Hermite onset and original early calibration apply.
Unit is effective: at eight all distinct living labels are
effective, while at nine any canceled label forces eight
distinct living labels and is therefore the only doubled
label, the nonunit pole.

* **Both endpoints effective.** The five other effective
  labels are the \(D_5\) roots by ordinary quadrature of
  their hull times \(X(1-X)P_4\). If unit is sole,
  ordinary quadrature of \(T_0\) gives \(b_{19}=1/42\).
  In that case only an inactive proper living label could
  give a nonzero living \(\tau\)-read: it can occur only at
  nine lives, consuming the sole duplicated label. If unit
  is doubled, only unit can give nonzero living reads.
  Every other clock component of \(\tau\) is anchored raw
  and genuine \(E_6\), by the indicators and terminal axis.
  If there is a living exceptional label the local bank
  equals \(U\): either \(g=10\), or eight lives with living
  literal origin and a doubled unit, when the nonunit
  \(\sigma\) needs an anchored raw read (\(\delta=1\)).
  With no living exceptional label the local bank modulo
  \(U\) has dimension at most one, at one clock. Thus the
  marker is zero or one-clock in the comparison. Apply the
  [same three first-four tests](#three-tests-of-the-first-fourth-read):
  the supported clock can be unit, since its nonzero
  preterminal read is \(T_0(1)\) and axis subtraction is later.
* **No effective zero.** Unit is effective and sole. For
  repeated eight literal origin is raw, no living zero is
  present, and \(\sigma\) needs a doubled nonunit living
  label. At nine the sole doubled label is the canceled
  zero. On the seven effective labels,
  the clockwise trace of \(\tau\) is \(\mu L_6(c)\),
  \(\mu=1-\kappa\), by the six ordinary moments and the
  terminal read. Thus the six proper effective labels are
  roots of \(N=T_0-\mu L_6\), \(\mu\ne0,1/7\) by root
  count and degree. Coprimality of \(T_0,L_6\) supplies the
  usual nonzero pencil guards. Here \(I_0\) has model \(L_6\) from its
  anchor and zero ordinary pool, whether physically raw
  or containing the two canceled living zero reads.
  Every clock component of \(N(c)+\mu I_0-\kappa e_{19}\)
  is actual \(E_6\) and anchored raw, hence in \(U\) since
  \(g=10\). Every seeded proper preterminal label is
  therefore an \(N\)-root, but the **true** terminal marker
  still reads \(T_0\). The [original paid proper-indicator cutoff](#six-required-prefix-labels-from-one-paid-moment)
  applies to the six nonzero effective proper pools:
  \(\beta\) on each corrected indicator is its ordinary
  pool times its nonzero reflected clock. It gives the six
  distinct seeded slots before the cutoff. The same
  split-277 critical and \(r^{55}\) noncritical checks
  exclude these actual early reads.

### Eight effective pools with nine physical lives

There is a single doubled living label, the \(\sigma\)-pole.
Its two living reads agree on actual \(E_6\), since
\(\sigma\) is a nonzero zero-sum row on those two sites.
The [original weighted cutoff](#weighted-cutoff-calibration-and-literal-fork)
uses the original same-clock triangular basis at 15/16
with inlet column \(v_0\), not a weighted copy-fold;
its support statements return to the original coordinates.
The paid proper-indicator read is again nonzero at each
of the six proper **numerical** labels, including the pole
if proper, by its effective weight. It gives the same
\(5,7,8,9,10,11\) slots and true tap fork.

Only the last part of the original injection needs a new
argument. For a vector supported from 15, its four true
\(bP_3\)-moments separate the numerical living suffix pools
\(a,u\) (if 17 lives), \(t,0\). These kill individual living
reads off the pole. The \(hP_1\) tests then separate the
pole's \(h\)-pool from a possible raw 17. On the physical
15/16 pair the \(b,h\) rows are independent, since
\(h_{16}\ne0,\ hv_0=0,\ \beta v_0\ne0\) and
\(\beta=a b\) there. Thus these two pool equations kill
both pole reads, also when both live. Use this argument
in both genuine suffix tests of the
[original ingress](#actual-injections-repeat-and-commutator):
\(F_7\) uses \(bP_4\) after the three paid prefix reads,
and \(DZ\in F_8\) uses \(bP_3\). The same five supported
densities therefore give true \(E_5\) detection; its
calibrated \(r_0\) starts at 11 and gives the proper 11/12
repeat \(f\ne a\) with \(DZ=0\). Both 11/12 cannot live
because only \(a\) is doubled. Both raw would give a local
contrast in \(U\) outside the four cleared pivots.

In the [common tap](#a-placement-independent-original-tap)
the two residual polynomials have a factor \(Y-a\) from
physical **16**: \(V_{16}=U_{A,16}=0\), the scalar factors
are zero there and \(h_{16}\ne0\). No raw pole member is
needed. The four offpole tests, \(G=0\), and
\(v_*+w_*=a+(I/F)v_*w_*\) follow on the actual reads.
If \(a=1\), use the [same Sturm test](#the-distinct-eight-living-phase-with-a-raw-literal-origin).
Otherwise the [same affine Jacobi pencil](#the-reflected-jacobi-frame)
follows from the two true endpoint pure traces and their
six moments on seven effective nonorigin pools. In all
scalar tests \(r_0\) reads its true model \(P\) at **both**
living pole sites because \(F_5\) is wholly raw.

* **17 raw.** The marked Hermite support test forces
  13,14,18 living. \(Av_0\) is zero at 15 by strictness,
  even if 15 lives. If 16 were raw only 18 could give a
  weighted read, inconsistent with the three inlet ratios.
  Thus 16 lives; the only \(\beta\)-reads of \(Av_0\) are
  at 16 and 18. Their quadratic hull test gives
  \(0=(\beta v_0)a^2(2t-a)/12\), so \(t=a/2\).
  No 15-raw conclusion is needed. Apply the
  [existing raw17 norm](#exact-elimination-when-stage-17-is-raw)
  to the six proper numerical labels.
* **17 living.** The marked Hermite test forbids two raw
  13/14. With both living apply the
  [quartet good place](#a-good-place-checks-the-actual-first-two-calibration)
  directly; its inputs are the common tap, the quartet and
  the paid first-two reads, not the 16-raw moment. With
  exactly one raw 13/14 at \(z\), use the
  [two first-norm tests](#the-last-one-raw-live16-inventory).
  For raw 11, the same calibrated disjoint masks (now
  with anchored raw kernel \(V\) on ten axes) give
  \(U_{11}=0\); \(r_0\odot F_3\) can read only at \(z\)
  and at most one raw pole member. The two \(hP_1\)
  tests, the nonzero \(z\)-head pool and local \(U\)
  then force the living mate \(g\) or origin, giving the
  quartet or first origin-mate norm. For living 11 the
  genuine \(f\)-indicator still reads sole physical 11
  in \(U_AA\). Subtract its measured term and use
  \(P(g)=P(1)=0\); the same Hermite interpolation on
  \(a,l,u,t\) uses the numerical pole pool, with \(P(a)\)
  at each of its living sites. This gives the first
  living-11 norm. Neither first norm uses any two-node
  \(Av_0\) ratio or needs a prescribed raw pole stage.

All cases reuse the exact replays at their linked consumers.
Only actual grade-six comparison and the original paid
higher-grade tests are used. The unrestricted real ERK12
interval remains 19–20.

## Eleven effective second-adjoint pools are necessary

In the same actual late-localized wholly raw rank-one phase,
the second-adjoint row must have at least **eleven nonzero
numerical \(h\)-pools**, not just eleven active labels. Indeed
its true moments through degree nine separate at most ten
nonzero pools. It suffices to exclude the alternative that
every total \(h\)-pool vanishes, without any prior active-label
ceiling. In that alternative all numerical indicators are
genuine \(E_6\) by the exact \(W\) and local zero sum of \(\sigma\).

Write \(r\ge6\) for the active labels on the \(g\ge10\)
anchored raw axes, and \(d\) for the distinct numerical
labels on the other sites (the physical living sites,
plus literal origin if raw). The separate local raw kernel
has dimension \(g-r-\delta\ge4\), where \(\delta=1\) if
the raw pole \(\sigma\)-read adds a rank beyond \(h\).
If \(g=10\), the anchored rank-four marked \(h\)-bank
exhausts the allowed raw \(W\)-rank, so \(\sigma|_{\rm raw}=0\)
on the anchored axes: a cubic multiplier would have five
offpole roots. Also \(r=6,\delta=0\) implies the same
vanishing, since proportional nonzero raw pole reads
would contradict \(\sigma w=0,\gamma_{\rm pole}\ne0\).

Any active \(h\)-label lacking an anchored raw \(h\)-read
requires two nonanchored sites to cancel its total. If the
only nonanchored coincidence is a two-site pair and
\(\sigma\) has no anchored raw read, it is the \(\sigma\)
pole and cannot lack an anchored raw \(h\)-read: the full
local \(h,\sigma\) rows would be proportional by their
zero sums, against \(hv_0=0,\sigma v_0\ne0\). This includes
coincidence with raw literal origin at numerical zero.

In particular **\(d\ge8\) forces exactly six active
\(h\)-labels**. If \(g=10\), its nine complementary sites
have just the two-site coincidence needed by the nonzero
\(\sigma\), so every \(h\)-label reads an anchored raw site
and \(r\le6\). If \(g=11\), all eight complementary sites
are distinct, hence all active \(h\)-labels read anchored
raw sites. The nonzero \(\sigma\) reads an anchored raw at
its pole and adds a rank: proportionality there would
extend to the sole nonanchored read by the zero sums,
contradicting the same inlet. Thus \(r\le6\) again.
No larger \(g\) permits \(d\ge8\). This earns the actual
six-label guard in particular before any paid all-label
cut at eight effective ordinary labels, or seven with
no effective zero.

For a remaining zero-total-pool case with more than six
active \(h\)-labels, \(d\le7\). At least six ordinary pools
are effective; at six neither endpoint could be effective
by the squared-hull endpoint tests above, adding two
nonanchored labels and giving \(d\ge8\). Thus there are
exactly seven effective ordinary pools, both endpoints
included, and no canceled living label outside this
Lobatto grid. The local raw bank is \(U\). For \(g=10\)
this follows from \(r\ge6\); for \(g=12\) the seven
nonanchored labels are distinct, so \(r\ge7,\delta=1\).
For \(g=11\) only \(r=6,\delta=0\) could give a larger
bank; then \(\sigma\) is zero on anchored raws and the
sole two-site coincidence would force exactly six
\(h\)-labels as above. Having seven effective ordinary
pools also gives \(g\le12\).

The actual terminal pure \(XD_5(c)-e_{19}/(42b_{19})\)
has all off-unit components anchored raw and genuine
\(E_6\), hence in \(U\). If terminal is the sole living
unit site, ordinary quadrature gives \(b_{19}=1/42\)
and the unit component is also in \(U\). Otherwise
the marker is unit-only after comparison. The retained
\(h\) keeps at least six nonzero head pools by the actual
clockwise insertion and core correction. Therefore the
same [three first-four tests](#three-tests-of-the-first-fourth-read)
and split-181 replay exclude this zero or one-clock
marker. No high-grade comparison is assumed.

Consequently any remaining phase has \(m\ge11\) effective
\(h\)-labels. The raw inequality \(r+\delta\le g-4\)
also gives at least \(m-r\ge15-g+\delta\) effective
\(h\)-labels whose reads are entirely nonanchored, with
at most one supplied only by a raw literal origin rather
than a living site. Conversely the literal terminal
has \(h_{19}=0\), so at most \(18-g\) distinct labels
have any nonanchored \(h\)-read: at least
\(m-(18-g)\ge g-7\) effective \(h\)-labels are supplied
solely by anchored raw reads. These are pooled support
budgets, not bounds on signs or individual weights.

## Anchored raw rank and the physical living trace

This is an actual rank lemma over any field with \(12!\) invertible,
conditional on the true grade-six models and moments, \(\dim F_6=7\),
\(W=hP_3(C)+\mathbb R\sigma=\operatorname{Ann}E_6\) with clock-local
\(\sigma\), and at least six distinct active anchored raw \(h\)-labels.
The geometric consumers
below remain real. Let \(\mathcal R\) be the coordinate space of the
\(g\) anchored raw positions, excluding literal origin even if raw.
Write \(\varepsilon=1_{\{\sigma|_{\mathcal R}\ne0\}}\).

A column in \(E_6\cap\mathcal R\) has scalar model \(P=XQ\), \(\deg Q\le5\),
by its literal anchor. The six true ordinary moments say
\(\int_0^1X^{i+1}Q(X)\,dX=0\), \(0\le i\le5\).
The coefficient matrix \((1/(i+j+2))_{0\le i,j\le5}\) is Cauchy:
its determinant has only nonzero differences \(1,\ldots,5\) in the
numerator and sums \(2,\ldots,12\) in the denominator, so \(P=0\).
Thus it is a pure. The four \(h\)-marks are independent on
\(\mathcal R\), and a cubic cannot represent a nonzero raw
\(\sigma\)-restriction since it would vanish at at least five offpole
active raw labels. Hence
\[
 V_{\rm raw}=F_6\cap\mathcal R=E_6\cap\mathcal R,\qquad
 \dim V_{\rm raw}=g-4-\varepsilon,\qquad
 s:=\dim(F_6/V_{\rm raw})=11+\varepsilon-g.
\]
This is the dimension of the actual physical living trace; literal
origin always has zero pure read. In particular the matched ledger
\(g=11+\varepsilon\) has all \(F_6\) raw.

### Literal same-clock comparisons in the trace

Suppose the genuine terminal pure \(\tau=T_0(c)-\kappa e_{19}\) is not
raw and \(\varepsilon=1\). At a clock with \(k\) nonanchored preterminal
sites, their \(k-1\) independent read differences kill scalar
polynomials, \(V_{\rm raw}\), and \(\tau\). Any combination that also
kills \(F_6\) lies in \(W\) and is clock-local. Its cubic \(h\)-multiplier
vanishes at at least four active labels outside that clock and the
\(\sigma\)-clock. The combination is therefore a multiple of \(\sigma\),
which has a nonzero anchored raw read whereas the differences do not.
Consequently these differences inject into the dual of the living
trace and annihilate the nonzero trace of \(\tau\); thus \(k\le s\).

In particular, at \(s=1,\varepsilon=1\) a same-clock pair there forces
\(\tau\) raw, including a separate living zero compared to literal
origin even when origin is raw. Neither an anchored raw constituent
nor a pair involving terminal 19 qualifies. This only makes
\(\tau\) raw, not all of \(F_6\). At \(\varepsilon=0\) the same
argument for a pair and nonraw \(\tau\) at \(s=1\) would instead
pin \(\sigma\) to the literal contrast.

## Tight anchored-raw ledger: thirteen effective \(h\)-pools at most

Keep the same actual phase and suppose \(g=10+\delta\), with
the anchored raw count and local \(\sigma\)-rank debit as above.
Then there are exactly six active anchored raw labels \(R\),
all with nonzero head pools, and the anchored raw \(E_6\)
kernel is \(V=U+wP_1\) of dimension six. The separate
clock-local kernel is \(U\). In this ledger the number \(m\)
of effective \(h\)-pools is at most thirteen. With wholly raw
terminal pure it is at most twelve.

Use forward clocks, and write \(\eta_x=\sum_{c_i=x}h_i\),
\(G(Z)=\prod_{x\in R}(Z-x)\), and
\(H(Z)=\prod_{\eta_x\ne0}(Z-x)\). The genuine five head moments
and ten \(h\)-moments give the ordinary partial fractions
\[
 \sum_x\frac{\gamma_x}{Z-x}=\frac{\nu}{G(Z)},\qquad
 \sum_x\frac{\eta_x}{Z-x}=\frac{S(Z)}{H(Z)},
 \qquad \nu\ne0,\quad \deg S\le m-11,\quad (S,H)=1 .
\]
A denominator root always has nonzero residue. Put
\(T_0=XD_5,\ \kappa=1/(42b_{19})\), and
\(\tau=T_0(c)-\kappa e_{19}\), the genuine sixth pure.
If \(\tau\) is wholly raw it lies in \(V\), giving
\(T_0S/H=\nu(A+BZ)/G\) by pooling; \(h_{19}=0\) and
clockwise \(U\) contributes zero. Scalar multiplication
introduces no polynomial part by the paid zero moments.
At most six effective \(h\)-poles can cancel in \(T_0\)
and all others lie in \(R\), so \(m\le12\). In this raw
case the ordinary living frame is Lobatto: the terminal
is sole living unit and \(\kappa=1\), all other living
clocks are \(T_0\)-roots, and an effective unit forbids
a six-label rule by the endpoint square test.

For nonraw \(\tau\), correct the actual numerical-zero
indicator \(I_0\) on anchored raw axes, instead of
assuming it is a genuine column. Choose the correction
\(r_0\) with \(h\)-pool Cauchy row
\[
 R_0(Z)=\eta_0\,\frac{G(0)-G(Z)}{ZG(Z)} .
\]
This has simple poles only in \(R\): the numerator loses
a factor \(Z\), and if \(0\in R\) the row is just
\(-\eta_0/Z\). Realize the residues on the raw \(h\)-reads.
The expansion \(-\eta_0/Z+O(Z^{-7})\) cancels the four
marked moments of \(I_0\). If \(\sigma\) reads anchored
raws, its restriction at the pole is independent of
the raw \(h\)-read by \(\sigma w=0,\gamma_{\rm pole}\ne0\);
correct its read along the local raw \(h\)-kernel without
changing the residue data. Thus \(I_0+r_0\) is actual
\(E_6\), with anchor one and ordinary moments \(b_0\delta_{j0}\)
through five, where \(b_0=\sum_{c_i=0}b_i\).
Its model is \(M_0=(1-42b_0)L_6+b_0(X-1)L'_6\) by
integration by parts. In particular
\(\xi=M_0(c)-I_0-r_0\) is a true sixth pure.

The physical living trace of \(F_6\) has rank one because
its raw kernel is \(V\). Take \(\lambda\) with
\(\xi-\lambda\tau\in V\), set \(P=M_0-\lambda T_0\), and
write this pure as \(u+(A+BC)w\), \(u\in U\).
Then \(P(0)=1,\ P(1)=-\lambda\kappa\), and \(P\) vanishes
at every proper living label (and at unit if there is an
earlier living unit). Pooling the actual relation gives
\[
                  P(Z)\frac{S(Z)}{H(Z)}
       =\frac{\eta_0G(0)+\nu Z(A+BZ)}{ZG(Z)} .
\]
At most six effective poles can cancel on the left and
at most seven remain on the right. This yields \(m\le13\).
Equality forces \(\eta_0G(0)\ne0\), a degree-six \(P\), and
\(H=ZGP/\operatorname{lc}(P)\) with thirteen distinct roots.

In particular \(R\) meets neither numerical zero nor any
proper living label. The original physical 15/16 inlet
has at least one living member; if the other were raw
it would have nonzero \(h\), contrary to this disjointness
at the nonunit pole. Thus both live. The seven effective
labels outside \(R\) need seven distinct nonanchored
\(h\)-labels; eight nonanchored sites cannot supply them
because terminal has \(h_{19}=0\) and 15/16 coincide.
So \(g=10\). A zero pole would give a triple coincidence
with literal origin and again too few labels. The pole
is proper, \(\sigma\) is supported on its two physical
15/16 living sites, and there is no further nonterminal
nonanchored coincidence. In particular \(\eta_0=h_1\ne0\).
A coincidence with the \(h\)-silent terminal at unit
is not excluded by this count.

**Limitation.** Multiplying the displayed identity by
\(Z\) gives a genuine grade-seven pure lift, by matching
the \(h\)-pools of \(XP(c)\) with those of a quadratic
multiple of \(w\) and removing the terminal read.
But its model remainder is
\(XP-(P(1)/\kappa)T_0=XM_0+\lambda X(1-X)D_5\), with
zero anchor and five zero ordinary moments. This is an
allowed seventh-grade alias, not a zero polynomial.
Already \(Ae_{19}=0\) despite the nonzero primitive of
its sixth scalar model. The bound therefore does not
exclude the remaining thirteen-pool inventory.

### Proportional anchored-raw pole: transfer at thirteen pools

There is a separate ledger with \(g=11,\delta=0\) and
a nonzero raw \(\sigma\)-read proportional to the raw \(h\)-read
at the pole. Its **global** raw debit is one. It does not
have the global-slack cap twelve. In this ledger \(m\le13\),
and equality transfers to the same sole-unit, living-17,
nonzero-Legendre residual below.

The raw \(W\)-rank is five: proportionality locally does
not express a nonzero localized row by global cubic
\(h\)-marks with at least five other raw active labels.
Thus the anchored raw pure kernel is \(V\). The local
rank allows at most seven raw active labels. The pole's
head pool is zero by \(\sigma w=0\), leaving exactly
six offpole effective head labels and the raw-active
pole. Of the seven nonterminal nonanchored roles at
least one is a living pole member. So at most six
labels outside the raw active set can be supplied there,
giving \(m\le13\). At equality exactly one nonanchor
role is at the pole, and the other six are active at
different labels outside the anchored active set.
In particular the pole is proper: numerical zero
would spend another role at literal origin. There
is no nonterminal nonanchored coincidence.

The Cauchy proof just above holds with its \(G\)
the hull of the six **offpole head labels**, not all
raw active labels. Realize the same \(I_0\) raw correction
on those six sites: it automatically preserves the
local \(\sigma\)-read. Since the genuine raw kernel
is \(V\), wholly raw \(\tau\) would give \(m\le12\).
At equality the true degree-six \(P=M_0-\lambda T_0\)
and its simple roots give the same proper living
pencil as above.

Here the separate raw local kernel is \(U\).
As for the other thirteen-pool case,
\(h\odot F_3\in W\) and the zero pools of its true
clock components give \(h\odot U\subset\mathbb R\sigma\).
Offpole each raw active label therefore has one
actual active site; any anchored \(h\)-silent axis
is a coordinate of \(U\). At the pole the raw
local \(U\) is the kernel of \(h\), so if \(k\)
raw reads are active, its pointwise \(h\)-image
has dimension \(k-1\le1\). When \(k=2\), their
neutral contrast makes the earlier actual raw
occurrence a chronological pivot. The other
is the raw member of the physical 15/16 pair.
The original calibrated pivots 2,3,4,6 therefore
leave all nonterminal offpole labels after 6
active and distinct, and \(j_6=12\).
The shared [actual grade-five and suffix tests](#actual-chronology-and-common-paid-densities)
give \(A_{12,11}=0\), the two supported densities
and (6), \(J_2\) exactly. If 17 is a living unit,
\(bP_3\) initially kills only the pooled 17/19
read in the true \(F_7\) suffix test; the \(hP_1\)
equations separate \(h_{17}\ne0\) from the pole,
because \(h_{19}=0\). Thus the unit pair and the
actual \(b,h\)-independent pole pair both vanish.
No individual unit read was inferred from the
ordinary pooled equation alone.

The same [three raw17 projections](#one-quartic-three-exact-uses)
apply without a change: raw 17 would give \(t=a/2\)
and 13,14 living; any earlier living unit would
force the Lobatto pencil, impossible at those two
proper reflections modulo five. With sole unit the
six proper labels are again \(a,t,v,w_*\) and two
earlier living labels. Thus 17 lives. The same
[p239 earlier-unit check](#preterminal-living-unit-239)
applies with one fewer living stage at the pole and
one fewer living stage in total. If 17 itself is unit
and 16 raw, the true \(\beta Av_0\) ratios already
exclude a sole read at 18; if 16 lives they give the
same impossible \(t=a/2\). Therefore the actual
preterminal-unit read would again be at most 10,
giving \(P_5(0)=0\) and the same test. Finally, at
sole unit a zero Legendre component would give five
proper Lobatto roots plus an extra proper root whose
ordinary pool must vanish. All proper living
labels are singleton here, so this is impossible.
These are transfers of the existing exact replays,
not a cap of twelve for this proportional ledger.

## The sixth active label forces a seventh backward direction

Keep the actual late-localized nonunit inlet and \(L_4,L_5\)
of the physical-tail phase above, with at least six active
\(h\)-labels. No rank-one fifth or living inventory is
required. The genuine weighted cutoff has \(VD=0\) and
\(U_A=VA\) zero strictly after the first reverse read \(j_6\)
of the sixth distinct active label. Then
\[
                         (U_A)_{j_6}\ne0 .
\]
Indeed the [original weighted calibration](#one-extra-backward-cost-propagates-the-physical-inlet-beyond-five-labels)
gives \(U_A=\beta L+h(Y-a)R_1\), \(L=y(y-a)^2/4\),
\(R_1\) affine with \(R_1(a)\ne0\). The genuine absolute
cost-five row is
\[
 U_AA=\beta M+hR_3+c_*\sigma,\qquad \deg R_3\le3,\qquad
 M=\mathcal J L,\quad
 Q_0=M/y=y(6y^2-15ay+10a^2)/120 .
\]
This follows from the true weighted primitive and
\(hP_2 A\subset L_5\). Suppose \(U_A\) also vanished at
\(j_6\). Then \(U_AA\) would vanish there and later by
strictness. The initial active labels are \(a,u,t\);
the three new labels through \(j_6\), together with
\(u,t\), give five distinct **offpole** active reads.
On each nonzero clock there, the two rows give
\((y-a)R_3-4R_1Q_0=0\) by eliminating \(\beta\) at
its actual active \(h\)-read. At \(y=0\), alignment
gives \(\beta=0\), hence \(R_1(0)=R_3(0)=0\).
The same polynomial thus has five roots in degree at
most four, but at \(a\) it equals \(-4R_1(a)Q_0(a)\ne0\)
since \(Q_0(a)=a^3/120\).

In fact the true absolute-cost-six row **\(VYD\) is
outside \(hP_4+\mathbb R\sigma\)**. If it belonged
there, the genuine inlet \(v_0\) would kill its
\(\sigma\)-coefficient because \(Dv_0=0,\ hv_0=0\)
and \(\sigma v_0\ne0\). As in the first
[paid extra-cost step](#one-extra-backward-cost-propagates-the-physical-inlet-beyond-five-labels),
\(VYD\) vanishes at the initial three and the first
two new active labels. At the second new read the
strictly later \(V\)-reads are confined to the first
new label, so its \(VYD\)-read is that clock times the
already-zero \(VD\)-read. Five roots would kill its
degree-four \(h\)-multiplier.

If \(VYD=0\), use \(VD=0\) and strict later vanishing
of \(U_A\) at \(j_6\): with \(x=y_{j_6}\),
\(VYA=xU_A\) and \(VY^2A=x^2U_A\) there. The two
strictly later \(V\)-label taps \(q_i\) at the first
two new clocks \(z_i\) would obey
\(\sum_i(z_i^d-x^d)q_i=0\) for \(d=1,2\).
The two-by-two determinant factors into the nonzero
\(z_i-x\) and the Vandermonde at \(z_1,z_2\), so both
taps would vanish, contrary to \((U_A)_{j_6}\ne0\).
The genuine bank \(hP_4+\mathbb R\sigma\) has rank
six (a cubic or quartic multiplier cannot localize
to the pole among five offpole active labels). Thus
\(\dim L_6\ge7\), strengthening the earlier conditional
active-label restriction. No free numerical indicators
or forward comparison at grade seven enter this argument.

## Thirteen effective pools: physical 17 must live

Keep the actual tight anchored-raw ledger and equality \(m=13\)
of the Cauchy cap. We exclude **raw physical 17** for all
living/raw placements at 11 and 12. This is only the stated
late-localized rank-one phase.

### Actual chronology and common paid densities

The Cauchy equality gives \(g=10\), proper living pole pair
15/16, \(\sigma\) supported on that pair, and six anchored raw
\(h\)-labels disjoint from the seven effective nonanchored
labels. For the true \(q\in F_3\subset U\), the paid product
\(h\odot q\) belongs to \(W\), and its clock pools vanish by
invariance of \(U\). If it equals \(hP_q+\lambda_q\sigma\),
the thirteen effective \(h\)-pools kill the cubic \(P_q\).
The living \(\sigma\)-support kills \(\lambda_q\), since
\(q\) is wholly raw. Thus \(h\) kills the invariant
four-core hull pointwise. Its four axes are precisely the
four \(h\)-silent anchored raws; the six active anchored
raw labels need one physical site each. The actual
[original early calibration](#weighted-cutoff-calibration-and-literal-fork)
gives the four pivots \(2,3,4,6\), since the chronological
late deletion preserves the six effective head pools.
Outside these four pivots and 15/16, every nonterminal
site is \(h\)-active at a distinct label. Hence \(j_6=12\), the already-paid
cutoff gives \(U_{A,12}\ne0\), and the original weighted
calibration has \(V_{13}V_{14}\ne0,\ A_{14,13}=0\).

Use reflected \(x=y_{12},z=y_{11},v=y_{13},w_*=y_{14},
u=y_{17},t=y_{18}\), and \(a=y_{15}=y_{16}\).
With 17 raw its actual \(V\)-read gives \(\mu=0\) in
\(V=(Y-a)[\beta(Y-a/2)+\mu h]\). Hence \(t=a/2\) by
the living 18 read, and 13,14 live by their nonzero
\(V\)-reads. Terminal is sole living unit: otherwise
the Cauchy pencil has \(P(1)=0\), hence \(\lambda=0\),
\(b_0=1/42\), and all proper living clocks are Lobatto;
\(t=a/2\) between proper reflected Lobatto roots is
then impossible modulo five, where both reduce to 3.
The six proper living numerical labels therefore consist
of \(a,t,v,w_*\) and exactly two labels at or before 12.

Make the same pivot-cleared calibrated \(r_0\in E_5\)
as in the [original ingress](#actual-injections-repeat-and-commutator),
zero through 10, with nonzero model \(P_5(y)=(1-y)R(y)\),
\(R\in P_4\). The early retained slots are distinct and
seeded; the true commuting identity clears \(F-\omega\)
through the fourth, and subtracting \(X\) times the
four-label hull clears the fifth. The actual five
supported densities through 11 force any \(E_5\) vector
zero there to be pure \(F_5\); the four pivots and
nonzero calibrated head at 5 then detect it. Thus
\(r_{0,11}\ne0\). The true \(F_7\) injection uses
\(U_A,V,VY\) through 14, then \(bP_3,hP_1\) to
separate the late labels and the physical \(b,h\)
pole pair. Consequently \(Dr_0=0\), and its 12 read
\((z-x)A_{12,11}r_{0,11}\) now gives \(A_{12,11}=0\)
since the labels are distinct. In particular \(U_AA\)
and \(U_A Y A\) are supported through 10. This is an
original pure suffix test, not a grade-seven comparison.

Put \(L=y(y-a)^2/4,\ M=\mathcal J L,\ Q_0=M/y\),
\(B_*=(y-v)(y-w_*)\); \(\mathcal J f=y^{-1}\int_0^y s f(s)\,ds\).
The genuine \(K_6=VYD\) satisfies
\(K_{6,i}=B_*(y_i)U_{A,i}\) at both \(i=11,12\):
\(VYA=U_A Y-U_AA\), only the later 13,14 taps contribute
(\(A_{12,11}=0\)), and the weighted first and second
powers on those two clocks give the displayed quadratic.
All reads above 12 in this difference are zero by
the weighted cutoff. Thus the actual rows \(U_AA,(U_AA)Y,U_A Y A,\)
\(U_A(Y-x)(Y-z),U_AB_*(Y)-K_6\) are supported through 10.
Their true densities are
\[
 M,\quad yM,\quad\mathcal J(yL),\quad(y-x)(y-z)L,\quad B_*L .
\]
Their \(y,\ldots,y^5\) determinant is
\(-a^6[T(a-q)+p(U_*-a)]/5529600\), where
\(p=xz,\ q=x+z,\ T=vw_*,\ U_*=v+w_*\).
Nonzero determinant would detect the nonzero anchored
model by the positive \(y^2(1-y)\) Gram test. Hence
\[
                     T(a-q)+p(U_*-a)=0.                 \tag{6}
\]
Also \(p\ne0\): if \(p=0\), \(q=a\) since \(T\ne0\),
against distinctness and the offpole inventory.

The [same actual common-tap calculation](#a-placement-independent-original-tap)
gives \(VB_*=U_A Q\) at **both** \(x,z\), because
\(U_AA\) is zero there and \(x,z\ne0,a\).
Here \(Q=4[(y-a/2)B_*-\chi Q_0]/[y(y-a)]\),
\(\chi=60B_*(a)/a^2\), with the same nonzero
\(R_1(a),Q_0(a),(a-u)(a-t)B_*(a)\) guards.
The pole at \(a\) cancels and the residue at zero is
\(2T\). For the affine interpolant \(\ell\) of \(Q\)
at \(x,z\), \(Q-\ell=2T(y-x)(y-z)/(yp)\). Thus the
actual row \(VB_*-U_A\ell\) is supported through 10
and has density
\[
 \mathcal R_*=\frac{T}{2p}(y^2-qy+p)(y-a)^2+\chi(y-a)Q_0.
\]
The five rows with densities \(M,yM,\mathcal J(yL),
(y^2-qy+p)L,\mathcal R_*\) annihilate \(P_5\) in the paid
\(\beta\)-pairing. Their determinant on \(R\in P_4\)
with weight \(y(1-y)\), using (6), is a nonzero rational
constant times \(a^4 T J_2(a,p,q)/p\), with explicit
\(J_2\) in the [exact replay](erk12-thirteen-pool-raw17.py).
Hence \(J_2=0\), **before** any assumption about
which of 11,12 lives.

### One quartic, three exact uses

The actual Cauchy pure-trace polynomial has the six
distinct proper living labels as roots. If its \(L_6\)
component is nonzero, reflection gives the same
affine \(L_6+\ell D_5\) frame; \(D_5(a)D_5(t)\ne0\)
by coprimality. Interpolation at \(a,t=a/2\) gives the
[original quartic](#exact-elimination-when-stage-17-is-raw)
\(K\) on the other four proper labels, with leading
coefficient nonzero by the six simple full roots.
When the \(L_6\) coefficient vanishes (so \(b_0=1/42\)),
the proper hull is the five \(D_5\)-roots plus one extra.
Ordinary quadrature of its degree-seven indicator
forces that extra pool zero by comparison with Lobatto.
Only the doubled proper label \(a\) could cancel, so
\(D_5(t)=0\) and \(K=D_5/(y-t)\) at the alleged solution
(the symbolic monic quotient is used).

* **Both 11/12 living.** Now \(K\) has roots \(x,z,v,w_*\).
  Under the transform \(Z=a/y-1\), equation (6) says
  the two pair products agree. For the coefficients
  \(C_i\) of \((Z+1)^4 K(a/(Z+1))\), this gives
  \(C_4 C_1^2-C_3^2 C_0=0\), with \(C_4=K(0)\ne0\).
  In the affine frame strip only \(a^3(a-1)^3\).
  The remaining degree-24 polynomial has gcd one with
  \(a k_4 C_3\); hence the common pair product is \(C_1/C_3\).
  Setting \(d=(1-C_1/C_3)/a\) gives \(q=a+dp,\ U_*=a+dT\).
  Vieta now fixes \(pT=k_0/k_4\) and
  \(p+T=(-k_1/k_4-2d k_0/k_4)/a\). Eliminate \(p\)
  from that monic quadratic and \(J_2(a,p,a+dp)\):
  the degree-80 norm is coprime to the degree-24
  polynomial. In the zero-Legendre frame the transformed
  degree-12 condition has gcd \(a-1\) with \(D_5(a/2)\),
  also forbidden.

* **Both 11/12 raw.** The affine \(R_1\) has simple root
  \(u\), and \(R_3\not\equiv0\) by the living 18 read.
  True \(U_AA=0\) at raw \(u,x,z\) gives those three
  roots of \(R_3\). Thus \(R_3/R_1\) is proportional
  to \(P_x=y^2-qy+p\). Matching the three actual zero
  reads at \(v,w_*,t\) gives
  \((y-a)P_x-\lambda Q_0=k(y-t)B_*\).
  At zero \(k=2p/T\); at \(a\), (6) gives
  \(\lambda=-aP_x(a)/Q_0(a)\).
  Since \(Q_0(a/2)=2Q_0(a)\), its \(t\)-read and leading
  coefficient give \(q=(15a^2+12p)/(14a)\),
  \(p=2a^2T/(7a^2-3T)\) and \(U_*=5a/4+3T/(4a)\).
  The middle denominator is nonzero because
  \(2a^2T\ne0\). Substitute in \(J_2\) and use the
  two remainders of \(K\) by \(y^2-U_*y+T\).
  The \(T\)-resultants have exact degrees \(52,55\)
  or \(41,39\) in the two Legendre alternatives,
  both with gcd \(a^{18}\).

* **Mixed.** Let \(F=f/a,R_*=r/a\) for the living and raw
  11/12 labels, and \(S=U_*/a,W=T/a^2\).
  The same \(R_3/R_1\) has the actual root \(r\); its
  three values at \(v,w_*,t\) and its numerator at \(a\)
  give \(Q_0(r)B_*(a)(a-t)=Q_0(a)B_*(r)(r-t)\).
  Insert (6) and cancel \(R_*-1\ne0\). With
  \(D=(F-1)(6R_*^2-15R_*+10)+2R_*-1\), this is
  \(DW=FR_*(2R_*-1)\), \(DS=D+(F+R_*-1)(2R_*-1)\).
  The product on the right is nonzero since both reflected
  labels are nonzero and \(r\ne t\). Thus \(D\ne0\).
  The monic quotient of normalized \(K(aX)\) by \(X-F\)
  contains the pair, so divide its cubic by
  \(DX^2-DS X+DW\). Eliminate \(R_*\) from its two
  pseudo-remainders and \(J_2(a,a^2FR_*,a(F+R_*))/a^4\),
  then \(F\) against the actual \(K(aF)\).
  Strip only the nonzero guards \(a,a-1,F,F-1,2F-1\).
  The two final norms have degrees \(152,168\) with
  gcd \(a^{16}\) in the zero-Legendre frame, or \(304,316\)
  with gcd \(a^{16}\operatorname{prim}(\operatorname{lc}K)^6\)
  in the affine frame; the actual leading coefficient is
  nonzero as above.

Every projection is a formal resultant, retaining actual
finite common roots even at specialized degree drops.
The [shared exact replay](erk12-thirteen-pool-raw17.py)
checks the two genuine density determinants and all
three placements. This leaves only **living 17** in
the thirteen-effective-pool tight-ledger phase.

## Thirteen effective pools with living 17: two Lobatto exits

Keep the actual thirteen-effective-\(h\) tight-ledger phase
and now 17 living. We exclude a preterminal living unit and
the zero-\(L_6\)-component pencil with sole living unit.
The result does not cover the nonzero-\(L_6\) pencil.

### Common paid inputs without a raw17 assumption

Use the [same original chronology and supported rows](#actual-chronology-and-common-paid-densities)
of the preceding theorem, but not the raw17 deductions
\(\mu=0,\ t=a/2\) or “both 13/14 live.” The genuine
\(j_6=12\) cutoff, \(F_7\) suffix injection and actual
\(r_0\in E_5\) still give \(A_{12,11}=0\) at the distinct
labels \(x,z\), and \(U_AA\) supported through 10.
The two actual supported rows give (6), \(p=xz\ne0\),
and \(J_2(a,p,q)=0\) unchanged: \(VYD\) has the same
two-tap identity at 11/12, and the common \(Q\)-read
interpolates affinely at \(x,z\) because the actual
\(U_AA\) is zero there. At most one of 13/14 is raw:
each raw read there would be a root of the nonzero
affine \(R_1\) in the exact \(U_A\) row. Its true
calibrated values are
\[
 R_1(t)=(t-a)/4,\qquad
 R_1(u)=-\frac{(2t-a)u(u-a)}{4t(a-2u)} .
\]
The denominators follow from the genuine inlet and
\(t\ne0\). The genuine four offpole zero tests at
\(u,t,v,w_*\) give, with \(J_4=(Y-u)(Y-t)(Y-v)(Y-w_*)\),
\[
        R_3(y)=4[R_1(y)Q_0(y)-c_0 J_4(y)]/(y-a),
                  \qquad c_0=R_1(a)Q_0(a)/J_4(a).
\]
Any raw read among 11/12 or 13/14 is a root of \(R_3\)
by the actual \(U_AA\) support and active \(h\) there.

### Preterminal living unit: \(239\)

An earlier living unit gives \(P(1)=0\) in the true
forward-clock Cauchy trace polynomial. Thus
\(\lambda=0,\ b_0=1/42\), and all five proper living
labels are Lobatto. If 17 were that unit, the only
possible \(\beta Av_0\)-reads would be 16 and 18
(strict zero at 15, and zero \(\beta\) at 17 and 19).
The true quadratic hull would give \(t=a/2\), impossible
for the two proper reflected Lobatto roots \(a,t\)
modulo five. The earlier unit cannot be 13/14 (the
first two new weighted labels are nonunit), 11/12
(\(xz\ne0\)), the proper pole, or 18. Thus it is at
most 10. The actual \(r_0\) is zero there and equals
its scalar model at this **living** read: \(P_5(0)=0\)
in reflected units, before comparison. Together with
the literal anchor \(P_5(1)=0\), the first four supported
densities now give the Gram determinant condition
\[
             (1485a^3-2310a^2+1134a-189)p-7a+7q=0.      \tag{7}
\]
The exact replay computes it on \(P_5=y(1-y)P_3\).

The five proper roots split simply modulo \(239\).
If 13/14 both live, they and \(a,u,t\) occupy these
five values; both 11/12 are raw by the physical
living count. For all sixty assignments up to
exchanging 13/14, \(R_3\) has unit cubic leader.
Use its unused root \(X\): if its monic coefficients
are \(1,b,c,d\), then \(q=-b-X,p=c+bX+X^2\)
for the two raw taps. The exact gcd of that cubic
with the quadratic (6) alone is one. If one of 13/14 is raw, its
clock is the unique actual root of \(R_1\), whose
slope is a unit in all 120 assignments. Divide
\(R_3\) by that linear factor to recover the raw tap
quadratic. Both 11/12 raw means its product/sum
must satisfy (6),(7); in the mixed role the living
tap is the remaining earlier proper label \(g\)
and substitute \(p=gX,q=g+X\) for the raw root.
All fail. Unit denominators and cubic leaders
make these tests valid in residue extensions.

### Sole living unit with zero Legendre component: \(283\)

If the \(L_6\) component vanishes, the sixth proper
label beyond the five Lobatto roots has zero pooled
ordinary weight by the degree-seven indicator test.
Only the proper pole \(a\) is doubled and can cancel.
Pooling actual \(U_AA=0\) at the pole gives \(R_3(a)=0\),
since both the ordinary and local \(\sigma\) totals
vanish and the \(h\)-pool is effective. Logarithmic
differentiation of its interpolated numerator at
\(a\), using \(Q_0'(a)/Q_0(a)=-2/a\), gives
\[
 \frac{2(u+t)-3a}{(a-u)(a-t)}
                      =\frac1{a-v}+\frac1{a-w_*}.
\]
With both 13/14 living this gives the cubic
\((2(u+t)-3a)(a-v)(a-w_*)-(2a-v-w_*)(a-u)(a-t)=0\).
If one is raw, name it \(v\) and use \(1/(a-v)=
R'_1(a)/R_1(a)\) before clearing denominators:
\(2/a+1/(a-u)+1/(a-t)+1/(a-w_*)=0\).
That cubic and the preceding one have respective
leaders \(5,-5\).

The five proper roots split simply at \(283\). The
unit cubic leader makes the actual \(a\) integral
over the proper root field there. For 60 assignments
in each case the replay tests all irreducible factors
of these cubics, of residue degrees \(1,2,3\) with
counts \(54,30,22\) and \(54,36,18\), respectively.
All denominators and the \(R_3\) leader are units.
Remove the actual pole root \(a\) from \(R_3\). If
13/14 both live, at most one of 11/12 lives and
its possible true label is the earlier proper
\(g\). Test the quotient's two roots or the
mixed \(p=gX,q=g+X\) as above, but now with
(6) and \(J_2\). If one of 13/14 is raw, remove
its actual \(R_1\)-root \(v\) as well. Both
11/12 raw would then require four distinct
roots of \(R_3\); just test both living labels
or the unique remaining raw root and either
of the two earlier living labels. Every case
fails (6) or \(J_2\). Irreducible-factor fields
and gcds check all extensions, not just
prime-field roots.

The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py)
verifies both finite calculations. Together with
the raw17 exclusion, equality at thirteen effective
\(h\)-pools now requires living 17, sole living
unit, and a nonzero Legendre component. In that
remaining case the proper pole cannot have zero
ordinary pool. If literal origin lives, its
cancellation would leave the effective Lobatto
rule with \(b_0=1/42\); if literal origin is raw
and no living zero (by the nonanchored label count),
it would leave six effective labels including
unit, impossible. Thus there are eight effective
ordinary labels in the first orientation and seven,
none zero, in the second. The latter case is excluded
by the shared argument below; living origin remains open.

## Thirteen effective pools require a living literal origin

**Scope.** Retain the tracked real width-19 ordinary order-12
aligned late-localized rank-sixteen, wholly raw rank-one
\(F_5\) phase with thirteen effective \(h\)-pools, in either
the tight or proportional anchored-raw ledger. The prior
exits give living 17, sole living unit, and a nonzero
Legendre component. Then the literal origin must live.
This does not exclude the living-origin phase or an
unrestricted width-19 tableau.

Suppose literal origin is raw. There are six distinct
proper living labels, none at either numerical endpoint,
and the sole living unit. The [shared actual physical cut](#actual-chronology-and-common-paid-densities)
gives distinct reflected \(x,z\) at 11/12, \(v,w\) at
13/14, \(u,t\) at 17/18, and \(a=Y_{15}=Y_{16}\).
Here \(a\) is proper, both 17/18 live, and \(u,t,v,w\)
are nonzero and offpole. At most one of 13/14 is raw
by the actual nonzero affine \(R_1\).
Write \(\rho_y=1-a/y\), \(\Delta=\rho_v\rho_w\ne0\),
and
\[
 k_4=99a^4-165a^3+90a^2-18a+1,\qquad
 s_T=4-20a+10\Delta+20a k_4/\Delta .
\]
The already paid (6), \(J_2\) say the actual two taps
have \(\rho\)-hull \(Q_T(Z)=Z^2-s_T Z+\Delta\):
(6) fixes \(\rho_x\rho_z=\Delta\), and substitution
in \(J_2\) gives the displayed sum. If a checkpoint \(v\)
is raw, the actual \(R_1\)-root gives
\(\rho_v=-\rho_u\rho_t\), hence
\(\Delta=-\rho_u\rho_t\rho_w\).

The reflected proper hull is \(L_6-\lambda T_*\),
\(T_*(y)=(y-1)D_5(y)\). By coprimality \(T_*(a)\ne0\).
The primitive cross-product
\[
 K(a,y)=\operatorname{prim}
       \left(\frac{L_6(a)T_*(y)-T_*(a)L_6(y)}{y-a}\right)
\]
uses exact polynomial division by \(y-a\). At the actual
pole it is a nonzero quintic with the other five proper
roots, distinct and different from \(0,1,a\). Thus its
leader, \(K(a,0)\), and \(K(a,a)\) are nonzero.

### One fifth-moment cut if an earlier proper label lives

Let \(f\) be any proper living label physically at or before
10. The actual \(r_0\in E_5\) vanishes there and the actual
\(F_5\) is wholly raw, so its **fifth** scalar
\(P_5=(1-y)R_4(y)\) satisfies \(P_5(f)=0\). For moments
\(m_j=\int_0^1 y^jP_5(y)\,dy\), the common paid rows
\(M,yM,\mathcal J(yL),(y^2-(x+z)y+xz)L\), with (6), give
\[
 (m_2,\ldots,m_6)
     =m_3((1-\Delta)/(3a),\,1,\,2a,\,10a^2/3,\,5a^3),
 \qquad m_3\ne0
\]
by the positive \(y^2(1-y)\) Gram. Also
\(\int_0^1 yP_5D_5=0\) (integrate \(L_6'=42D_5\)
by parts against the endpoint-zero \(y(1-y)R_4\)).
Hence \(m_1/m_3=20(k_4-\Delta)/(3a)\).

Let \(J\) be the hull of the four proper labels other
than \(a,f\), put \(r=(y-a)J\), and let \(E_i\) be the
elementary symmetrics of their four \(\rho\)-values.
The ordinary order-12 test of \(yP_5r\) has degree 11
and is zero at every living site: \(y,P_5\) cover the
endpoints, \(r\) covers five proper sites, and \(P_5(f)=0\).
From the displayed moments its integral times \(6a/m_3\)
equals \((yr)''(a)-2\Delta r'(0)+40(k_4-\Delta)r(0)\).
Dividing by \(2J(0)\ne0\) yields the shared relation
\[
                  (E_1+20a-5)\Delta+5E_4-E_3-20ak_4=0. \tag{A}
\]
Indeed \((yr)''(a)/(2J(0))=5E_4-E_3\),
\(r'(0)/J(0)=5-E_1\), and \(r(0)/J(0)=-a\).
No sixth scalar read is assumed. This identity alone just
re-encodes the earned fifth zero; it is not an eliminant.

### Physical tap conditions in the remaining inventories

When both checkpoints 13/14 live, use \(E_i\) for the
four normalized proper late clocks \(u,t,v,w\).
For raw taps, the actual \(R_3\) formula, transformed by
\(\rho\), gives zeros of the cubic
\[
 C(Z)=-Z^3+(E_1+10\Delta)Z^2+
       (10E_4-E_2-5\Delta)Z+\Delta+E_3-5E_4.
\]
For example let \(m=\rho_u\rho_t\). The normalized
\(R_1,Q_0,J_4\) factors in the actual interpolation give
\(Z C(Z)=\Delta(m+Z)(1-5Z+10Z^2)
-\prod_{j=u,t,v,w}(Z-\rho_j)\).
This divides only the pole factor. Put
\(R=E_1+10\Delta-s_T\). Dividing \(C\) by \(Q_T\)
leaves coefficients \(s_T R+10E_4-E_2-4\Delta\) and
\(\Delta(1-R)+E_3-5E_4\).

* **Both checkpoints live, both taps raw.** Exactly one
  proper \(f\) lives through 10. For its quartet as in
  (A), the linear remainder of \(C\) must be zero.
  Thus
  \[
  [(E_1-4+20a)\Delta-20ak_4][(4-20a)\Delta+10\Delta^2+20ak_4]
       =\Delta^2(E_2+4\Delta-10E_4).
  \]
* **One raw checkpoint, one raw tap.** Exactly one
  proper \(f\) lives through 10. Now the quartet in (A)
  is \(u,t,w\) and the living tap. Its normalized value
  is \(-E_4/\Delta\) since \(\Delta=-\rho_u\rho_t\rho_w\).
  Testing this value in \(Q_T\) gives
  \[
   \Delta^3+10E_4\Delta^2+(4-20a)E_4\Delta+E_4^2+20aE_4 k_4=0.
  \]
* **Both checkpoints live, one raw tap.** The sole
  earlier proper label \(f\) is the living tap, not
  an earlier zero of \(P_5\). Set \(X=\rho_f\ne0\).
  The raw tap is \(\Delta/X\). Testing \(X\) in
  \(Q_T\) and \(\Delta/X\) in the displayed remainder
  gives the two symmetric equations
  \[
  (1-10X)\Delta^2+X(X-4+20a)\Delta-20aXk_4=0,
  \]
  \[
  (10-1/X)\Delta^3+(E_1-5X)\Delta^2+
          X(X-E_2+10E_4)\Delta+X^2(E_3-5E_4)=0.
  \]
  The second uses \(s_T=X+\Delta/X\). It does not
  claim any early fifth-zero read.

Two living taps with both checkpoints living exceed the
six proper labels. One raw checkpoint with both taps raw
is excluded by the [reciprocal proof below](#raw-origin-double-raw-taps-both-13-and-14-must-live). For one raw checkpoint with both taps living,
the six proper labels are \(a,u,t,w,x,z\), and the
transformed quintic \((1-Z)^5K(a,a/(1-Z))\) must be
divisible by \(Q_T\). Its root product gives
\(K(a,0)\Delta^2+K(a,a)=0\). The two pseudo-remainders
against \(\Delta Q_T\), then this quadratic in \(\Delta\),
give resultants of degrees 125 and 125 in \(a\), reduced
to 65 and 85 with gcd one by the same actual guards below.
This is the separate audited double-living check.

### Exact receipts for the three displayed consumers

In each mode divide \(K(a,y)\) formally by \(y-f\), and
transform the quotient by \((1-Z)^4J(a/(1-Z))\).
Its leading coefficient is nonzero at actual \(f\),
since all four proper labels differ from zero. This
determines the symmetric \(E_i\). For the first two modes
use (A) as a linear relation in \(\Delta\), multiplying
the cubic by the cube of its coefficient before
substitution. If that coefficient is zero, both sides
vanish before projection, and the resulting homogeneous
polynomial equation is still necessary; no branch is
removed. In the third mode both displayed equations can
be reduced to quadratics locally, and take their formal
\(\Delta\)-resultant. Then take the \(f\)-resultant against
\(K(a,f)\). All content/guard removals use only
\(a,a-1,T_*(a),K(a,0),K(a,a),\operatorname{lc}_y K\),
and locally \(f,f-a\) and the quartic leader. All
are genuinely nonzero. No resultant assumes preserved
specialized degree to infer a finite-root zero.

The exact degrees, good places, sole retained \(f\) and
required \(\Delta\)-values are:
\[
\begin{array}{c|cc|c|c|c|c}
 &\deg\mathrm{Res}_f&\deg\mathrm{guarded}&p&a&f&\Delta\\ \hline
 \text{two raw taps}&255&135&193&47&147&85\\
 \text{mixed, raw checkpoint}&300&160&421&174&190&28\\
 \text{mixed, living checkpoints}&200&150&193&157&47&171
\end{array}
\]
The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py)
checks every projection. The three guarded pole polynomials are irreducible and
each displayed residue is simple with preserved degree.
The quintics have unit leaders and split into five
distinct proper residues there, so the actual proper
roots all reduce. In the first and third lines \(\Delta\)
must be a pair product from the four other normalized
proper roots, and in the middle it must be a negative
triple product. None gives the displayed required value.
This finite test concerns proper clocks only, with no
integrality assumption on any raw tap. Together these
exits exhaust raw literal origin in the two exact ledgers.

The previously narrower raw-16 obstruction remains pinned
at [dfd22c572](https://github.com/dzhang314/RKResearch/blob/dfd22c5723a81941443aa9687e260f060da7317c/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#raw-origin-in-the-proportional-ledger-physical-16-must-live),
including its [independent p149 replay](https://github.com/dzhang314/RKResearch/blob/dfd22c5723a81941443aa9687e260f060da7317c/ai-generated/research/erk12-thirteen-pool-lobatto-guards.py).

## Raw-origin double raw taps: both 13 and 14 must live

Keep thirteen effective \(h\)-pools in either the tight or
proportional residual, with raw literal origin. If 11 and 12
are both raw, then **13 and 14 both live**. This is independent
of the 15/16 orientation. No grade-six living read is identified
with its scalar model.

Suppose one of 13/14 is raw, call its clock \(v\), and name the
living clock \(w\). The six proper living labels are
\(a,u,t,w,f,g\); \(f,g\) are physically at or before 10.
The shared calibrated \(r_0\in E_5\) vanishes there and
\(F_5\) is wholly raw, so its actual scalar
\(P_5=(1-y)R_4(y)\) vanishes at the two living reads.
Put \(P=(y-u)(y-t)(y-w)\) and \(r=(y-a)P\).
The ordinary degree-eleven test of \(y^2P_5r\) is zero:
\(r\) kills four proper sites, \(P_5\) the other two,
and the factors \(y^2,1-y\) kill the two numerical endpoints.

For \(m_j=\int y^jP_5\), the four common paid densities
\(M,yM,\mathcal J(yL),(y^2-qy+p)L\), with (6), give
\[
 (m_2,\ldots,m_6)=m_3
 \left(\frac{1-\Delta}{3a},1,2a,\frac{10a^2}{3},5a^3\right),
 \qquad \Delta=(1-a/v)(1-a/w).
\]
The positive \(y^2(1-y)\) Gram gives \(m_3\ne0\).
The actual \(R_1\)-root at \(v\) gives
\(\Delta=P(a)/(utw)\), from the two calibrated affine reads.
Consequently the same integral, by the displayed moments, is
\(m_3[(y^2r)''(a)-2\Delta r(0)]/(6a)\).
Since \(r(0)=autw\), this proves
\[
                     \sum_{j=u,t,w}\frac1{j-a}=\frac1a.
\]
This short reciprocal identity uses neither \(J_2\) nor the raw
origin, only the proper living inventory and the actual fifth reads.

For raw origin, use the [same actual quintic](#thirteen-effective-pools-require-a-living-literal-origin)
\(K(a,y)\). The roots of \(Q(a,R)=\operatorname{prim}[R^5
K(a,a+1/R)]\) are the five reciprocals \(1/(y-a)\).
Its primitive leader \(G\) is proportional to \(K(a,a)\ne0\)
by simplicity of the actual pole root. The additive third
exterior action of the leading-coefficient-scaled companion of
\(Q\) measures all ten triple sums. Its determinant at the
required sum, clearing by the actual nonzero \(a\), has degree
100 and factors as \((2a-1)^4G^4A_{56}\) up to a constant.
Here \(2a-1\ne0\) by \(T_*(1/2)=0\) and coprimality of
the pencil, and \(A_{56}\) is irreducible.

Choose the simple place \(a=157\bmod193\). The quintic leader
is a unit and its roots reduce distinctly to \(37,47,51,143,147\),
none \(a,0,1\). The only reciprocal triple is the unordered
\(37,47,51\), so all role permutations give the same \(\Delta\).
The other two labels \(143,147\) must have zero fifth reads.
The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py)
instead gives \(P_5/m_3\) residues \(54,28\) by the same Gram.
All reductions concern proper clocks only, not the raw taps.

## Living origin and two raw taps: both 13 and 14 must live

Keep thirteen effective pools in the same tight or proportional
ledger, now with living literal origin, sole living unit, living
17 and nonzero Legendre component. If 11 and 12 are both raw,
then **13 and 14 both live**. This is independent of the pole
orientation. No other living-origin inventory is excluded.

### Three late roots and the actual slope at infinity

Suppose \(v\), one of 13/14, is raw, and \(w\) lives. Use
the already paid normalized taps \(Q_T\), \(\rho_j=1-a/j\),
\(\Delta=\rho_v\rho_w\ne0\) and \(k_4\) as above. Put
\(m=\rho_u\rho_t\) and let \(e_i\) be the three symmetrics
of \(\rho_u,\rho_t,\rho_w\). The actual \(R_1\)-root
has \(\rho_v=-m\), so \(e_3=-\Delta\). The same actual
\(R_3\) normalization yields
\[
 \frac{\Delta(m+Z)(1-5Z+10Z^2)
       -\prod_{j=u,t,v,w}(Z-\rho_j)}{Z}
 =-(Z+m)\bigl[Z^2-(e_1+10\Delta)Z+e_2+5\Delta\bigr].
\]
The other two raw roots are exactly the two taps. Comparing
with \(Q_T\) puts the actual late triple in
\[
 J(Z)=\Delta Z^3-[(4-20a)\Delta+20ak_4]Z^2
                                  -4\Delta^2 Z+\Delta^2 .
\]

The actual proper hull is \(L_6+\ell D_5\), with \(\ell\)
affine by the nonzero Legendre term. At the proper pole
\(D_5(a)\ne0\) by coprimality. Removing \(a\) and writing
\(\eta\) for the affine slope gives the other-root polynomial
\[
 K_\eta(y)=\frac{D_5(a)L_6(y)-L_6(a)D_5(y)}{y-a}
                   +\eta D_5(a)D_5(y).
\]
Thus \(J\) divides \(Q(Z)=(1-Z)^5 K_\eta(a/(1-Z))\).
Its formal pseudo-remainder gives three coefficients
\(v_i+\eta w_i\). Removing only factors of \(a,\Delta,D_5(a)\)
from their pairwise minors gives bidegrees
\((4,18),(6,23),(6,22)\) in \((\Delta,a)\). The three
formal pole resultants, stripping only \(a,D_5(a)\), have
degrees 121, 121, 153. Their common factor is
\(B_4 k_4^3 A_{78}\) up to content, where
\(B_4=99a^4-231a^3+189a^2-63a+7\) and \(A_{78}\)
is irreducible. Over the two quartic fields \(B_4,k_4\),
the minor gcds are \(1,\Delta\), respectively.

At the simple place \(a=10\bmod43\), one minor retains
degree in \(\Delta\), and their gcd reduces to \(\Delta-15\).
The residue vectors have \(w=0,\ v\ne0\). Some exact \(w_i\)
must therefore be nonzero; the actual slope is algebraic
but *nonintegral* at this place. Scale \(Q\) by \(\eta^{-1}\).
Its residue is the transformed \(D_5\) up to a unit,
with unit quintic leader and nonzero value at \(Z=1\).
The five proper reflected roots reduce simply to
\(2,9,22,35,42\), of which \(J\) retains \(9,22,42\).
Thus the two earlier actual living **forward** labels
reduce to \(42,9\). This uses projective infinity, not
a finite residue for \(\eta\).

### The actual early fifth reads exclude that residue

The common chronology leaves the first five seeded
nonzero positions \(5,7,8,9,10\). The tight core is
silent; in the proportional core any active raw contrast
is on the pole, not on these retained reads. The late
\(\sigma\) deletion is later. The actual supported \(r_0\)
vanishes through these positions, and \(F_5\) is wholly
raw. Put \(P(X)=P_5(1-X)/m_3\) from its true fifth model;
the common four earned moments and the \(y^2(1-y)\) Gram
give
\[
 P\bmod43=3X^5-4X^4+3X^3+20X^2+10X.
\]
The normalization \(m_3\ne0\) holds by the same positive
Gram. In characteristic zero \(P(0)=P(f)=0\) for either
earlier proper living \(f\). The zero prefix identifies
\(P\) with a nonzero multiple of the actual head through
the five retained reads. By the
[four-core calibration](erk12-nineteen-aligned-earlier-localized-reconstruction/FOUR-CORE-CALIBRATION.md)
the first two, with forward clocks \(A,B\), are raw, and
the [actual Hermite gate](ERK12-FOUR-CORE-HERMITE-GATE.md)
gives \(P(X)=P(A)F_r(X/A)\) at the first four reads, where
\(r=B/A\) and
\[
 F_r(X)=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2.
\]
In particular one of the two proper living \(f\)'s is
third or fourth. Choose it, so \(F_r(f/A)=0\) and
\[
 N_B=f(24f^2-45fA+20A^2),\quad D_B=30(f-A)^2,\quad
 B=N_B/D_B,\quad K_B=6N_B^2-15AN_BD_B+10A^2D_B^2.
\]
For \(P_h(n,d)=d^5P(n/d)\), the first-two ratio
requires \(G=A^5P_h(N_B,D_B)-P(A)N_B^3 K_B=0\).
The four pairwise coprime factors \(A,N_B,N_B-A D_B,J_f\),
\(J_f=10A^2-15fA+6f^2\), divide \(G\) exactly:
use \(P(0)=P(f)=0\), the identity at \(B=A\), and
\(N_B-fD_B=-fJ_f\). All four are nonzero at the true
clocks. They have unit leaders here, and \(G\) has
preserved degree 17, leaving a degree-nine integral
quotient of unit leader. This makes \(A\) integral;
no reduced distinctness of the raw clocks is assumed.

If the third is noncritical, the paid secant gives the
other third/fourth clock \(C=N_C/D_C\), with
\[
 D_C=N_B K_B(f-A)+A^3(fD_B-N_B)D_B^2,\quad
 N_C=A N_B K_B(f-A)+A^3(fD_B-N_B)N_BD_B .
\]
If its actual denominator were zero, the true secant
after dividing its constant term by \(A^3D_B^3\)
would force \((f-B)(B-A)=0\). If the critical third
is raw, take instead \((N_C,D_C)=(A,2)\) and \(f\)
fourth. In both branches use the actual
\(P(C)=P(A)F_r(C/A)\) cleared by \(A^5D_BD_C^5\);
nothing is divided at a residue clock. For \(f=42,9\)
this polynomial is coprime modulo 43 to the degree-nine
head quotient. Finally, if the critical third is living,
take it as \(f\). Then \(A=2f,\ B=7A/30\) from
\(F_r(1/2)=(30r-7)/16\); the true ratio has nonzero
residues 17 and 33. This exhausts the slice.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py)
with argument `living-origin-double-raw` for these checks.
The usual invocation retains the previous raw-origin
and Lobatto regression modes.

## Living origin and mixed taps: both 13 and 14 must live

**Scope.** Keep the actual real width-19 ordinary order-12 aligned
late-localized rank-sixteen, wholly raw rank-one \(F_5=U+\mathbb Rw\)
phase at thirteen effective \(h\)-pools, in either the tight or
proportional anchored-raw ledger. Suppose literal origin lives, 17 lives,
19 is the sole living unit, and the ordinary proper-node pencil has
nonzero Legendre component. If exactly one of 13/14 is raw, then 11/12
cannot consist of one raw and one living stage. This does not treat both
living checkpoints or both living taps.

### Two paid equations and a genuine fifth zero

Use the [common physical
cut](#common-paid-inputs-without-a-raw17-assumption), with \(v\) the raw
checkpoint, \(w_*\) its living peer, \(u,t\) the living 17/18, and
\(j,g\) the raw and living taps at 11/12 in either order. Let
\(a=Y_{15}=Y_{16}\) and \(\rho_y=1-a/y\), with
\(\Delta=\rho_v\rho_{w_*}\ne0\). These reflected clocks are distinct,
nonzero and off the pole except for the specified pair. The six proper
living labels are \(a,u,t,w_*,g,f\), where \(f\) is the unique proper
living label through physical 10. The two endpoint labels are literal
origin and terminal. In the actual calibrated first five retained
positions \(5,7,8,9,10\), exactly one is living; it is \(f\). Invariance
and \(h\odot U\subseteq\mathbb R\sigma\) make the seeds one and the core
correction zero at these active offpole positions.

The actual supported fifth column \(r_0\) is zero through 10, and
\(Ar_0\) is zero through 12 because \(A_{12,11}=0\). The former has
scalar \(P_5(y)=(1-y)R_4(y)\), with \(P_5(f)=0\) by wholly raw \(F_5\).
The four paid moments give
\[
(m_2,\ldots,m_6)/m_3=((1-\Delta)/(3a),1,2a,10a^2/3,5a^3),\qquad m_3\ne0,
\]
where \(m_i=\int_0^1 y^iP_5(y)\,dy\). These are the [same genuine fifth
moments](#one-fifth-moment-cut-if-an-earlier-proper-label-lives), not a
sixth scalar read. Write \(B(f)\Delta=N(a,f)\) for the fifth-zero
equation from the positive \(y^2(1-y)\) Gram inverse, with a common
integer scaling. The primitive of \(B\) is
\(B_4(y)=99y^4-231y^3+189y^2-63y+7\).

Let \(k_4=99a^4-165a^3+90a^2-18a+1\), \(W=4-20a+20ak_4/\Delta\), and let
\(s,p\) be the sum and pair sum of the proper late triple
\(\rho_u,\rho_t,\rho_{w_*}\). The actual affine \(R_1\)-root gives
\(\rho_v=-\rho_u\rho_t\), hence the triple product is \(-\Delta\). By
(6), \(J_2\), the taps \(r=\rho_g,\ z=\rho_j\) have \(rz=\Delta,\
r+z=W+10\Delta\). The actual \(R_3\)-root at the raw tap gives
\[
z^2-(s+10\Delta)z+p+5\Delta=0;
\]
this is the displayed normalized raw cubic after its known, distinct
raw-checkpoint factor. Subtract the tap quadratic to obtain
\(z(W-s)+p+4\Delta=0\).

The proper six-root hull is \(L_6(y)+\ell(y)D_5(y)\), \(\ell\) affine.
Here \(D_5(a)D_5(f)\ne0\) by coprimality and the nonzero Legendre
component. Solve the affine term at the two distinct actual roots
\(a,f\). The primitive polynomial with other four roots \(g,u,t,w_*\) is
\[
J(a,f;y)=\operatorname{prim}
\frac{(f-a)D_5(a)D_5(f)L_6(y)-[(f-y)L_6(a)D_5(f)+(y-a)L_6(f)D_5(a)]D_5(y)}
{(f-a)(y-a)(y-f)}.
\]
Division is exact in the polynomial ring. Write \(\ell_0=J(a,f;0)\) and
\(e_i/\ell_0=E_i\) for the elementary symmetrics of the four normalized
roots, from the coefficients of \((1-Z)^4J(a,f;a/(1-Z))\). Thus
\(\ell_0e_4\ne0\), \(E_1=s+r,\ E_2=p+sr,\ E_4=-r\Delta\). The equations
just paid give
\[
 \Delta^3+E_4(W+10\Delta)\Delta+E_4^2=0,\qquad
 (W+10\Delta)(W-E_1)+E_2+4\Delta-10E_4=0.
\]
The second left side simplifies to \(z(W-s)+p+4\Delta\). In particular no
new unearned tap or primitive equality is used. Let
\(S_0(\Delta),M_0(\Delta)\) be these cubics cleared by \(\ell_0^2\) and
\(\ell_0\Delta^2\), respectively. Do **not** divide the fifth-zero
equation by \(B(f)\) until its zero case has been checked.

### Exact norm degree without constructing its large coefficients

On \(B(f)\ne0\), substitute \(\Delta=N/B\) into the two cubics and clear
\(B^3\). Write \(S,M\) for the primitive results, dividing the second
numerator additionally by its exact factor \(a\) (which is nonzero).
Their \((a,f)\)-bidegrees are \((20,20),(15,16)\). Let \(\mathcal
N(a)=\operatorname{Res}_f(S,M)\), of naive degree at most 620. The
following are **characteristic-zero** factor and degree calculations.

At a finite point of a fibre, if the two local vanishing orders are at
least \(m,n\), the local contribution to the resultant order is at least
\(mn\). One direct justification is to make a generic linear change of
the two local parameters and use formal Weierstrass division on the first
function of order \(m\): its distinguished degree-\(m\) factor has all
\(m\) roots of parameter valuation at least one, since the coefficient of
degree \(i\) has valuation at least \(m-i\). The second function then has
valuation at least \(n\) on each. This computes the local quotient
length, which is invariant under the change of parameters. In the
original fibre, the Sylvester order dominates the sum of these lengths:
make a projective change in \(f\) so a polynomial nonzero on the fibre
has unit leader and use its Hensel factors, or first remove an overall
fibre factor. An overall fibre factor by itself contributes at least 16,
enough for the nonzero finite fibres below; at \(a=0\), \(S(0,f)\) is a
nonzero multiple of \(B(f)^5\).

* At \(a=0\), each of the four \(B_4(f)\)-roots makes \(N,B,\ell_0,e_i\)
  vanish: \(N(0,f)=B(f)\), \(\ell_0(0,f)=-B_4(f)\), and all normalized
  coefficients there are multiples of \(\ell_0\). The first cleared
  numerator has order at least five (two hull factors and three \(N,B\)
  factors). The second before division by \(a\) has order at least four;
  after division its order is at least three. The norm has factor
  \(a^{60}\).
* At a root \(a\) of \(B_4\), take each of the other three
  \(B_4(f)\)-roots. The degree-six hull is proportional to \(y^2
  B_4(y)\), since \(L_6+(1-22y)D_5=-20 y^2 B_4\); here \(D_5\) is coprime
  to \(B_4\). Consequently \(\ell_0=e_1=B=0\)
  (\(e_1=4\ell_0+a\,\partial_yJ(a,f;0)\)). The local orders are at least
  two and one. Thus \(B_4(a)^6\) divides the norm.
* At a root \(a\) of \(D_5\), each of the other four \(D_5(f)\)-roots
  makes \(J\) identically zero by its cross product. The same orders two
  and one give \(D_5(a)^8\).
* The exact \(f\)-resultant of \(B,N\) is a constant times \(a^4
  K_{12}(a)\). Each root of \(K_{12}\) has a common finite \(B,N\)-root,
  where the two homogeneous cubic numerators in \(B,N\) have order at
  least three. Thus \(K_{12}(a)^9\) divides. \(K_{12}\) is irreducible by
  the full-degree reduction mod 659. The four displayed guard polynomials
  are pairwise coprime.

For infinity let \(t=1/a\). Hats denote reversal with powers \(4\) for
\(N,\ell_0\), \(4+i\) for \(e_i\), and \(5\) for
\(W_N=(4-20a)N+20ak_4B\). The exact Gram identity
\[
  W_N\ell_0-e_1N=-N\ell_0+(5e_4-e_3)B
\]
makes the reversals \(t^{20}S,t^{15}M\), up to nonzero constants, of the
forms
\[
\begin{split}
 \widehat S &=\widehat N^2(\widehat\ell_0^{\,2}\widehat N+
      10\widehat e_4\widehat\ell_0 B)
      +t^3\widehat e_4\widehat\ell_0 B^2\widehat W_N+t^4\widehat e_4^2B^3,\\
 \widehat M &=\widehat N^2\,U_0+t^3V_0,\quad
U_0=-6\widehat N\widehat\ell_0+(40\widehat e_4-10t\widehat
e_3+t^2\widehat e_2)B .
\end{split}
\]
At \(t=0\), \(\widehat N\) and \(\widehat\ell_0\) are proportional
squarefree quartics, coprime to \(B\widehat e_4\). The specialization
\(\widehat M(0,f)\) has full degree 16, with exactly two local roots at
each of those four quartic roots. On each of its two branches there,
\(U_0\) is a unit and \(\operatorname{ord}_t(\widehat N)\ge3/2\); also
\(\operatorname{ord}_t(\widehat\ell_0)\ge1\) by the proportional
specialization. Every term of \(\widehat S\) has order at least four. The
other \(\widehat M\)-roots are integral because its leader is a unit.
Hence the reversal of the norm has order at least 32, and \(\deg\mathcal
N\le588\).

The executable evaluates the *fixed-size* Sylvester determinants and
reconstructs their full polynomials of cap 620 over 631 and 641. Both
degrees are 588, so the exact degree bound is sharp, with neither modular
leading degree lost. Delete just the proved factors, of total degree 232.
The resulting exact degree-356 polynomial has factor degrees
\((1,5,47,303)\) and \((9,17,63,267)\) at the two primes. Their
factor-degree subset sums intersect only in \(0,356\). Thus this exact
polynomial is irreducible, without constructing its large coefficients.

### Every finite factor and the exceptional fifth zero

The actual \(a=0,D_5(a)=0\) are forbidden by the inlet and the
proper-node pencil. If \(B(f)=0\) then \(N(a,f)=0\), so \(a\) is a root
of \(K_{12}\) by the exact resultant above (not also of \(B_4(a)\)). At
the \(K_{12}\) place \(a=105\bmod691\), the actual \(f\) is integral
since it is a root of \(B\) with unit leader, and the \(B,N\) residue gcd
is \(f-210\). The two original cubics in \(\Delta\) have full degree at
\((105,210)\) with gcd one. Their unit leader makes \(\Delta\) integral
there, so no zero, finite, or infinite alternative survives this
exceptional \(B(f)=N=0\) case.

Now \(B(f)\ne0\). When \(B_4(a)=0\), the three other exact
\(B_4(f)\)-roots already divide \(S,M\). At the place \(a=252\bmod631\)
both degrees persist and the gcd has degree three, so there are no
further exact common roots. When \(K_{12}(a)=0\), a common \(B,N\)-root
contributes an exact common cubic power to \(S,M\) by homogeneity. At
\(a=105\bmod691\) both degrees persist and the gcd \((f-210)^3\) has
degree three. Again every exact common root has \(B(f)=0\), already
excluded. Both place transfers use irreducibility of their pole
polynomials and a unit leader: any common monic divisor divides a monic
integral polynomial, is integral, and keeps its degree. Thus no exact gcd
degree is inferred from a potentially colliding denominator.

Only the irreducible degree-356 pole remains. At its simple place
\(a=327\bmod631\), the full-degree \(f\)-gcd is \(f-383\). The other
exact guards are units there; \(N/B,\ -e_4/(\ell_0\Delta)\) give
\(\Delta=602,\ g=220\). In particular \(D_5(a),D_5(f),f-a\) are units at
this place, so the actual affine pencil recovered from the two proper
roots has integral slope. No slope at infinity was discarded in the
derivation of the cross product or in either exceptional reduction.

### Actual initial-rank checks

In forward clocks write \(p=P_5(1-X)/m_3\), \(F=1-f,\ G=1-g\),
\(T_0=XD_5(X)\), and \(J_0Q=\int_0^X Q\). The normalized model \(p\)
agrees with one nonzero multiple of the actual head on the first five
retained reads since \(r_0\) is zero there. The multiple is nonzero:
otherwise the model has the literal origin and all five distinct nonzero
initial reads as roots, exceeding degree five. The calibrated head ratio
is \(r^3(6r^2-15r+10)\) with \(r\ne0\) and a negative quadratic
discriminant, so both first reads are nonzero. The one proper living read
in this prefix is therefore third, fourth, or fifth.

If it is third or fourth, reuse the [actual first-four Hermite gate and
cross-multiplication](#the-actual-early-fifth-reads-exclude-that-residue),
with **this** \(p,F\) at the finite \(631\) place. In particular the true
early head matches \(p\) on the first four; the noncritical secant is
symmetric in their third and fourth. If the third is critical and raw it
is \(A/2\); if it is critical and living take \(A=2F,B=7A/30\). The four
exact removed factors of the first-head equation \(A\,N_B(N_B-AD_B)J_f\)
are protected by distinct actual labels as in that gate, and have unit
leaders at this place. The replay obtains degree nine after these
divisions, both cross-multiplied read gcds one, and critical-living
residual 571. This does not use a read at a possibly vanishing residue
denominator.

If \(F\) is fifth, all four earlier reads are active raw. Write
\(q=p/[X(X-F)]\) and define the polynomial operator
\[
 \mathcal D(v)=\frac{J_0v-J_0v(F)T_0/T_0(F)}{X(X-F)}
 \quad(v(0)=0),\qquad R=\mathcal D(p),\quad
 \mathcal S=\operatorname{span}(q,Xq,R).
\]
The actual \(F_6\) living trace is the line of \(\tau=T_0(c)-\kappa
e_{19}\); its anchored raw kernel is \(U+wP_1\). Since \(Ar_0\) is zero
through 12, at those four raw positions \(R-\ell q\) vanishes for an
affine \(\ell\): subtract the true \(\tau\) component from
\(J_0p-Ar_0/m_3\) using its living read at \(F\), and compare with the
\(w\)-reads obtained from \(r_0=0\). On these offpole positions \(U\) is
pointwise zero and every \(q\)-read is nonzero since each raw head is
active. At \(G\), \(R(G)=0\), but \(p(G)\ne0\): the true row \(U_A(Y-j)\)
on \(r_0\) has only the living-tap read and gives
\[
 (U_A)_g(r_0)_g/m_3=a^2(a-j)/(12g(g-j))\ne0
\]
by evaluating \(U_A(Y-j)r_0\) and dividing by \(g-j\). The paid tap
product is \((1-a/g)(1-a/j)=\Delta\), and these moments have absolute
cost at most ten. If \(R-\ell q\) were zero identically then
\(\ell(G)=0\) and the actual \(Ar_0\) living reads, away from terminal,
would be a fixed multiple of \((Y-g)P_5(Y)\). The two genuine \(bY^k\)
tests \(k=3,4\) would give \(m_{k+1}/(k+1)=c(m_{k+1}-gm_k)\), forcing
\(a=g\) by the paid moments. This is false. Thus the monic hull \(G_E\)
of the four distinct earlier raw labels belongs to \(\mathcal S\), and
\(\dim\mathcal S=3\) (if \(R\in\operatorname{span}(q,Xq)\) the same four
nonzero \(q\)-reads would force \(R=\ell q\)).

Let \(F_*\) be the calibrated degree-five Hermite head matching \(p\) on
those first four after quotienting the invariant \(U\) along its
chronological pivots. It has a double origin zero. Consequently \(F_*-p=k
XG_E\). At the chosen place \(p'(0)=215\ne0\), so \(k\ne0\) in
characteristic zero. In the actual comparison \(B_{\rm cmp}=\pi A S_U\),
the lift of \(F_*-\gamma w\) has zero first four quotient reads, so its
strict advance has zero first five. Its genuine sixth pure discrepancy
makes \(J_0 F_*\) equal at those five reads to an affine head plus a
multiple of \(\tau\). After the read at \(F\) fixes the
\(\tau\)-coefficient, \(\mathcal D(F_*)-\ell_*q\) vanishes on the four
raw labels for an affine \(\ell_*\). Its degree is at most four, so it is
a multiple of \(G_E\), giving \(\mathcal D(F_*)\in\mathcal S\) and
\(\mathcal D(XG_E)\in\mathcal S\). This uses only true grade-six
comparison modulo \(U\), not a reduced tableau or a grade-seven pure
read.

But \(p/X=(X-F)q\) is a second, independent element of \(\mathcal S\)
with \(\mathcal D(p)\in\mathcal S\), since \(F\) is not a root of
\(G_E\). Hence the map \(h\mapsto\mathcal D(Xh)\) from \(\mathcal S\) to
\(P_4/\mathcal S\) has rank at most one. The characteristic-zero rank of
\([\mathcal S,\mathcal D(X\mathcal S)]\) is at most four, whereas the
unit five-column minor at 631 is nonzero. This exhausts the actual early
roles without any copied or transported seventh scalar model.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py) with
`living-origin-mixed`. Its checks use bounded integer arithmetic for the
finite-field norms and factor degrees, with no exact degree-588
coefficient expansion.

## Living origin and two living taps: no one-raw checkpoint case

**Scope.** Keep the actual real width-19 ordinary order-12 aligned
late-localized rank-sixteen phase, wholly raw rank-one \(F_5\), thirteen
effective \(h\)-pools, and either the tight or proportional anchored-raw
ledger. Keep living literal origin and physical 17, sole living unit 19,
and the nonzero Legendre component. If exactly one of 13 and 14 is raw,
then 11 and 12 cannot both live. This assertion alone does not cover
either other tap count or an unrestricted tableau.

### Three small, projective equations for the actual pair

Use the [common original
cut](#common-paid-inputs-without-a-raw17-assumption). In reflection
\(Y=I-C\), let \(a=Y_{15}=Y_{16}\), \(v\) be the raw checkpoint, \(w_*\)
its living peer, \(u,t\) the living 17/18, and \(x,z\) the living 11/12.
The six distinct proper living labels are \(a,u,t,w_*,x,z\), so the
calibrated first five retained positions \(5,7,8,9,10\) are all raw,
seeded, and at distinct nonzero forward labels. These effective offpole
raw reads kill the invariant core \(U\) pointwise.

Put \(\rho_y=1-a/y\), \(d=\Delta=\rho_v\rho_{w_*}\ne0\),
\(k_4=99a^4-165a^3+90a^2-18a+1\), and \(s_T=4-20a+10d+20ak_4/d\). The two
paid tap equations (6), \(J_2\) give the normalized quadratic
\(Z^2-s_TZ+d\) on \(\rho_x,\rho_z\). The actual raw checkpoint is the
affine \(R_1\)-root, so \(\rho_v=-\rho_u\rho_t\) and the normalized late
triple has product \(-d\). All these actual reflected labels are nonzero
and the offpole labels differ from the pole.

The six proper roots have hull \(L_6+\ell D_5\) with \(\ell\) affine.
Since \(L_6,D_5\) are coprime, \(D_5(a)\ne0\). Write
\[
 K_\eta(y)=\frac{D_5(a)L_6(y)-L_6(a)D_5(y)}{y-a}
             +\eta D_5(a)D_5(y)=K_0(y)+\eta D_5(a)D_5(y),\qquad
 Q_\eta(Z)=(1-Z)^5 K_\eta(a/(1-Z)).
\]
This removes the known root \(a\), not a physical stage. Its normalized
coefficients \(q_i\) satisfy \(q_5=-K_\eta(0)\ne0\) and the exact
factorization
\[
 Q_\eta/q_5=(Z^2-s_TZ+d)(Z^3-sZ^2+pZ+d),
\]
where \(s,p\) are the late triple sum and pair sum. Comparing columns for
\(Z^4,Z^1\) eliminates \(s,p\). With \(n=d s_T\), the following three
rows are zero:
\[
 \begin{split}
 A(q)&=d^2q_3+dnq_4-(d^3+dn-n^2)q_5-dq_1,\\
 B(q)&=d^2q_2-d^3q_4+nq_1-(d^3+d^2n-n^2)q_5,\\
 C(q)&=q_0-d^2q_5 .
 \end{split}
\]
They only used the tap quadratic and the physical raw-checkpoint product.
Apply \((A,B-A,C)\) to the separately known constant and slope parts of
\(Q_\eta\); the resulting vectors \(V,W\) satisfy \(V+\eta W=0\). Take
the three \(2\times2\) minors **without** solving a scalar equation for
\(\eta\) or dividing by a determinant. After removing only powers of the
known \(a,D_5(a)\), their \((d,a)\)-bidegrees are
\((7,22),(5,18),(5,17)\). The three pairwise pole norms have degrees
\(136,142,111\), reduced by just \(a,D_5(a)\) to \(133,139,110\). Their
exact gcd is \(B_4(a)k_4(a)A_{86}(a)\) up to content, where
\(B_4=99a^4-231a^3+189a^2-63a+7\) and \(A_{86}\) is irreducible. Over the
two quartic fields the exact common minor gcds in \(d\) are \(1,d\).
These exclude the quartics even if all slope entries vanished. Only
\(A_{86}\) remains.

For clarity there is also a real guard on \(C(q)\) itself. Put \(D=D_5\),
\(\mathcal H(a)=D(a)K_0(0)+K_0(a)\). Then
\[
 (D(a)-d^2)K_\eta(0)=\mathcal H(a)
  =aD(a)^2\left(\frac{L_6(a)+D(a)}{aD(a)}\right)' .
\]
At a simple proper root \(r\) of \(D\), its shifted Legendre equation
gives \(L_6(r)=-r(1-r)D'(r)\). Thus the rational function on the right
has each residue \(-(1-r)\) and a constant polynomial part. Its
derivative is \(\sum_r(1-r)/(a-r)^2>0\) for real \(a\) off those roots,
so \(\mathcal H(a)\ne0\). Thus \(D(a)-d^2\ne0\) at an actual candidate.
This was **not** divided out of the minor projection; its residue will
vanish.

At the simple \(A_{86}\) place \(a=36\bmod53\), all three minors retain
their \(d\)-degrees and their gcd is \(d-26\). This makes the actual
\(d\) algebraic and integral. The residual vectors are \(V=(34,12,43)\),
\(W=0\), so the actual algebraic slope \(\eta\) is not integral.
Equivalently the exact \(C(q)\) equation has slope coefficient
\(D(a)(D(a)-d^2)\), reducing to zero while its constant part is a unit.
After scaling by \(\eta^{-1}\), the reduced \(Q_\eta\) is the transformed
\(D_5\) times a unit, with full quintic degree and a nonzero value at
\(Z=1\).

### An actual early rank test, also at primitive infinity

Use forward clocks \(X\), and put \(p_5(X)=P_5(1-X)/m_3\) for the actual
\(r_0\) zero through 10. The [common paid
moments](#one-fifth-moment-cut-if-an-earlier-proper-label-lives) for this
column apply without the additional premise of any early proper living
zero: \(m_2,\ldots,m_6\) have the same normalized values
\(((1-d)/(3a),1,2a,10a^2/3,5a^3)\). Put \(J_0 v=\int_0^X v\),
\(T_0=XD_5(X)\), and \(q=p_5/X\). The actual sixth trace on living sites
is the line of \(\tau=T_0(c)-\kappa e_{19}\). Since \(Ar_0\) vanishes
through 12, \(J_0p_5-\zeta T_0\) vanishes at both actual living taps
\(1-x,1-z\) for a single scalar \(\zeta\). The true \(T_0\)-reads there
do not vanish by the proper hull.

Neither \(p_5\)-read at the two taps is zero. For example \(U_A(Y-z)r_0\)
has only its \(x\)-read by original support; the \(hP_3\) term in the
actual \(U_A=\beta L+h(Y-a)R_1\) drops and the ordinary \(\beta=bY\)
moment is
\[
 U_A(Y-z)r_0/m_3=\int_0^1 y(y-z)L(y)P_5(y)\,dy/m_3
  =a^2(a-z)/(12x)\ne0 .
\]
Here \(L=y(y-a)^2/4\), and \(d=(1-a/x)(1-a/z)\). The other role is
identical.

Let \(R=(J_0p_5-\zeta T_0)/X\), and let \(G_5\) be the hull of the five
initial raw labels. At those reads \(p_5\) is one nonzero multiple of the
head: otherwise its zero anchor and the five reads would kill it. The
anchored raw sixth kernel is \(U+wP_1\). Comparing the actual \(Ar_0\)
sixth pure discrepancy and the already zero \(r_0\) readings therefore
shows \(R-\lambda q\) vanishes at these five raw sites for an affine
\(\lambda\). It is not identically zero: equivalence \(J_0p_5-\zeta
T_0=\lambda p_5\) at the two distinct taps forces \(\lambda=0\), and the
double origin zero of the primitive compared with the simple one of
\(T_0\) then kills \(p_5\). So \(R-\lambda q\) is a nonzero multiple of
\(G_5\).

The calibrated Hermite head \(F_*\) agrees with \(p_5\) on the first four
reads, and has a double origin zero. At the selected place \(p_5'(0)\) is
a unit, so \(F_*-p_5=kXG_4\) with \(k\ne0\), where \(G_4\) is the
first-four raw hull. The genuine grade-six discrepancy of the advance of
the \(F_*\)-head difference gives, on the first **five** reads,
\(J_0F_*\) equal to an affine head plus some multiple of \(T_0\): in the
grade-six comparison modulo \(U\) the input is zero through four and the
advance is strict. This is only a comparison of original profiles.
Dividing by \(X\), its difference from an affine \(q\) and a multiple of
\(D_5\) is therefore a multiple of \(G_5\). Consequently for \(\mathcal
L(h)=J_0(Xh)/X\),
\[
 \mathcal L(G_4)\in\mathcal E=\operatorname{span}\{q,Xq,D_5,J_0p_5/X\}.
\]
If \(e\) is the fifth raw label, \(q(e)\ne0\) by its active head and
\((X-e)G_4=G_5\). The previous hull identity gives
\[
 \mathcal L\!\left(\frac{R(X)q(e)-R(e)q(X)}{X-e}\right)\in\mathcal E.
\]
Indeed the quotient is a nonzero multiple of \(G_4\) plus a multiple of
\(q\), and \(\mathcal L(q)=J_0p_5/X\). This is the independent early cut.
The quotient is polynomial in \(X,e\); its coefficient of \(e^4\) is
\(R_5 q(X)\) and higher coefficients are zero. Therefore testing it
modulo \(\mathcal E\) gives polynomials of degree at most three in \(e\).

At the \(53\)-place, the forward tap quadratic is \(3X^2-3X+24\) and
\[
 p_5=9X^5-5X^4+25X^3-2X^2+7X,\qquad
 T_0\bmod Q_x=0,\quad J_0p_5\bmod Q_x=-22X-2 .
\]
The tap quadratic has unit leader, so remainders of these polynomials
lift without losing the relation. The exact primitive remainder relation
makes \(\zeta\) algebraic over \(\mathbb Q(a,d)\) and **nonintegral** at
the place (some exact \(T_0\) remainder is nonzero because neither proper
tap is a \(D_5\)-root). Use \(R/\zeta\), whose residue is \(-D_5\); the
early cut is homogeneous in \(R\). This second infinity is treated
explicitly, independently of the affine-pole slope.

The displayed basis for \(\mathcal E\) has a unit four-row minor in
coefficients, hence its two annihilating tests lift integrally. With
\(R\) replaced by the scaled residue, the two cubic tests are
\[
 -7e^3-18e^2-3e+14,\qquad 5e^3+17e^2+8e-2\pmod{53}.
\]
They have full degree and gcd one. An integral lift of either test has
unit leader and degree three, so the actual raw \(e\) would be algebraic
and integral at an extension of this place, with an impossible common
residue. No splitting of the tap quadratic or advancement of a
transported seventh-grade vector is used.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py) with
`living-origin-double-living`. It leaves all earlier entry points
unchanged.

**One-raw checkpoint census.** In this same living-origin, tight or
proportional thirteen-pool residual, exactly one raw checkpoint at
13/14 is impossible: zero living taps at 11/12 was excluded by the
[double-raw
proof](#living-origin-and-two-raw-taps-both-13-and-14-must-live),
one by the [mixed
proof](#living-origin-and-mixed-taps-both-13-and-14-must-live),
and two by the argument here. This census only concerns
the one-raw-checkpoint case.

## Living origin, two living checkpoints and two raw taps

**Scope.** Real width-19 ordinary order-12, aligned late-localized
rank-sixteen with wholly raw rank-one \(F_5\), thirteen effective
\(h\)-pools, tight or proportional anchored-raw ledger, living literal
origin and 17, sole living unit 19, and nonzero Legendre component. This
excludes **both 13/14 living and both 11/12 raw** in that residual, not
the mixed-tap alternative or the unrestricted width.

### Two independent symmetric equations in the ordered physical cut

Use the [common paid cut](#common-paid-inputs-without-a-raw17-assumption)
. The proper living labels are the pole \(a\), the late \(u,t,v,w\)
(17/18 and 13/14), and one proper \(f\) through 10. The first five
retained reads \(5,7,8,9,10\) thus have precisely four raw reads and that
living read, all distinct, nonzero, seeded and outside the pointwise
core. Write \(d=\Delta=\rho_v\rho_w\ne0\), \(\rho_y=1-a/y\), \(E_i\) for
the elementary symmetrics of the four late \(\rho\)-labels,
\(k_4=99a^4-165a^3+90a^2-18a+1\), and \(W=4-20a+20ak_4/d\).

The two distinct raw taps have the paid normalized quadratic
\(Z^2-(W+10d)Z+d\). They are both roots of the actual \(R_3\)-cubic from
the
[physical tap formula](#physical-tap-conditions-in-the-remaining-inventories)
. Its linear remainder yields
\[
 (W+10d)(W-E_1)+E_2+4d-10E_4=0.
\]
Its constant remainder is exactly the already paid fifth moment (A); do
not count it again. One independent condition is that the two **physical
checkpoints** are a pair with normalized product \(d\). Set \(m=E_4/d\),
\(s=\rho_u+\rho_t\), \(b=\rho_v+\rho_w\). Then \(E_2-m-d=sb\) and
\(E_3-dE_1=(m-d)b,\ E_1m-E_3=(m-d)s\). Thus, **without dividing by
\(m-d\)**,
\[
 (E_4-d^2)^2(dE_2-E_4-d^2)-d^2(E_3-dE_1)(E_1E_4-dE_3)=0 .
\]
The actual fifth column is zero through 10 and \(F_5\) wholly raw, so its
scalar \(P_5\) truly has \(P_5(f)=0\). The late four-root polynomial
\(J(a,f;y)\), its \(\rho\)-coefficients \(E_i=e_i/\ell_0\) with
\(\ell_0=J(a,f;0)\ne0\), and the Gram relation \(B(f)d=N(a,f)\) are
exactly those in the
[mixed-tap projection](#living-origin-and-mixed-taps-both-13-and-14-must-live)
. They use the two true proper roots \(a,f\) in the affine pencil, not a
sixth-model read. In particular \(D_5(a)D_5(f)\ne0\).

### A bounded modular norm, with the exact characteristic-zero bounds first

Where \(B(f)\ne0\), substitute \(d=N/B\) in the two equations. Clear
denominators, take primitive parts, and remove the exact factors
\(a,a^6\) respectively, nonzero in the actual inlet. Call the resulting
polynomials \(M,P\), of \((a,f)\)-bidegrees \((15,16),(30,36)\); \(M\) is
literally the mixed-tap \(M\). For the pair numerator before division put
\[
 L_i=e_4B^2-\ell_0N^2,\quad E_q=e_2NB-e_4B^2-\ell_0N^2,\quad
 U=e_3B-e_1N,\quad V=e_1e_4B-\ell_0e_3N .
\]
The numerator is \(L_i^2 E_q-N^2B^2UV\). Let \(\mathcal
N=\operatorname{Res}_f(M,P)\), with naive degree cap \(1020\). Use the
characteristic-zero local resultant order bound from the
[same norm argument](#exact-norm-degree-without-constructing-its-large-coefficients)
: orders \(r,s\) of the two equations at a common finite point contribute
at least \(rs\). If either polynomial vanishes identically on a fibre,
use the other in the local Hensel product. If both do, their two
whole-fibre factors alone contribute 16+36, already more than the
required debit on any one fibre. The following valuations are all
characteristic zero.

* At \(a=0\) every root of \(B_4(f)=\operatorname{prim} B(f)\) makes
  \(B,N,\ell_0,e_i\) vanish as in the mixed proof. Before division the
  pair numerator is homogeneous of hull degree three and \(B,N\)-degree
  six, and the first has degrees one and three. Dividing by \(a^6,a\)
  leaves local orders three and three. There are four roots, so
  \(a^{36}\) divides.
* At a root of \(B_4(a)\), the three other \(B_4(f)\)-roots give \(J\)
  divisible by \(y^2\), by \(L_6+(1-22y)D_5=-20y^2B_4\). Here
  \(B=\ell_0=e_1=0\), so \(L_i,E_q,U,V\) all vanish. The local orders are
  one and three, giving \(B_4(a)^9\).
* At a root of \(D_5(a)\), the four other \(D_5(f)\)-roots make \(J\)
  identically zero. The hull degrees one and three give \(D_5(a)^{12}\).
* The exact \(f\)-norm of \(B,N\) is a constant times \(a^4 K_{12}(a)\),
  with \(K_{12}\) irreducible by its full mod-659 reduction. At any
  \(K_{12}\)-root there is a finite \(B,N\) common root; their
  homogeneous degrees three and six give \(K_{12}(a)^{18}\).

At infinity put \(t=1/a\), with the same hats as in the mixed proof:
\(t^4N,t^4\ell_0,t^{4+i}e_i\). The reversal of \(M\) has full
\(f\)-degree at \(t=0\) and two roots at each of the four simple roots of
\(\widehat N(0,f)\). On those eight branches
\(\operatorname{ord}_t\widehat N\ge3/2,\
\operatorname{ord}_t\widehat\ell_0\ge1\), from \(\widehat M=\widehat N^2
U_0+t^3V_0\) with \(U_0\) a unit there. Reversing \(L_i,E_q,U,V\) with
powers \(12,12,9,15\) gives the respective order bounds \(4,7/2,3/2,2\):
for example \(\widehat L_i=t^4\widehat e_4 B^2-\widehat\ell_0\widehat
N^2\) and \(\widehat V=t^2\widehat e_1\widehat
e_4B-\widehat\ell_0\widehat e_3\widehat N\). Then \(t^{30}P(1/t,f)\) is,
up to constant, \(\widehat L_i^2\widehat E_q -t^4\widehat N^2B^2\widehat
U\widehat V\), of order at least \(21/2\) on each branch. The other
\(M\)-roots are integral. Thus \(\deg\mathcal N\le1020-84=936\).

The fixed-size finite-field Sylvester checks attain 936. Removing only
the just-proved degree-348 guard product leaves degree 588; Gauss's lemma
makes this exact quotient integral. The full norm degree and the guard's
degree persist at the three primes. Over primes 1031, 1033 and 1039 the
factor degrees are respectively
\((3,11,12,29,45,66,118,304)\), \((1,1,1,1,5,7,7,8,8,9,17,29,494)\), and \((2,4,120,228,234)\). These reductions preserve their full degrees, and their possible factor-degree sums intersect only in \(0,588\), proving irreducibility of the exact normalized polynomial without constructing the degree-936 integer coefficients.

### Actual guards and the simple small prime

The \(a,D_5(a)\) factors are forbidden outright. The exceptional
\(B(f)=N(a,f)=0\) implies \(K_{12}(a)=0\) since \(a\ne0\). At its simple
place \(a=105\bmod691\), the integral \(f\) has residue \(210\) by the
\(B,N\)-gcd and the unit \(B\)-leader. The two original
\(\Delta\)-polynomials, before substituting \(N/B\), have full degrees
three and six there and gcd one. In particular \(\Delta\) is integral and
cannot specialize at infinity. This excludes the exceptional case.

For \(B(f)\ne0\), if \(B_4(a)=0\) the three other \(B_4(f)\)-roots
already divide the two exact polynomials; at \(a=252\bmod631\) the
full-degree gcd has degree three, hence there are no other roots. If
\(K_{12}(a)=0\) the exact common \(B,N\)-root contributes at least a
common cubic power. At \(a=105\bmod691\) the full-degree gcd is exactly
\((f-210)^3\), so again any exact common root has \(B(f)=0\). These
comparisons use the unit leader for the monic gcd so its exact degree
cannot drop at the chosen place.

At \(p=41\) all guard factors are units at \(a=16\), and the two
full-degree \(f\)-polynomials have gcd \(f-26\). Here \(M_f=4\) and \(M_f
P_a-M_aP_f=21\). Indeed the unique common simple \(M\)-root admits a
formal branch in \(a-16\), along which \(P\) has a simple zero by that
Jacobian; all other factors in the local resultant product are units.
Thus the irreducible degree-588 pole has a simple root modulo 41. Hensel
lifts that root even without needing a global leading-degree check at
this small prime. Irreducibility selects a place of the actual pole; full
\(f\)-degrees make \(f\) integral, with residue \(26\). The fifth-zero
equation then gives \(d=23\). This calculation uses the cross-multiplied
quartic throughout; no slope at infinity could have been lost. At the
selected place \(D_5(a),D_5(f),f-a\) are units, so the actual affine
interpolation specializes without a pole.

### Shared early gate, with no second living tap needed

The first two head reads are nonzero by calibration, so the earlier
proper \(f\) is third, fourth or fifth among the retained sites. For
third or fourth use the
[actual first-four Hermite and secant checks](#the-actual-early-fifth-reads-exclude-that-residue)
with this fifth polynomial. At the chosen place its degree-nine guarded
head polynomial is coprime to both cross-multiplied next reads; the
critical living-third residual is 30.

For fifth use forward \(p=P_5(1-X)/m_3,\ F=1-f,\ q=p/[X(X-F)]\),
\(T_0=XD_5\), and the operator \(\mathcal
D(v)=(J_0v-J_0v(F)T_0/T_0(F))/[X(X-F)]\) from the
[true mixed early-rank proof](#actual-initial-rank-checks) . The same
actual grade-six living trace and anchored raw kernel give \(R-\ell q\)
zero at the four raw sites, where \(R=\mathcal D(p)\). Here there is no
second earlier proper read. Instead if \(R=\ell q\), then \(Ar_0\) on all
nonterminal living reads would be an affine multiple \((\alpha+\gamma
Y)P_5\). The true marked moments give \(m_{k+1}/(k+1)=\alpha m_k+\gamma
m_{k+1}\) for \(k=2,3,4\); terminal is killed by the marks. The last two
force \((\alpha,\gamma)=(-a/2,1/2)\), and the first then forces \(d=0\),
impossible. This shows the same four-raw hull lies in \(\mathcal
S=\operatorname{span}\{q,Xq,R\}\). Its dimension is three: otherwise the
four nonzero raw \(q\)-reads force that same forbidden affine relation.
No grade-six scalar has been equated to an uncorrected living read.

The same Hermite first-four match gives \(F_*-p=kXG_E\), \(k\ne0\) since
at the selected place \(p'(0)=3\). The actual grade-six advance of the
first-four zero input yields \(\mathcal D(XG_E)\in\mathcal S\) exactly as
in the mixed proof. The independent \(p/X\) already maps into \(\mathcal
S\), so the characteristic-zero five-column rank minor must vanish. Its
residue is \(7\bmod41\), contradiction. This closes the stated
both-raw/both-live slice only.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py) with
`living-origin-both-live-double-raw`. The fixed-size integer modular
determinants and Frobenius degree checks do not construct the degree-936
integer coefficients.

This is complementary to the preceding
[one-raw census](#living-origin-and-two-living-taps-no-one-raw-checkpoint-case)
: here both checkpoints live. The remaining mixed tap inventory is
excluded below.

## Living origin: one raw tap with two living checkpoints

**Result.** In the real width-19, ordinary order-12, aligned late-localized phase \(\dim E_7=16\) with wholly raw rank-one \(F_5=U+\mathbb Rw\), thirteen effective \(h\)-pools and either the tight or proportional anchored-raw ledger, suppose the literal origin and physical 17 live, 19 is the sole living unit, and the Legendre component is nonzero. If 13 and 14 both live, the mixed placement with one of 11 and 12 raw and the other living is impossible.

### Actual normalized cuts

Use the existing common paid inputs and normalized tap quadratic of the tracked seventh-phase manuscript. Reflect the clock by \(y=1-c\). Its proper living labels here are \(a\) (the 15/16 pole), \(u,t\) (17/18), \(v,w\) (13/14), and \(f\), the single living 11/12 tap. There is no earlier proper living label. The earlier retained \(5,7,8,9,10\) are thus five distinct seeded nonzero raw reads, outside \(U\) pointwise. The other 11/12 tap is raw at \(j\); no order between \(f,j\) is presumed.

Put \(d=\Delta=\rho_v\rho_w\ne0\), \(r=\rho_f\), where \(\rho_y=1-a/y\), and let \(E_i\) be the elementary symmetrics of the four \(\rho\)-labels at \(u,t,v,w\). Every proper clock differs from \(0,1\); the six listed proper labels are distinct. Both taps, including the raw one, are distinct, nonzero and off the pole in the actual chronology. Hence \(a f r\ne0\), and \(\rho_j=d/r\). The true normalized \(Q_T\) gives \(r+d/r=4-20a+20ak_4/d+10d\), with \(k_4=99a^4-165a^3+90a^2-18a+1\). The true \(R_3\)-cubic at \(d/r\), adding \(d/r\) times the cleared first equation, gives
\[
\begin{aligned}
 (1-10r)d^2+r(r-4+20a)d-20ar k_4&=0,\\
 (E_1-4r-4+20a)d^2+[r(r-E_2+10E_4)-20ak_4]d
                   +r^2(E_3-5E_4)&=0.
\end{aligned}
\]
This is the same raw-tap normalization as the tracked raw-origin physical tap formula; the origin assumption is not used in the cubic. The actual split of the late quartet into pair products \(d,E_4/d\) also gives
\[
 (E_4-d^2)^2(dE_2-E_4-d^2)
                  -d^2(E_3-dE_1)(E_1E_4-dE_3)=0
\]
by expanding the pair sums. This does not divide by \(E_4/d-d\).

The six proper labels are actual roots of \(L_6(y)+\ell(y)D_5(y)\) for affine \(\ell\). As in the tracked mixed proof, use its two known distinct roots \(a,f\) to recover the same four-root polynomial
\[
 J(a,f;y)=\operatorname{prim}
 \frac{(f-a)D_5(a)D_5(f)L_6(y)-
 [(f-y)L_6(a)D_5(f)+(y-a)L_6(f)D_5(a)]D_5(y)}
 {(f-a)(y-a)(y-f)}.
\]
Coprimality gives \(D_5(a)D_5(f)\ne0\) in characteristic zero. Write
\((1-Z)^4J(a,f;a/(1-Z))=h_0 Z^4-e_1Z^3+e_2Z^2-e_3Z+e_4\).
The scalar leader \(h_0=J(a,f;0)\) is nonzero because the four proper clocks are nonzero; hence \(E_i=e_i/h_0\).
Multiply the first two equations by \(f^2,f^2h_0\), respectively, and the last by \(h_0^3\), calling the results \(A,B,P\). These are polynomial equalities in the actual \(a,f,d\). No claim that \(P_5(f)=0\) is used.

### Exact projective exclusions

Write \(A_2=f(10a-9f)\). If \(A_2=0\), \(f=10a/9\) and the actual linear equation is \((200a-39)d=200ak_4\). At \(200a=39\), \(k_4\ne0\), so this misses no finite solution. The exact substituted numerators of \(B,P\) have guarded degrees 19 and 54 and gcd one. Only \(a,a-1,10a-9,D_5(a),D_5(10a/9),200a-39,k_4\) are removed: the last would give \(d=0\) in this branch.

Keep \(A_2\ne0\). Take \(ld+m=\operatorname{prim}(\operatorname{prem}_d(B,A)/f)\) and \(H=\operatorname{prim}(\operatorname{prem}_d(P,A))\). Both exact pseudo-remainders are linear in \(d\); they vanish at a true root. If \(l=0\) then \(m=0\). Their \(f\)-resultant, up to constant, is
\[
 a^{15}D_5(a)^4 k_4(a)^2 H_8(a)U_9(a)S_{86}(a),
\]
where subscripts indicate degrees; \(U_9,S_{86},k_4\) are irreducible. The factor \(H_8\) is proportional to
\[
 D_5(a)^2 \left((L_6(a)+D_5(a))/(aD_5(a))\right)'.
\]
For real \(a\ne0\) off the \(D_5\)-roots this is nonzero: the rational function has a constant polynomial part, no pole at zero, and residues \(-(1-x)\) at its simple proper roots \(x\in(0,1)\), by the shifted Legendre equation. Its derivative is strictly positive.

For the three remaining factors use the exact good places \((p,a,f)=(23,9,9),(23,8,14),(31,7,6)\) respectively. At each the pole factor is degree-preserving, at least one of the \(f\)-polynomials \(l,m\) retains full degree, and their monic gcd is the indicated linear root. This forces \(f\) to reduce as shown; the original \(A,P\) modulo that place have \(d\)-degrees \((2,6),(1,6),(2,6)\) and gcd one. In particular the middle drop is harmless: \(P\) retains its degree and forces \(d\) integral. This is an exclusion of the exact \(l=m=0\) case, not a removed residue divisor.

For \(l\ne0\), form the primitive \(f\)-polynomials
\[
 M=\operatorname{prim}\frac{\operatorname{Res}_d(A,ld+m)}
 {(f-a)(10a-9f)},\qquad
 N=\operatorname{prim}\frac{\operatorname{Res}_d(ld+m,H)}{10a-9f}.
\]
Their \((a,f)\)-bidegrees are \((24,14),(41,28)\), and the only removed factors are genuine nonzero factors at this stage. Thus \(\mathcal N=\operatorname{Res}_f(M,N)\), with degree cap \(28\cdot24+14\cdot41=1246\), vanishes at an actual pole. This is a formal resultant: a specialized degree drop cannot discard a finite common root. The exact identity, up to nonzero rational constant, is
\[
 \mathcal N=a^{119}(B_4k_4)^3 Q_8^5 T_{19}^4 D_5^{32}S_{86}^2 H_8\ R_{594}.
\]
Here \(B_4=99a^4-231a^3+189a^2-63a+7\), \(Q_8\) is the primitive residual of \(M(a,0)/(a^6B_4)\), and \(T_{19}\) the primitive residual of the common \(M,N\) restriction to \(f=10a/9\) after stripping \(a^6\). The exact integer replay verifies this identity without a degree inference from modular samples: at each of the \(1247\) consecutive integers starting at one it verifies both \(f\)-leaders, computes the exact integer resultant and divides by the nonzero guard value. Exact Newton differences of these values vanish above degree \(594\) and the Newton coefficients after the factorial divisions are integers. The guard degree is \(599\); multiplying back gives a polynomial of degree \(1193\) agreeing at all \(1247\) points. The original resultant's degree cap therefore makes this an identity. At \(1289\) and \(1291\), the quotient retains its full degree and the exact Frobenius factor degrees are respectively \((1,3,7,17,19,547)\) and \((34,42,236,282)\). The possible sums of factor degrees intersect only in \(0,594\), so \(R_{594}\) is irreducible.

One cannot merely discard a pole factor because its apparent common \(f\)-root is forbidden. The nonzero \(B_4,k_4,Q_8,T_{19},S_{86}\) are irreducible. At their respective simple-residue choices \((p,a)=(13,8),(23,9),(13,12),(13,5),(43,33)\), the two \(f\)-polynomials retain their degrees and have a *linear* gcd. Over the corresponding characteristic-zero pole field, they already have one common root: respectively \(f=0,a,0,10a/9\), and a finite exact common \(f\)-root of \(l,m\). In the last case the two leaders of \(l,m\) do not vanish over the pole field, and neither \(f=0,a,10a/9\) is such a root by exact substitution. Hence it survives the factors removed from \(M,N\). The monic exact gcd has integral coefficients at the place, since a polynomial with unit leader vanishes on its roots, and its degree cannot exceed the residue gcd degree. Thus the indicated exact forbidden root is the only common \(f\)-root, including for \(S_{86}\) where it would give \(l=m=0\). This proves \(R_{594}(a)=0\).

At \(p=23,\ a=4\) the guard product is a unit, and the exact Newton quotient has a simple root. Both \(M,N\) retain their \(f\)-degrees and their gcd is \(f-10\). Independently \(M_f=11\) and \(M_fN_a-M_aN_f=9\), which also witnesses simplicity through the unique common \(M\)-root. Irreducibility selects a place of the actual pole. The full \(f\)-degree makes \(f\) integral and forces residue \(10\), and \(l=21\) is a unit: \(d=-m/l\) has residue \(20\). Here \(a,f,f-a,D_5(a),D_5(f)\) and the actual \(A_2\) stay units, so there is no hidden slope at infinity. This choice need not render the raw tap or its earlier clock values integral.

### Shared actual early test

Use the already tracked actual early rank test for five initial raw reads, as in the one-raw-checkpoint two-living-tap branch, now fixing the true grade-six \(\tau\)-coefficient at the *single* actual living tap using \(G=1-f\). In forward \(X\), set \(p=P_5(1-X)/m_3\), \(q=p/X\), \(T_0=XD_5\), \(J_0v=\int_0^Xv\). Its normalized moments from the same actual four paid densities are \(((1-d)/(3a),1,2a,10a^2/3,5a^3)\) for \(m_2,\ldots,m_6\), with \(m_3\ne0\). Since \(Ar_0=0\) through 12, the real grade-six living trace makes
\(\zeta=J_0p(G)/T_0(G)\). Set \(R=(J_0p-\zeta T_0)/X\). The grade-six anchored-raw kernel \(U+wP_1\), and the zero early reads of \(r_0\), again give \(R-\ell q\) zero at the five initial raw labels for affine \(\ell\).

It is not identically zero without needing a second living tap. Otherwise the genuine \(Ar_0\) on living sites, away from terminal, is \((\alpha+\gamma Y)P_5\) for constants \(\alpha,\gamma\). The actual \(bY^k\) moments for \(k=2,3,4\) (terminal killed) give \(m_{k+1}/(k+1)=\alpha m_k+\gamma m_{k+1}\). The last two force \((\alpha,\gamma)=(-a/2,1/2)\); the first then forces \(d=0\). Thus \(R-\ell q\) is a nonzero multiple of the actual five-raw hull \(G_5\).

Use the actual four-raw hull \(G_4\) of 5,7,8,9 directly. From the genuine polynomial column \((XG_4)(c)\) subtract its unique \(U\)-correction that clears the pivots 2,3,4,6. The correction changes none of the retained reads: the literal origin lives, and the early raw reads are active offpole so \(U\) is pointwise zero there. The corrected column is zero through physical 9, so its strict advance is zero through 10. Its discrepancy from \((J_0(XG_4))(c)\) is an actual \(F_6\) column, since \(AU\subset F_6\). On 5,7,8,9,10 this gives \(J_0(XG_4)/X\) equal to an affine multiple of \(q\) plus a multiple of \(D_5\), modulo \(G_5\), by the same true grade-six trace and raw kernel. Because \(G_5\in\mathcal E=\operatorname{span}(q,Xq,D_5,J_0p/X)\), we have \(\mathcal L(G_4)\in\mathcal E\) for \(\mathcal L(s)=J_0(Xs)/X\). The direct lift needs no Hermite or derivative guard. If \(e\) is the fifth label then \(q(e)\ne0\), \((X-e)G_4=G_5\), and hence
\[
 \mathcal L\left(\frac{R(X)q(e)-R(e)q(X)}{X-e}\right)\in\mathcal E.
\]
This is a polynomial test with two covectors: the coefficient of \(e^4\) is proportional to \(\mathcal L(q)\in\mathcal E\), so both have degree at most three. At \(23\) the actual \(\zeta\)-denominator \(T_0(G)\) is a unit, and the span has rank four. Solve for both covectors using a unit pivot minor, so they are integral and reduce to the tested covectors. The two reduced cubics are
\[
 -e^3-e^2+9e-1,\qquad -11e^3+2e^2+10e-1 \pmod{23}.
\]
Both retain their degree and their gcd is one. Thus the actual \(e\) would be algebraic and integral at an extension of the chosen place with an impossible common residue. No grade-seven projected read or uncorrected \(Ar_0\) scalar identification was used.

**Exact census with the preceding proofs.** In this same living-origin, living-17, sole-living-unit, nonzero-Legendre, tight or proportional thirteen-effective-pool residual, the common nonzero affine \(R_1\) forbids both raw checkpoints among 13/14; their two distinct active clocks would be its roots. The tracked one-raw census forbids exactly one. Both must therefore live. In this last case two living taps would require seven distinct proper living labels \(a,u,t,v,w,x,z\) whereas the living-origin inventory has only six. The tracked both-raw tap proof and this mixed proof finish the scoped residual. This is not a stage-count change or an exclusion outside the stated ingress.

Run the [exact mixed-tap replay](erk12-thirteen-pool-living-origin-both-live-mixed.py)
with Python, SymPy, and NumPy. No Lean certificate is claimed.

<a id="global-slack-raw-rank-at-most-twelve-effective-h-pools"></a>

## Global slack raw rank: the proper-pole ledger is impossible

Use the same actual aligned rank-sixteen late-localized wholly raw
rank-one phase. Let \(\varepsilon=1_{\{\sigma|_{\rm anchored\ raw}\ne0\}}\)
be the global raw rank debit and keep \(g=11+\varepsilon\). We exclude
this ledger **at a proper pole**; the \(g=11,\delta=0,\varepsilon=1\)
ledger, a numerical-zero pole, and other alignment phases are not
included.

The [anchored raw rank lemma](#anchored-raw-rank-and-the-physical-living-trace)
makes the physical living trace zero here, so the true terminal pure
is wholly raw. The terminal is the sole
living unit and the ordinary rule is exactly the seven effective
Lobatto labels, by the endpoint square test. The earlier
[off-root cap](https://github.com/dzhang314/RKResearch/blob/ba4bd95dd/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#global-slack-raw-rank-at-most-twelve-effective-h-pools)
is not needed in the proof below. Its original scope and the numerical-zero
pole case are not strengthened by this section.

At a proper pole, \(\varepsilon=0\) gives eight physical lives
including literal origin and the sole repeated living label at the
pole: the purely living local \(\sigma\) needs two living sites.
For \(\varepsilon=1\) there are seven distinct lives including origin.
The [genuine inlet moments](#the-resonant-pair-is-mandatory-lobatto-consequence)
make 16–18 living in either case. Indeed a raw 17 forces \(2t=a\)
by testing its weighted suffix on \((Y-a)(Y-t)\); then a raw 16
forces the other inlet quadratic by \((Y-u)(Y-t)\). Both fail at
proper Lobatto roots modulo five.

### The local bank determines early detection

Let \(\mathcal B\) be the separate anchored-raw clock-local \(W\)-kernel,
of dimension \(g-r-\delta\), containing \(U\). It has dimension at most
five: \(r\ge6\), and for \(g=12\) the case \(r=6,\delta=0\) would make
a nonzero proportional raw \(\sigma\)-restriction kill one of the six
nonzero head pools. Thus \(\dim(\mathcal B/U)\le1\), and any spare is
on just one clock. At least five effective \(h\)-pools are off the
\(T_0\)-roots by the [eleven-pool floor](#eleven-effective-second-adjoint-pools-are-necessary).
They require anchored raw reads. In the **one-spare** bank there is at
most one active raw overlap with a **nonterminal living \(T_0\)-root
away from the pole**: for \(g=11\) use \(r=6\); for \(g=12\) use
\(r+\delta=7\) and active raw 15 at the pole.

For a four-bank (\(\mathcal B=U\)), use the calculation in the
[previous calibrated section](https://github.com/dzhang314/RKResearch/blob/0011163af/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#the-four-dimensional-local-bank-would-give-early-detection):
the pivots are 2,3,4,6 and the head at 5 is nonzero. The same
pivots hold in the one-spare four-dirty or regular one-dirty
stage-6 branches. Here four-dirty uses only the original first-six
provider (the living proper clocks supply the two clean clocks);
one-dirty already detects the head at retained 5 by the true
\(X^2(X-2)^2\) primitive in the \(c_3=1\) normalization.
A dirty 6 or a clean 6 at a fresh label is its fourth pivot.

In the exception, clean 6 repeats \(c_5=2\). Both 5 and 6 are
retained and seeded, and the same nonzero primitive on their
common clock proves they are both raw. This spends the one spare
at 2: offpole the local raw rank is at most one, while at the pole
its rank is at most two with the actual late raw member, if present,
already retained. Thus no further early raw is retained at 2.
Before the fourth pivot, a fresh clean clock \(s\notin\{0,1,2\}\)
has \(u_s=0\) in the original \(U=\mathbb R d+uP_2\) formulas.
The true input \(Q(c)-Q(a_2)d/d_2\), \(Q=X(X-1)(X-2)\), vanishes
on the preceding clean \(0,1,2\) and dirty \(a_2=c_2\) rows.
Its discrepancy is zero at that candidate, so
\(JQ(s)=s^2(s-2)^2/4=0\), impossible. Thus before the fourth pivot
there is at most one base retained stage at 1 and one dirty at a
distinct \(a_2\). An added active raw at 0, a second retained stage
at 1, or a preterminal living read at 2 requires the single
offpole overlap. At the pole the two physical late roles leave
at most one earlier retained base read. So at most three extra
sites beyond 6 precede the fourth pivot, which is by 10.
In all cases actual \(F_5\) is detected through 10.

### Detect the cutoff before decoding the taps

Tail geometry always gives \(j_6\le12\). If \(j_6\le11\), the
[five model-detecting densities](#actual-injections-repeat-and-commutator)
at \(x=Y_{j_6}\) would be supported through 10: \(U_A\) is supported
through \(j_6\), and its last read is cleared by \(Y-x\).
At \(x=0\) the alternate last density is the same
\(VY(Y-v)(Y-w_*)\) test; the two later measured \(V\)-labels are
the only possible nonzero ones by the true repeat and quiet-score
calibration. The known nonzero determinants then make \(E_5\)
injective through 10, using early \(F_5\) detection. This contradicts
\(\dim E_5=11\). Hence \(j_6=12\), 13/14 are the two fresh \(V\)-reads,
\(U_{A,12}\ne0\), and \(A_{14,13}=0\).

Write \(x=Y_{12}\), \(z=Y_{11}\). In the weighted cutoff the true
\(R_3(y)=4[R_1(y)Q_0(y)-c_0J_4(y)]/(y-a)\) holds from the four
offpole zeros, with \(c_0\ne0\). At the actual pole the factor in
\(V,U_A\) is calibrated by the nonzero \(h\)-read of a pole
constituent, whether raw or living. Since \(Q_0(0)=0\) and
\(J_4(0)=utvw_*\ne0\), \(R_3(0)\ne0\).
Thus \(x\ne0\): a unit sixth read would be active \(h\) with
\(\beta=\sigma=0\) in the zero \(U_AA\)-row at 12.

The original \(F_7\) suffix injection through 11 uses \(U_A,V,VY\)
at 12–14 and \(bP_3,hP_1\) on the actual tail. Choose nonzero
\(r_0\in E_5\) zero through 10. Its model is nonzero, and the same
supported-density test through 11 gives \(r_{0,11}\ne0\).
Strictness and the suffix injection give \(Dr_0=0\).

* **Distinct taps.** The 12-read gives \(A_{12,11}=0\).
  The [polynomial five-row bank](#actual-chronology-and-common-paid-densities)
  gives (6) without requiring \(z\ne0,a\): the candidate 12 tap into
  11 is zero, so only 13/14 contribute to the later \(V\)-moments
  there. In (6), \(z=a\) gives \(-xB_*(a)=0\), \(z=0\) gives
  \(x=a\), and \(z=v\) gives \(v(a-v)(w_*-x)=0\) (similarly for
  \(w_*\)); all are impossible. A quiet raw offpole 11 would be
  a literal \(F_6\) axis with strict \(A\)-advance zero by the suffix
  injection, and hence deletable. At a scored offpole 11 the
  paid \(TA-R(Y)U_A\) relation with \((U_AA)_{11}=0\) forbids a quiet
  read or a mixed repeat with \(u,t\) by their calibrated ratios.
  This earns the actual nonunit offpole \(J_2\) cut.
* **Mixed repeat.** On the proper tap \(f=x=z\), use the same short
  five-density test: \(VB=Q(f)U_A\) at 12 by strictness, so
  \((VB-Q(f)U_A)A\) is supported through 10. Together with
  \(U_A(Y-f)\), its mark, \((U_AA)(Y-f)\), and \(U_A(Y-f)A\),
  it gives the five-density Gram without assuming a tap zero.
* **Both-raw repeat.** A quiet offpole 11 is deletable as above.
  For two active raw reads the local \(h\)-neutral contrast on
  11/12 belongs to true \(F_6\), so its strict advance is zero
  by the same suffix injection. Its 12-read forces \(A_{12,11}=0\)
  even without dividing by the clock difference. Equation (6)
  therefore gives the quadratic
  \(vw_*(a-2f)+f^2(v+w_*-a)=0\), \(f=x=z\). The live/live repeat
  is impossible offpole.

The affine \(R_1\) allows at most one raw checkpoint, and the five
proper Lobatto labels give the same role counts. The shared
[p239 replay](erk12-thirteen-pool-lobatto-guards.py) handles the
distinct and mixed-repeat cases as before. For both-raw repeats
the new quadratic is coprime to the original \(R_3\) in all 60
both-living roles, and to \(R_3\) divided by its raw-checkpoint
factor in all 120 one-raw roles (the fresh \(f\) differs from that
raw checkpoint). It uses no quartic interpolation, averaging
of raw stages, or projected seventh-grade rank.

Thus \(m\le10\) in the proper-pole global-slack ledger, contradicting
its tracked eleven-pool floor. In particular both former \(m=12\)
one-spare inventories \((g,r,\delta)=(11,6,0),(12,7,0)\) are
excluded. This does not alter the unrestricted real stage interval.

## The numerical-zero pole cannot carry the global-slack ledger

**Scope.** Real strictly explicit width-19 ordinary ERK12; actual aligned late-localized rank-sixteen phase, \(Y=I-C,\ \beta=bY=bA,\ h=2\beta A-\beta Y,\ L_4=hP_2,\ W=hP_3+\mathbb R\sigma=\operatorname{Ann}E_6,\ \dim F_6=7\), wholly raw rank-one \(F_5\) with its invariant four-core, and the actual resonant 15/16 inlet. Let \(g\) count anchored raw sites (all raw sites except literal origin) and \(\varepsilon=1_{\{\sigma|_{\mathrm{anchored\ raw}}\ne0\}}\). Keep \(g=11+\varepsilon\). This proof excludes numerical-zero pole \(c=0\), i.e. reflected \(a=Y_{15}=Y_{16}=1\). Together with the proper-pole proof at 82d47a7f, these exhaust the pole clocks in this ledger only. In particular \(g=11,\varepsilon=1\) does not enter.

**1. Actual raw pole read.** The [anchored raw rank lemma](#anchored-raw-rank-and-the-physical-living-trace) makes all \(F_6\) raw in the matched ledger. The [tracked terminal pure](https://github.com/dzhang314/RKResearch/blob/82d47a7f42e1757e4f285af3fe5f8e9c6b126813/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#global-slack-raw-rank-the-proper-pole-ledger-is-impossible) \(C D_5(C)\mathbf1-e_{19}/(42b_{19})\) is therefore wholly raw. Hence the living unit is solely physical 19, and all other living clocks are zero or proper \(D_5\)-roots. The ordinary quadrature has all seven effective Lobatto labels: if at most four proper labels are effective, \(X(1-X)\) times their squared hull has degree at most ten, vanishes at every effective label and integrates positively; if only zero is missing, \((1-X)D_5^2\) gives the same contradiction in degree eleven. This also shows the proper and zero choices exhaust the physical pole: its living member is not the terminal and cannot have \(c=1\).

If \(g=12\), ordinary support of at least seven labels forces literal origin living and exactly seven living sites. At least one of 15/16 lives, so their numerical-zero repeat of the literal origin is impossible. Thus \(g=11,\varepsilon=0\). If literal origin is raw, there are seven living sites at seven different labels; if it lives, there are eight physical living sites and precisely the one permitted duplicate is spent by origin and a living member of 15/16. In either case exactly one of 15/16 lives. The other is anchored raw and \(h\)-active by the physical tail; its \(\beta\)- and \(\sigma\)-reads are zero. In particular we do not assert that \(\sigma\) has no read on a raw literal origin, and do not need to decide whether 15 or 16 lives. Reflection interchanges the numerical endpoint names, not the tableau order.

**2. The genuine four-label derivative.** Use the [actual weighted inlet calibration](https://github.com/dzhang314/RKResearch/blob/82d47a7f42e1757e4f285af3fe5f8e9c6b126813/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#one-extra-backward-cost-propagates-the-physical-inlet-beyond-five-labels). On the original coordinates let \(U_A=VA\). The genuine rows are
\[
 U_A=\beta\,y(y-a)^2/4+h(Y-a)R_1(Y),\qquad
 U_AA=\beta\,M(Y)+hR_3(Y)+c_*\sigma,\qquad
 M(y)=yQ_0(y),\quad Q_0(y)=y(6y^2-15ay+10a^2)/120.
\]
Here \(R_1\) is affine with \(R_1(a)\ne0\), and \(\deg R_3\le3\). These are absolute costs four and five, respectively. They vanish at the actual 15/16 raw member: \(U_A\) is zero on the physical tail and strictness gives the same for \(U_AA\). Evaluating the second row there gives \(R_3(a)=0\).

Take \(u=Y_{17},t=Y_{18}\), and \(v,w\) the first two **new active numerical clocks in the reverse scan** after the initial three \(a,u,t\). These four are all distinct and offpole; no claim about their physical 13/14 placement is needed. There are enough active labels by the six head pools. The pinned [weighted cost-four chronology](https://github.com/dzhang314/RKResearch/blob/506de17a9e04f08a8de71b261048d97f28c8eecc/ai-generated/research/erk12-nineteen-aligned-fifth-localized-four-five/README.md#3-the-real-chronology-including-all-repeated-peers) gives \(U_A=0\) at both new measurements and on every strictly later read, including repeats: at the first new clock \(V\) vanishes strictly later; at the second, the already-paid \(VD=0\) with just the first new later \(V\)-label forces \(U_A=0\). Strictness gives \(U_AA=0\) at both. The same zeros at \(u,t\) follow from the tail. No first-six forward comparison, \(j_6\) placement, or extra \(VYD\) condition enters. The pinned weighted rows are used through the original 15/16 inlet, not a comparison after stage deletion.

At these four active readings \(\sigma=0\). Eliminating \(\beta/h\) at nonzero \(y\ne a\) shows that each is a root of \(N(y)=(y-a)R_3(y)-4R_1(y)Q_0(y)\). At \(y=0\), if it occurs, \(\beta=0\) forces \(R_1(0)=R_3(0)=0\) so the same root follows. Since \(N(a)=-4R_1(a)Q_0(a)\ne0\) and \(\deg N\le4\), \(N\) is a nonzero multiple of their four-label hull. Differentiate at \(a\) and use \(R_3(a)=0\), \(Q_0'(a)/Q_0(a)=-2/a\), to obtain
\[
 \frac{R_1'(a)}{R_1(a)}-\frac{2}{a}
   =\frac{1}{a-u}+\frac{1}{a-t}+\frac{1}{a-v}+\frac{1}{a-w}.
\]

**3. The endpoint contradiction.** Any raw among these four is a root of \(R_1\) by its zero \(\beta\)-read and nonzero \(h\)-read, so at most one is raw. If there is one, its simple affine factor cancels the corresponding reciprocal. At \(a=1\) the three remaining readings are living proper nodes in \(0<y<1\), so the resulting equality of \(-2\) to three positive reciprocals is impossible. This includes raw 17.

If all four live, their clocks are proper Lobatto roots. The two true calibrated reads \(R_1(t)=(t-a)/4\) and \(R_1(u)=-(2t-a)u(u-a)/(4t(a-2u))\), with the inlet \(t(a-2u)\ne0\), give
\[
 \frac{R_1'(a)}{R_1(a)}=\frac1a+\frac{ut}{a(a-u)(a-t)}.
\]
With \(a=1\) and \(P=1-u,\ Q=1-t\), the derivative equality becomes
\[
 \frac{1-2(P+Q)}{PQ}=\frac1{1-v}+\frac1{1-w}.
\]
The right side is positive, so \(P+Q<1/2\). The polynomial \(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\) satisfies \(D_5(1-X)=-D_5(X)\), and at \(0,1/10,3/10\) has values \(-1,427/6250,-653/12500\). The two distinct proper roots below \(1/2\) lie in \((0,1/10),(1/10,3/10)\); their reflected roots and \(1/2\) exhaust its degree. Thus \(P,Q\) are exactly the two small roots, so the left side is \(>(1-2(1/10+3/10))/((1/10)(3/10))=20/3\). The remaining distances \(1-v,1-w\) are at least \(1/2\), giving right side at most four. This is the last contradiction.

No coefficient sign, no physical reordering, no new modular proof, and no reuse of the proper-pole early rank or tap inventory is needed. The unrestricted stage interval is unchanged.

## The sixth terminal pure is not wholly raw

Keep the actual real aligned rank-sixteen phase, clock-local \(\sigma\),
wholly raw rank-one \(F_5=U+\mathbb Rw\) with its invariant four-core
and \(F_4\subset U,\ f_4=3\), and the true resonant physical inlet.
We exclude a wholly raw terminal pure \(\tau=T_0(c)-\kappa e_{19}\),
not width nineteen outside these hypotheses.

### The early cut in the remaining raw ledgers

The [anchored raw rank](#anchored-raw-rank-and-the-physical-living-trace)
gives \(g\le11+\varepsilon\). The separate local raw bank has
dimension \(g-r-\delta\ge4\), with at least six effective head
labels. If \(\varepsilon=1,\delta=0\), nonzero proportionality kills
the pole head pool, so its active raw label adds a seventh label.
Thus \(10+\varepsilon\le g\). The preceding two results excluded
\(g=11+\varepsilon\); in the two remaining ledgers, \((g,\varepsilon)
=(10,0),(11,1)\), the local bank is \(U\). The true \(h\odot F_3\)
product and invariant hull make offpole active raw reads singleton
and quiet raw axes literal pivots.

If \(\tau\) were wholly raw, the endpoint argument would give sole
living unit 19 and all seven effective Lobatto ordinary labels, with
every other living clock a root of \(T_0\). The [four-bank calibration](https://github.com/dzhang314/RKResearch/blob/0011163af/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#the-four-dimensional-local-bank-would-give-early-detection)
detects \(F_5\) through 10 unless clean 6 repeats clean 5 with
two retained raw heads at one clock. Offpole this is impossible.
At \((10,0)\) the raw pole rank is at most one, so it is impossible
there too, even if both late pole members live. The same holds at
\((11,1)\) with \(\delta=0\). If one late pole member is raw it is
\(h\)-active and retained (there is no later raw pole peer), leaving
at most one earlier retained raw pole read, also for \(\delta=1\).

The remaining exceptional 5/6 repeat is at a rank-two raw pole with
\((g,\varepsilon,\delta)=(11,1,1)\) and both late members living.
The raw pole is active and \(r=6\). The effective eleven-pool
floor requires five effective \(h\)-labels off the six \(T_0\)-roots;
only anchored raws can supply them, so the other five active raw
labels are all off-root. The ordinary census has eight physical
lives, literal origin living, and only the proper pole duplicated.
In the one-dirty normalization \(c_3=1\), the same true
\(Q(c)-Q(c_2)d/d_2\), \(Q=X(X-1)(X-2)\), as above
blocks a fresh clean clock other than \(0,1,2\) before the fourth
pivot: its primitive at a clean read is \(X^2(X-2)^2/4\).
Among physical 7–9 before that pivot, clock 2 has no further
retained raw (both slots spent) or living read (15/16 are later).
Zero has no new living or active raw read. Clock 1 has at most one
retained site (active raw or living, not both); a different dirty
\(c_2\) has at most one raw singleton. Quiet offpole raws themselves
give pivots. So the fourth pivot is by 9, and the nonzero retained
head at 5 again gives \(F_5\) detection through 10.

### One paid tap decoder and one split place

The [actual support cutoff](#detect-the-cutoff-before-decoding-the-taps)
now gives \(j_6=12\), two fresh nonunit \(V\)-reads \(v=Y_{13},w_*=Y_{14}\),
and the true \(F_7\) suffix injection through 11. The \(Y-a\) factors
of \(V,U_A\) use the scalar density zeros and an actual active \(h\)
pole read, not a raw member specifically. In the suffix \(U_A,V,VY\)
clear 12–14, \(bP_3\) clears the living pools, and \(hP_1\) separates
the pole \(h\)-pool from possible raw 17 before the actual \(b,h\)
independence clears a living pole pair. The same \(r_0\in E_5\)
zero through 10 has \(r_{0,11}\ne0\) and \(Dr_0=0\).

At a proper Lobatto pole, 17 is living: raw 17 would give \(2t=a\),
impossible modulo five since \(a\) reduces to 3 and \(t\) to 3 or 1.
Then raw 16 would give \(3a^2-4a(u+t)+6ut=0\), whereas the residues
are 4 if both \(u,t\) are proper and 2 if one is numerical zero.
At \(a=1\), living 17 means proper \(u,t\ne1/2\) by the inlet.
If 17 is raw, \(a=1,t=1/2\) and 13/14 are living by the original
\(V\)-read. The [true cubic formula](#actual-chronology-and-common-paid-densities)
then factors as \(R_3(y)=4\,R'_1\,(y-u)C_2(y)\), with constant affine
slope \(R'_1\) and
\[
 C_2(y)=\frac{Q_0(y)-k(y-t)B_*(y)}{y-a},\qquad
 k=Q_0(a)/[(a-t)B_*(a)],\qquad B_*=(y-v)(y-w_*).
\]
Thus it suffices to use the known quadratic \(C_2\), not reduce \(u\).
Also \(R_3(0)\ne0\) except possibly when raw17 has \(u=0\)
(\(C_2(0)\ne0\)). The sixth fresh \(x=Y_{12}\) is consequently nonunit
by the actual zero \(U_AA\)-read and \(x\ne u\).

With distinct \(x,z=Y_{11}\), \(Dr_0=0\) gives \(A_{12,11}=0\),
hence the paid (6), \(J_2\) identities. Equation (6) first excludes
\(z=0,a,v,w_*\); it need not exclude \(z=u,t\). A quiet raw offpole
11 is deletable by the true \(F_6\) axis and \(F_7\) suffix test.
Distinct raw taps are then \(R_3\)-roots, and when 17 is raw cannot
share its active offpole label \(u\), so they are \(C_2\)-roots.
If \(x=z=f\), both raws are impossible by the same deletion and
singleton. Hence \(f\) is a living reflection. The same five
repeat densities apply whether the two sites are mixed or both
living: \(U_A(Y-f)\), its mark, \((U_AA)(Y-f)\), \(U_A(Y-f)A\)
and \((VB_*-Q(f)U_A)A\) are supported through 10. The last follows
from the true tap identity at 12; none requires \(A_{12,11}=0\)
or that a repeated raw 11 be an \(R_3\)-root.

The [shared replay](erk12-thirteen-pool-lobatto-guards.py), mode
`wholly-raw-terminal`, splits the proper roots at 1021. It allows
every nonunit living label in \(\{1\}\cup\operatorname{roots}(D_5)\)
in reflection, allowing earlier living \(z=u,t\) and either allowed
repeat. It tests 336 assignments with living 17 and both checkpoints
living, 336 with one raw checkpoint, and 6 with raw17. An affine
\(R_1\) supplies the possible raw checkpoint to remove from the
cubic; for two raw taps in the full cubic (6) is quadratic in the
omitted root. The cubic and quadratic leaders and all denominators
are units where used, so actual finite roots are integral and
raw residue collisions do not lose solutions. All required
distinct-tap tests and repeat determinants fail.

<a id="numerical-zero-pole-with-one-anchored-surplus"></a>

At \(g=11,\varepsilon=1\) the [literal trace comparison](#literal-same-clock-comparisons-in-the-trace)
now forbids any same-clock nonanchored preterminal pair: it would
force \(\tau\) raw. This includes numerical zero at the physical
pole and both physical pole members living. The earlier narrower
[proof](https://github.com/dzhang314/RKResearch/blob/6888c3b12a97b6dc7b592b6411f395a4ecfcde72/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#numerical-zero-pole-with-one-anchored-surplus)
and its [exact replay](https://github.com/dzhang314/RKResearch/blob/6888c3b12a97b6dc7b592b6411f395a4ecfcde72/ai-generated/research/erk12-thirteen-pool-lobatto-guards.py)
remain pinned; the `numerical-zero-anchored-surplus` mode still runs
the zero-only check at 283. The unrestricted real stage interval
is unchanged.

## The terminal scalar hull and its overlap polynomial

Keep the same actual phase. The surviving ledgers have
\((g,\varepsilon)=(10,0)\) or \((11,1)\), with six-dimensional
anchored raw kernel \(U+wP_1\) and one-dimensional living trace
generated by the nonraw \(\tau\). Apply the [actual Cauchy
construction](#tight-anchored-raw-ledger-thirteen-effective-h-pools-at-most)
before its thirteen-pool specialization, with the [proportional
raw correction](#proportional-anchored-raw-pole-transfer-at-thirteen-pools)
when appropriate. It gives a true sixth pure
\(\xi=M_0(c)-I_0-r\), with anchored raw correction \(r\) and
\[
 M_0=(1-42b_0)L_6+b_0(X-1)L'_6,\qquad
 \xi-\lambda\tau\in U+wP_1,\qquad P=M_0-\lambda T_0,
\]
where \(b_0\) is the ordinary pooled weight at numerical zero.
In particular \(P(0)=1\) and \(P(1)=-\lambda\kappa\).

### Only the literal terminal can be a living unit

A preterminal living unit would give \(P(1)=0\) and hence
\(\lambda=0,\ b_0=1/42\). All physical living clocks would then
lie on the Lobatto grid: \(M_0=(X-1)D_5\) vanishes at their
nonendpoint labels. The ordinary seven effective labels follow
by the endpoint square test with effective zero. This does not
make the terminal pure raw.

The [shared tap decoder](#one-paid-tap-decoder-and-one-split-place)
applies to this frame too. In \((10,0)\) the raw local pole
rank is at most one; in \((11,1)\) the nonraw trace forbids
both pole members living, so the active late raw member spends
one local slot. The four-bank early detection and actual cutoff
are therefore unchanged. The distinction in the decoder is
\(\beta_{17}\ne0\) versus \(\beta_{17}=0\), not whether 17 lives.
At a proper Lobatto pole, \(\beta_{17}=0\) would give the same
impossible \(2t=a\) modulo five. At reflected pole \(a=1\),
it gives the same \(t=1/2\), two living checkpoints and
\(R_1(u)=0\), hence the same \(C_2\). The new possibility is a
living unit at \(u=0\), not a different polynomial.

In the true \(F_7\) suffix test, \(bP_3\) then clears the
combined unit read of 17 and 19. The earlier \(U_A,V,VY\)
tests already cleared 12–14, and \(hP_1\) separates the pole
\(h\)-pool from the actual \(h_{17}\)-read at zero. Since
\(h_{17}\ne0,\ h_{19}=0\), this clears 17, then 19 by the
pooled equation, and the true \(b,h\) pole separation finishes.
The sixth fresh \(x\) is again nonunit (if \(R_3(0)=0\) then
\(u=0\) is old); (6) excludes a distinct unit \(z\), and a
repeat has \(z=x\). Thus the possible living taps and checkpoints
are exactly within the nonunit sets tested by the existing
p1021 decoder, including the \(u=0\) option for which \(C_2\)
does not reduce \(u\). The same contradiction excludes any
preterminal living unit, without a new replay.

### Six proper living labels and the actual overlap budget

There are seven distinct nonanchored preterminal numerical
labels, without assuming thirteen effective \(h\)-pools.
For \(\varepsilon=1\) there are seven such physical positions
and no pair by the nonraw trace. For \(\varepsilon=0\) there are
eight, and any same-clock difference is a multiple of \(\sigma\).
The latter is nonzero with zero sum and has only nonanchored
preterminal support, so there is exactly its one pair. Thus
the seven labels consist of literal numerical zero (even
when origin is raw) and six distinct nonendpoint living labels.
Since \(P(0)=1\) and \(P\) vanishes on the latter six, \(P\) has
degree six with exactly those roots and \(P(1)\ne0\); no ordering
or interval constraint on them is asserted here.

Put \(G\) for the six-label effective anchored head hull and
\(H\) for the effective total \(h\)-pool hull, of degree \(m\).
The true Cauchy identity reads
\[
 H\,[\eta_0G(0)+\nu Z(A+BZ)]=ZGP\,S,\qquad (S,H)=1 .
\]
Consequently \(H\mid ZGP\). Writing \(\widehat P\) for the
monic normalization gives an actual monic polynomial \(K\):
\[
 ZG\widehat P=HK,\qquad \deg K=13-m\le2 .
\]
At any label \(x\), its multiplicity in \(K\) is
\(\mathbf1_{x=0}+\mathbf1_{G(x)=0}+\mathbf1_{\widehat P(x)=0}
-\mathbf1_{\eta_x\ne0}\). Thus an overlap or omitted effective
label costs an actual factor, not a physical coordinate.

At \(m=12\), if the physical pole is a head label \(c_p\), its
living member gives a double root of \(ZG\widehat P\) there
(in \(ZG\) if zero, otherwise in \(G\widehat P\)). Hence
\(K=Z-c_p\). All other head and proper living labels are
disjoint and effective. This charge is automatic in the tight
independent raw-pole ledger, where the active raw pole member
is one of the six heads. Here 11/12 cannot repeat: the same
actual cutoff makes 12 a fresh offpole label: the four-bank detection
only needs clean clocks and the raw slot bounds, not Lobatto data. Offpole two living
reads cannot repeat by the trace, two active raws cannot by
the local bank, and a quiet raw 11 is deletable by its literal
\(F_6\) axis and true \(F_7\) suffix injection. A mixed repeat
would use an additional overlap. This is a cut, not a tap
exclusion for all twelve-pool cases.

In the proportional ledger the pole is not a head, but its
total \(\eta_{c_p}\) is nonzero. The nonraw trace gives just one
living member at that clock and rules out its coincidence
with literal origin. If the total \(h\)-pool there were zero,
the zero sum of \(\sigma\) would extend its nonzero raw
proportionality to the sole living member, contradicting the
actual \(h\)-neutral inlet with nonzero \(\sigma\)-read.

## Two terminal-frame transfers

Keep the actual aligned rank-sixteen phase and the preceding
terminal frame. The following consequences use existing paid
rows and replays; neither excludes every twelve-pool case.

### A charged proper pole at twelve pools requires living origin

Suppose \(m=12\) and the proper pole is head-charged. The linear
overlap defect was spent at the pole, so the charged actual
cut makes \(x=Y_{12},z=Y_{11}\) distinct. In particular the
genuine \(r_0\in E_5\) is zero through 10, its model is nonzero,
and \(r_{0,11}\ne0,\ Dr_0=0\) by the actual \(j_6=12\) and
\(F_7\) suffix tests. Thus \(A_{12,11}=0\). If \(x=0\), its actual zero
\(U_AA\)-read would require \(R_3(0)=0\), whereas interpolation gives
\(R_3(0)=4c_0utvw_*/a\). Thus \(u=0\), contrary to freshness.
Equation (6) now excludes \(z=0,a,v,w_*\) before any division,
and the true \(J_2\) row is then paid on the original taps.

If literal origin were raw, there could be no living numerical
zero: a separate same-clock nonanchored read is forbidden by
the nonraw trace away from the proper \(\sigma\)-clock.
Hence \(b_0=0\), and the actual proper six-root pencil in
reflection is \(L_6(y)-\lambda(y-1)D_5(y)\). All six numerical
roots live, are simple and off both endpoints; any physical
repeat at the pole does not add a numerical root.

If 17 is raw, its actual \(V\)-read gives \(t=a/2\) and both
checkpoints living. The affine \(R_1\) has simple root \(u=Y_{17}\).
Every raw tap is active (a quiet raw 11 deletes by the same suffix),
is an \(R_3\)-root by its zero \(U_AA\)-read, and is different from
\(u\) by the offpole raw singleton. Thus each lies in \(R_3/R_1\). Interpolating the actual pencil at \(a,t\) gives
the same nonzero-Legendre quartic of the [three raw17
consumers](#one-quartic-three-exact-uses), with nonzero leader
by simplicity of the six proper roots. Each uses only this
proper-root census, the true (6), \(J_2\) and the raw root
tests, all now earned. Their [existing replay](erk12-thirteen-pool-raw17.py)
excludes raw17.

With 17 living the [raw-origin quintic and tap
consumers](#thirteen-effective-pools-require-a-living-literal-origin),
including the [reciprocal cut](#raw-origin-double-raw-taps-both-13-and-14-must-live),
have their full numerical and physical inputs. The proper quintic
after removing \(a\) is their same \(K(a,y)\), and offpole living
taps cannot repeat a prior living label. When an inventory requires
one or two proper living labels through 10, the true \(r_0\)
already vanishes there; wholly raw \(F_5\) gives the required
actual fifth zeros. Thus the existing three symmetric modes,
double-raw reciprocal and double-living checks apply without a
grade-six scalar read, a seeded comparison, or an \(m=13\) premise
after this ingress. They exclude raw literal origin in the stated
charged proper case.


### Completing the proper head-charged twelve-pool case

It remains to take living origin. Keep the same true distinct
tap cut above. First \(b_0\ne1/42\) and 17 lives. Indeed if
\(b_0=1/42\), the extra proper root of \(P\) beyond \(D_5\)
has zero ordinary pool by the degree-seven test described
below, so it must be the duplicated proper \(\sigma\)-clock.
The genuine \(U_AA\) has \(R_3(a)=0\): evaluate at an anchored
raw pole member, where \(\beta=\sigma=0\), or sum the two late
living pole reads, whose \(b,\sigma\)-pools are zero and whose
\(h\)-pool is nonzero by the actual \(b,h\) independence. If
17 is raw, \(t=a/2\), \(v,w_*\) live, and \(R_1(u)=0\).
The logarithmic derivative of the interpolated numerator
of \(R_3\) at \(a\) then gives
\(-4/a=1/(a-v)+1/(a-w_*)\). Thus
\(6a^2-5a(v+w_*)+4vw_*=0\), but modulo five \(t,v,w_*\)
reduce to 3 and \(a=2t\) to 1, giving 2. If 17 lives, the
same \(R_3(a)=0\) and the true distinct taps are precisely
the inputs of the [canceled-pole check](#sole-living-unit-with-zero-legendre-component-283).
It excludes this Legendre alternative. With \(b_0\ne1/42\),
a raw 17 is excluded by the same [proper quartic
consumers](#one-quartic-three-exact-uses) used above; they
do not require a raw literal origin once this pencil and
the actual tap cut are established.

#### One pole value and the seeded comparison

Use the five living-origin place selections already earned
*before* the early-read tests: [one raw checkpoint with two
raw](#three-late-roots-and-the-actual-slope-at-infinity),
[mixed](#living-origin-and-mixed-taps-both-13-and-14-must-live) or
[two living taps](#three-small-projective-equations-for-the-actual-pair),
and [two living checkpoints with two
raw](#living-origin-two-living-checkpoints-and-two-raw-taps)
or [mixed taps](#living-origin-one-raw-tap-with-two-living-checkpoints).
Their inputs are the same actual six proper labels and the
paid tap equations. Each earlier proper \(f\ne a\) required
by its inventory is through 10, so \(P_5(f)=0\) is a true
fifth read. A possible earlier living copy of \(a\) is not an
additional proper numerical label. The pole and overlap
parameter places \((p,a,\Delta)\) are
\((43,10,15),(631,327,602),(53,36,26),(41,16,23),(23,4,20)\).

The common paid model \(P_5/m_3=(1-y)\sum q_j y^j\)
has moments \(m_2,\ldots,m_6\) divided by \(m_3\) equal to
\(((1-\Delta)/(3a),1,2a,10a^2/3,5a^3)\).
At those places its value at \(a\) is respectively
\(30,7,39,29,7\), by the same five-by-five moment matrix.
Hence \(P_5(a)\ne0\): no earlier living site can echo the
pole through 10.

The true four-bank calibration has pivots \(2,3,4,6\).
The first five retained nonorigin reads \(5,7,8,9,10\)
have distinct nonzero labels: the charge rules out offpole
overlap, there is no earlier living pole, and at most one
earlier retained raw pole read. Let \(\pi\) be the actual
causal clockwise projection along \(U\), \(\epsilon=\pi\mathbf1\),
\(\omega=\pi w\), and \(p(X)=P_5(1-X)/m_3\).
If all five seeds are nonzero, the zero \(r_0\) reads give
\(\epsilon_i p(c_i)+\gamma\omega_i=0\) in this normalization.
Here \(\gamma\ne0\), or a nonzero fifth polynomial has six
roots including literal origin. Offpole retained raws have
nonzero head by singleton; a seeded raw pole read has it
by the nonzero pole value just paid.

Thus the old seeded early tests apply even when an earlier
raw read is at the pole. In the causal quotient an actual
sixth pure correction \(U+\ell(C)w+\zeta\tau\) reads as
\(\ell(c)\omega+\zeta\epsilon T_0(c)\) on the early prefix.
The polynomial-plus-head inputs are lifted in true \(E_5\)
with their \(U\)-correction; zero projected reads at the
retained sites and cleared pivots give actual zero through
that prefix, before the strict advance. Dividing the
resulting reads by their nonzero seeds gives exactly the
old first-four Hermite and raw-hull primitive tests, with
no pointwise-core or raw-clock integrality assumption.
None divides by an early raw clock's distance from the pole.

#### A rank test at the only possible invisible read

True \(E_5\) injectivity through 11 makes the retained
evaluation rows there independent. In particular any
zero seed there has nonzero head. Physical 5 is seeded.
A true \(E_4\) input vanishing through 6 with nonzero
primitive at 5 rules out a zero seed at 7, since its
advance vanishes through 7 and has nonzero head.
Four-dirty or fresh clean6 uses the calibrated input;
if 6 is dirty, \(Q=X^2(X-1)(X-2)\) corrected by
\(Q(c_2)d/d_2\) vanishes through 6 and \(J_0Q(2)=-4/15\).
At physical 8, choose a nonzero quartic or lower polynomial
vanishing at literal zero and the two previous seeded
labels. This two-dimensional space can satisfy the one
condition that its four pivot reads lie in true \(F_4\).
After that true \(F_4\) correction the input vanishes
through 7. If 8 were unseeded, its strict advance through
8 would have zero head coefficient, forcing the primitive
to have three double roots in degree at most five.
An invisible 9 is also impossible: the true Hermite gate
propagates through the fourth visible read at 10 because
the third clock does not recur, including on the
intervening invisible row.

So only a zero seed at 10 remains. The head coefficient of
\(r_0\) is then zero, and \(q=p/X\) has exactly the four
preceding seeded labels as roots. Write \(A,B\) for the first
two and \(r=B/A\). At those four sites the true normalized
head is proportional to the calibrated \(F_r(X/A)\).
The actual \(Ar_0/m_3\) is zero through 12; its pure
discrepancy has affine head coefficient \(\ell\).
At unseeded 10 the projected scalar and \(\tau\) reads
vanish, so \(\ell(c_p)\omega_{10}=0\), hence
\(\ell\) is a multiple of \(X-c_p\). Projecting the first
four reads and dividing by their nonzero seeds and clocks
therefore gives
\[
 J_0p/X\bmod q\ \in\
 \operatorname{span}\bigl(D_5\bmod q,\
                 (X-c_p) F_r(X/A)/X\bmod q\bigr).
\]
All three remainder columns are in the algebraic
clock/model field; the rank condition does not require
the head or trace multipliers to reduce.

At the same five places \(q\) has unit leader and four
simple nonzero roots. Their factor-degree patterns are
\((1,1,2),(1,1,2),(1,3),(1,1,2),(4)\).
The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py)
with mode `proper-charged-twelve-living-origin` checks the
five nonzero pole reads and all 12 ordered root pairs at
each place. In all 60 tests a rank-three minor is nonzero,
contradiction. This adds only the small remainder ranks
to the old place selections, not a new pole eliminant.

The preceding raw-origin and this living-origin transfer
exclude all **proper head-charged** \(m=12\) in the stated
phase. They do not exclude uncharged twelve-pool cases
or a numerical-zero pole.

### An uncharged proper pole at twelve pools requires a mixed repeat

Keep the same actual terminal frame, with a **proper** pole and
\(m=12\), but suppose that the pole is not in \(G\). We exclude
distinct actual 11/12 taps. This does not treat a numerical-zero
pole or exclude the remaining same-clock mixed tap.

The only uncharged raw ledgers are \((g,\varepsilon)=(10,0)\)
and the proportional \((11,1)\). In the first, every active
anchored raw label is a head, so neither late pole member is raw
and no earlier living read can echo their \(\sigma\)-pair. A
quiet anchored raw at the pole is a literal core pivot. In the
second, the late active raw pole member spends its sole local
raw rank slot and no earlier living pole copy is possible by the
nonraw trace. Therefore the early retained sites are offpole,
pointwise \(U\)-silent and seeded one. Every retained anchored
raw there is an active singleton with nonzero head; literal
origin and living sites have zero head. The same four-bank
calibration gives actual pivots 2,3,4,6 and \(F_5\) detection
through 10: a clean 5/6 raw repeat would require a second
retained raw slot at its clock.

The [actual support cutoff](#detect-the-cutoff-before-decoding-the-taps)
gives \(j_6=12\), the fresh \(V\)-reads at 13/14 and the true
\(F_7\) suffix injection. The nonpure \(r_0\in E_5\) zero through
10 has \(r_{0,11}\ne0,\ Dr_0=0\). If the taps differ, then
\(A_{12,11}=0\) and \(Ar_0=0\) through 12. The sixth fresh
\(x=Y_{12}\) is nonunit: \(x=0\) would give \(R_3(0)=0\) at its
actual \(U_AA\) zero, hence \(u=0\) by the four-label interpolation,
contrary to freshness. Equation (6) first excludes \(z=0,a,v,w_*\),
and then the true \(J_2\) is paid. A quiet raw 11 deletes by the
literal \(F_6\) axis and suffix injection. Each active raw tap
is \(R_3\)-roots, different from the calibrated living \(u,t\)
where \(R_3=-\beta M/h\ne0\), or from raw \(u\) by singleton.
A living tap cannot duplicate either living tail clock by the
nonraw trace.

The [nonzero-Legendre and living-17 prerequisites](#completing-the-proper-head-charged-twelve-pool-case)
above use the proper frame and the actual distinct cut just
earned, not the pole's membership in \(G\). The same is true
of the [raw-origin decoders](#a-charged-proper-pole-at-twelve-pools-requires-living-origin)
after their cut: raw origin and the proper pole imply no living
numerical zero by the trace, so \(b_0=0\). The six proper roots and
the required true early \(P_5\)-zeros are unchanged, excluding
raw origin. Take living origin henceforth.

For the five early retained positions \(5,7,8,9,10\), the linear
\(K\) can pay only one overlap of a head label with a proper
living label or with literal zero. If no such pair completes
through 10, these sites are distinct, nonzero and seeded, and
the [seeded comparison](#one-pole-value-and-the-seeded-comparison)
above uses just these local conditions and the true distinct
tap and inventory tests. It does not need global disjointness.

Otherwise there are exactly four distinct nonzero prefix
labels, and the two overlapping reads have unequal head at a
common clock \(\rho\) (including the possibility \(\rho=0\)).
Both \(r_0\) reads are zero, so its head coefficient vanishes.
Write \(r_0/m_3=p(C)\mathbf1+u_0\), \(u_0\in U\),
\(p(X)=P_5(1-X)/m_3\). The four nonzero labels are exactly the
roots of \(q=p/X\). The [true quartic input zero through 6](#a-rank-test-at-the-only-possible-invisible-read)
has nonzero scalar primitive at 5. Its actual advance vanishes
through 7; at these seed-one sites its \(F_5\) correction reads
as a common multiple of the head. This rules out a repeat of 5
or literal zero at 7, without assuming that the first two reads
are already distinct. The actual Hermite comparison then rules
out an unequal-head repeat at 8 and identifies the head, up to
scale, with \(F_r(X/A)\) on the first three distinct nonzero
labels \(A,B,S\), \(r=B/A\). No fourth-read identity is needed.

In the genuine grade-six primitive \(Ar_0/m_3\), the pure
correction is in \(U+\ell(C)w+\mathbb R\tau\) with affine
\(\ell\). At the two overlapping sites the actual primitive
vanishes, the scalar and \(\tau\) agree, \(U\) is zero, and the
heads differ, so \(\ell(\rho)=0\). Evaluating at \(A,B,S\)
and dividing their nonzero clocks shows that the three columns
\[
              J_0p/X,\qquad D_5,\qquad (X-\rho)F_r(X/A)/X
\]
have determinant zero on those three sites. The same five
place selections above apply: the required earlier proper
living root still gives its actual fifth zero even if a raw
head shares its label. At every place \(q\) has four distinct
nonzero roots and unit leader. The [same exact replay](erk12-thirteen-pool-lobatto-guards.py)
with mode `proper-uncharged-twelve-distinct` finds the determinant
nonzero on each ordered triple and for \(\rho\) either zero or
any of the four roots (600 tests). Only the three algebraic
columns are reduced, not the head or trace multipliers.

Therefore the taps coincide. The sixth fresh label is offpole
and nonunit as above. The nonraw trace excludes two living
members there; quiet-axis deletion and active raw singleton
exclude two raw members. Its living member cannot be numerical
zero, by the trace against literal origin even when origin is raw.
Thus only a proper mixed 11/12 repeat remains in this uncharged \(m=12\) slice. No distinct-tap
identity has been applied to that repeat.

#### A sixth-grade mass at the mixed tap

Keep the same proper uncharged mixed repeat and actual cutoff. The
following argument forces both literal origin and 17 to live.
No distinct-tap equation is used. Let \(f\) be the common
reflected tap, \(v=Y_{13}\), and \(w_*=Y_{14}\).

Write \(U_A=VA\), \(L(y)=y(y-a)^2/4\), \(M=\mathcal J L\), \(\mathcal J P=y^{-1}\int_0^y sP(s)\,ds\). The true paid row \(U_AA=\beta M+hR_3+c_*\sigma\) vanishes at 12. Since \(h_{12}\ne0\), \(R_3(f)=-\beta_{12}M(f)/h_{12}\). Hence
\[
 (U_AA)_{11}=M(f)\frac{\beta_{11}h_{12}-\beta_{12}h_{11}}{h_{12}}\ne0 .
\]
The raw member is \(h\)-active, the living member has nonzero \(\beta\)-read, and \(M(f)=f^2(6f^2-15af+10a^2)/120\ne0\) by the definite quadratic. Strictness makes the left side \(U_{A,12}A_{12,11}\); in particular \(Ar_0\) has nonzero read at 12.

Let \(P_5(y)\) be the model of \(r_0\) in reflection and \(m_j=\int_0^1 y^jP_5(y)\,dy\). The supported actual [repeat densities](#detect-the-cutoff-before-decoding-the-taps) are \(H,yH,(y-f)M,\mathcal J H,\mathcal J G-Q(f)M\), where
\[
 H=(y-f)L,\quad B_*=(y-v)(y-w_*),\quad G=(y-a)(y-a/2)B_*,
 \quad Q(f)=4\frac{(f-a/2)B_*(f)-60B_*(a)M(f)/(a^2 f)}{f(f-a)} .
\]
The initial four come from \(U_A(Y-f)\), its mark, \((U_AA)(Y-f)\), and \(U_A(Y-f)A\). The fifth comes from \((VB_*-Q(f)U_A)A\): the actual equality at 12 and zero reads after 12 make it supported through 10. These costs are at most six and pair against \(r_0\) using the true density against \(\beta=bY\). No vanishing of \(U_AA\) at 11 is assumed.

The first four rows on \(m_2,\ldots,m_6\) have signed minors \(a^2/460800\) times
\[
\begin{split}
 n_2&=-(a-2f)(a^2+2af-2f^2), & n_3&=-af(a^2-10af+6f^2),\\
 n_4&=2a^2f^2(7a-4f), & n_5&=10a^3f^2(2a-f),\\
 n_6&=5a^4f^2(5a-2f).
\end{split}
\]
The candidates \(n_4,n_5\) cannot vanish together, and the moment vector is not zero by the true anchor \(P_5(1)=0\) and the definite Gram on \(P_5/(1-y)\). Rescale \(r_0\) so these moments equal \(n_2,\dots,n_6\). Set \(Z=(Y-f)r_0\in E_6\), which vanishes through 12. Its strict advance is nonzero by the actually paid read
\[
 \beta AZ=(m_3-fm_2)/2=f^2(5a^2-6af+2f^2)\ne0 .
\]
Thus \(Z,e_{19}\) are independent (\(Ae_{19}=0\)). Together with the first nonzero reads of \(r_0\) and \(Ar_0\) at 11 and 12, these form a basis of the true \(E_6\) suffix after 10: \(E_6\) has dimension 14 and the first ten reads have rank 10 by actual \(E_5\) injectivity through 11. This needs no comparison at grade seven.

The local \(h\)-neutral column at the mixed tap belongs to \(E_6=\ker W\) as the tap is off the \(\sigma\)-clock. Normalize it to \(bq_f=1\) (its unique living read is nonzero). The suffix basis yields \(q_f=\alpha r_0+\gamma Yr_0+\delta Ar_0+\theta e_{19}\). Pair by \(bY^k\), \(1\le k\le5\):
\[
 f^k=\alpha m_k+\bigl(\gamma+\delta/(k+1)\bigr)m_{k+1}.
\]
The terminal read vanishes for \(k\ge1\); the genuine reflected scalar primitive is \(\int_y^1P_5(s)\,ds\). These are original paid ordinary moments. Also \(m_1=132m_6-330m_5+300m_4-120m_3+20m_2\) by \(\int yP_5D_5=0\): \(42D_5=L_6'\), the boundary term vanishes, and the derivative of \(yP_5\) has degree at most five. The \(k=2,3,4\) coefficient determinant is \(10a^6f^4(a-f)^2(5a^2-6af+2f^2)/3\ne0\). Substituting its exact solution into \(k=1\) and taking \(r=f/a\) gives the polynomial \(F(a,r)\) of bidegree \((5,6)\) in the paired replay. Its nonzero clearing factors are \(a,f,a-f\) and the displayed definite quadratic. This is one extra condition, independent of using the fifth repeat row.

#### Two uses of the same mathematical cut

**Raw 17.** If 17 is raw, the actual inlet gives \(t=a/2\) and 13/14 live. The zero-Legendre case \(b_0=1/42\) forces a canceled proper pool and hence the actual doubled living pole \(a\); this follows from the ordinary degree-seven \(X(1-X)D_5(X)\) test and the nonraw trace. Summing the two zero \(U_AA\)-reads there gives \(R_3(a)=0\), since their \(\beta,\sigma\) pools vanish and their \(h\)-pool is nonzero by the real inlet's \(b,h\) independence. The true four-label derivative, after canceling the affine raw-17 \(R_1\)-root, gives \(-4/a=1/(a-v)+1/(a-w_*)\). This is the same [mod-five obstruction](#completing-the-proper-head-charged-twelve-pool-case): \(t,v,w_*\) are proper \(D_5\)-roots reducing to 3, \(a=2t\) reduces to 1, and \(6a^2-5a(v+w_*)+4vw_*\) reduces to 2. Its derivation precedes any distinct tap assumption.

In the nonzero-Legendre case the [actual proper quartic](#one-quartic-three-exact-uses) \(K(y)\) at the known proper roots \(a,a/2\) has other proper roots \(f,v,w_*,h_*\). Its leading coefficient is nonzero by the six-root frame, and \(D_5(a)D_5(a/2)\ne0\) by coprimality with \(L_6\). Let \(K_S(r)\) denote the normalized \(K(ar)\). The fifth repeat density on the same \(n_j\) gives, with \(S=v+w_*,T=vw_*\),
\[
 af(20a^2-29af+12f^2)(S-a)+T(a^3-22a^2f+30af^2-12f^3)=0.
\]
Equivalently, putting \(r=f/a\), \(A_0=12r^2-29r+20,\ B_0=1-22r+30r^2-12r^3\), the other two actual roots in units of \(a\) satisfy \(r A_0(v/a+w_*/a-1)+B_0vw_*/a^2=0\).
Let \(C(g)=q_3g^3+q_2g^2+q_1g+q_0=K_S(g)/(g-r)\). For the omitted \(g=h_*/a\), Vieta and multiplication by \(-q_3g\) therefore give
\[
                  r A_0g(q_3g+q_2+q_3)+B_0q_0=0.
\]
Here \(q_3\ne0\), \(a\ne0\), and \(g\ne0\) by properness; there is no slope or invisible branch divided out.

The exact primitive resultant of \(K_S,F\) in \(r\) is irreducible of degree 80 over \(\mathbb Q\), with unit leader modulo 17 (residue 7) and simple root \(a=6\). This chooses a prime over \((17,a-6)\) of the actual pole field: the pole is integral at 17 and is a conjugate of that irreducible polynomial, so any place on the selected field extends to the roots of the actual quartic. Its leader is a unit there, hence every normalized proper root is integral. The reduced gcd of \(K_S,F\) is \(r-13\); the residual cubic at this \(r\) is \(3g^3-8g^2+7g+7\), and the last displayed relation reduces to \(8g^2-2g-8=0\). They are coprime over \(\mathbb F_{17}\). Thus raw 17 is impossible.

**Living 17 and raw origin.**

If literal origin is raw, a living numerical-zero read is forbidden by the nonraw trace away from the proper pole, so \(b_0=0\). The true [raw-origin proper six-root pencil](#a-charged-proper-pole-at-twelve-pools-requires-living-origin) then gives the pole quintic by removing \(y=a\) from \(L_6(a)(y-1)D_5(y)-(a-1)D_5(a)L_6(y)\). Its leader is nonzero by the exact six-root frame. Neither source of this ordinary polynomial depends on head charge or distinct taps. In units of \(a\), its quintic \(J_S\) has \(r=f/a\) as a root; the same true \(F(a,r)=0\) and repeat pair equation still hold.

The primitive exact resultant of \(J_S,F\) in \(r\) is irreducible of degree 70. At \(p=311\) its leader is 234 and \(a=18\) is a simple root. The quintic has unit leader there, the common root reduces to \(r=226\), and the four remaining quotient roots split distinctly as \(11,70,146,285\) in units of \(a\). Every actual proper candidate is integral at the extended place, by the unit leader. If both 13/14 live, they are two among these four roots, and the pair equation fails for all six unordered pairs. If one is raw, the two actual living tail clocks \(u,t\) and the other checkpoint \(w_*\) are three distinct choices among the four. The raw active checkpoint is the root of the genuine affine \(R_1\) with
\[
 R_1(t)=(t-a)/4,\qquad R_1(u)=-(2t-a)u(u-a)/(4t(a-2u)).
\]
The replay tests all 24 ordered triples after multiplying the normalized roots by \(a\); the calibration denominators and every slope are units before reducing the raw root. The pair equation fails in every role, even without demanding raw residue distinctness. Both checkpoints cannot be raw because their fresh active clocks would be distinct roots of that nonzero affine \(R_1\).

**Zero Legendre coefficient.** In the remaining living-origin,
living-17 case, \(b_0=1/42\) still forces the actual canceled
proper pole, so \(R_3(a)=0\) by the same summed read. The two
[previous canceled-pole cubics](#sole-living-unit-with-zero-legendre-component-283)
follow from the four-label derivative; the affine \(R_1\) term
cancels the raw checkpoint's reciprocal when present. Neither
cubic uses distinct taps. The same place at 283 has simple
Lobatto roots and cubic leaders \(-5,5\), both units. At every
cubic factor \(a\) remains a unit, and the shared mass polynomial
\(F(a,f/a)\) is nonzero: 106 both-live and 216 one-raw choices,
the latter testing either remaining proper node as the tap.

The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py),
mode `proper-uncharged-twelve-repeat`, checks the moment algebra,
both proper norms and the 283 extension. The remaining proper
uncharged \(m=12\) mixed repeat therefore has living literal
origin, living 17, and nonzero Legendre coefficient. This says
nothing about a numerical-zero pole or unrestricted width.

#### The first tap cannot be living

In this remaining proper mixed-repeat frame, suppose 11 lives.
For the same mass \(q_f\) and rescaled \(r_0\), the strict
\(Ar_0\)-read at 11 is zero. At this living site the genuine
\(r_0\)-read is \(P_5(f)\) because \(F_5\) is wholly raw.
The exact mass coefficient therefore gives
\[
  b_fP_5(f)=1/(\alpha+f\gamma)
           =-\frac{10a^4(a-f)}{f^2(6f^2-15af+10a^2)}.
\]
This argument is specific to physical 11; the corresponding
zero primitive is not true at physical 12.

Let \(\Pi=L_6+\ell D_5\), \(\ell\) affine, normalize the actual
reflected proper hull. Ordinary quadrature of
\(y(1-y)\Pi(y)/(y-f)\) yields
\(b_f f(1-f)D_5(f)\Pi'(f)=1/42\).
Both endpoints and all other proper roots have zero test
value, and the raw peer has no ordinary weight. The exact
divided differences against \(y(1-y)\,dy\) give
\(D_5(f)I_{L_6}(f)-L_6(f)I_{D_5}(f)=1/42\); the term
\(\ell'D_5\) integrates to zero. Thus, with \(R=P_5/(1-y)\),
\[
 f(6f^2-15af+10a^2)R(f)+420a^4(a-f)D_5(f)\Pi'(f)=0.
\]
Compute the affine slope from \(a,f\): the actual factors
\((f-a)D_5(a)\) and \(D_5(f)\) are nonzero by simple proper
roots and Legendre coprimality. Clearing the displayed
derivative denominator \((f-a)D_5(a)\), setting \(r=f/a\)
and stripping only \(a^7(r-1)\) gives \(E(a,r)\), of
\((a,r)\)-bidegree \((13,10)\).

Its resultant with the same \(F\) has exact irreducible
factors of degrees 2, 8, and 87. The first two have no real
roots by Sturm; the degree-87 pole selects \(a=172\) at
\(p=313\), a simple root with unit leader. Both \(E,F\)
retain their full degrees in \(r\) and have gcd \(r-251\),
so the actual normalized tap is integral and reduces to
251. The true proper quartic after removing \(a,f\) keeps
its leader, and its four reduced reflected roots are
\(23,112,142,202\).

Write \(\rho_y=1-a/y\). The same fifth repeat bank gives
\(\rho_v\rho_{w_*}=(r-1)^2/[r(12r^2-29r+20)]\).
If both checkpoints live, the replay rules out all six
proper pairs. If one is raw, the two calibrated living
\(R_1\)-reads give \(\rho_{\rm raw}=-\rho_u\rho_t\) at
its affine zero. The raw clock therefore reduces by
\(a/(1+\rho_u\rho_t)\), whose denominator is a unit in
all 24 ordered proper choices; the same pair equation
fails in every role. The same exact repeat mode checks
the weight identity, Sturm counts, and this place.

The surviving proper uncharged \(m=12\) mixed repeat
therefore has **raw 11 / living 12**, with living literal
origin, living 17, and nonzero Legendre coefficient.

#### A true first-five test for the remaining orientation

Keep the proper uncharged orientation just obtained: 11 raw,
12 living, literal origin and 17 living, and nonzero Legendre
coefficient. At most one of the fresh 13/14 checkpoints is
raw, by the actual affine \(R_1\).

Use the [actual repeat mass](#a-sixth-grade-mass-at-the-mixed-tap), its normalized \(r_0\) and \(P_5\) moments, and its paid \(F(a,r)=0\), \(r=f/a\). Let \(p(X)=P_5(1-X)\), \(q=p/X\), \(T_0=XD_5\), and \(J_0 b(X)=\int_0^X b(s)\,ds\). All five early retained positions \(5,7,8,9,10\) are distinct nonzero seed-one reads with \(U\) pointwise zero: the single Cauchy overlap is already spent on 11/12, and the proper uncharged pole has no earlier retained read. A raw early head is nonzero; a living early head is zero. Because \(r_0\) vanishes there and its head multiplier cannot vanish at five distinct nonzero roots of a nonzero scalar polynomial of degree at most five with literal origin also zero, the head reads there are proportional to \(p\). In particular \(q(e)\ne0\) if the fifth retained \(e\) is raw.

The pure discrepancy of the genuine \(Ar_0\) lies in \(F_6=U+wP_1+\mathbb R\tau\); take its sign so its living reads are \(\zeta T_0\) away from terminal. The actual normalized local mass is zero at the pole. The coefficient of \(Ar_0\) in its true suffix decomposition is
\(-3f^2(5a^2-6af+2f^2)/(10a^4(a-f)^2)\ne0\). Solving there,
and using that \(r_0\) has model read \(P_5(a)\) at a living pole member, gives
\[
 (Ar_0)_a=\lambda(a)P_5(a),\qquad
 \lambda(a)=\frac{a^2(a-f)}{6(5a^2-6af+2f^2)}.
\]
Thus \(\zeta=[J_0p(1-a)-\lambda(a)P_5(a)]/T_0(1-a)\), with nonzero denominator by properness and nonzero Legendre. This is an actual pole read, not an assertion that \(Ar_0\) is a scalar on all living sites. Write \(S=(J_0p-\zeta T_0)/X\).

Let \(G_5,G_4\) be the monic hulls of the five early retained clocks and their first four. The true zero \(Ar_0\) reads through 11 imply \(G_5\) is proportional to \(S-\ell q\) for an affine \(\ell\). This polynomial is nonzero: otherwise on all proper living sites \(Ar_0\) would be an affine clock multiplier of \(P_5\); pairing \(bY^k\), \(k=2,3,4\), would violate the already checked nonzero mass determinant on the columns \(m_k,m_{k+1},m_{k+1}/(k+1)\). The literal-origin profiles vanish by the true anchor and strictness, and the marks kill terminal. Thus \(S-\ell q\) has exactly those five roots and degree five.

Lift \(X G_4\) in true \(E_5\), subtracting the unique \(U\)-correction at pivots \(2,3,4,6\). It changes none of the retained reads and is zero through physical 9. Its actual advance is zero through 10 and has a genuine sixth pure discrepancy, including the \(AU\) correction. Applying the same decomposition on the five early reads gives
\[
 \mathcal L G_4\in\mathcal E=\operatorname{span}(q,Xq,D_5,J_0p/X),
 \qquad \mathcal L b=J_0(Xb)/X.
\]
Indeed those reads give membership modulo \(G_5\), and \(G_5\in\mathcal E\). These statements use only true grades five and six; there is no seventh-grade profile transfer.

If the fifth clock \(e\) is raw, \(q(e)\ne0\) and \((X-e)G_4=G_5\), so
\[
 \mathcal L\left(\frac{S(X)q(e)-S(e)q(X)}{X-e}\right)\in\mathcal E .
\]
In fact the divided numerator is
\(q(e)[(S-\ell q)/(X-e)+\ell' q]\), so the affine term
is allowed by \(\mathcal L(q)\in\mathcal E\).
The \(e^4\) coefficient is in \(\mathcal E\), since it is a multiple of \(\mathcal L(q)\). Thus two quotient covectors give cubics. If an earlier proper living \(g\) exists, put \(G=1-g\). Its true fifth zero and zero sixth advance give \(q(G)=S(G)=0\). For a raw fifth \(e\), divide the last polynomial by the actual nonzero \(e-G\); it is divisible as a polynomial in \(e\) before reduction, and the two quotient tests are now of degree at most two. If the fifth read is itself this living \(G\), do **not** divide by \(e-G\) or by \(q(e)\). Instead
\[
 \mathcal L(S/(X-G))\in \mathcal E+\mathbb R\mathcal L(q/(X-G)).
\]
This follows by dividing \(S-\ell q\) in \(X\) and using \(\mathcal L(Xq/(X-G))=\mathcal L(q)+G\mathcal L(q/(X-G))\).

#### The two checkpoint inventories feed the same test

The six proper living labels are roots of the actual reflected pencil \(\Pi=L_6+\text{affine}\cdot D_5\). The four after removing \(a,f\) have the true quartic \(K(y)=D_5(a)D_5(f)\Pi(y)/(20(y-a)(y-f))\), computed by interpolation at \(a,f\). Its leader, \(K(0)\), and \(K(a)\) are nonzero by the six distinct proper roots. The same true fifth repeat density gives
\[
 \Delta=\rho_v\rho_{w_*}=\frac{(r-1)^2}{r(12r^2-29r+20)},\qquad \rho_y=1-a/y .
\]
The guards here are \(r\ne0,1\), the real definite quadratic, and the nonzero proper/literal active checkpoint clocks. A raw checkpoint is nonzero by the genuine \(R_1\)-root formula.

**Both checkpoints living.** The four remaining proper roots are \(u,t,v,w_*\). Set \(\sum_{i=0}^4 k_i z^i=(1-z)^4 K(a/(1-z))\), with \(k_4=K(0)\ne0\). Pairing its four \(\rho\)-roots into two pairs gives the complementary pair-sum resolvent in \(x=k_4\Delta+k_0/\Delta\):
\[
 x^3-k_2x^2+(k_3k_1-4k_0k_4)x+
 4k_2k_0k_4-k_3^2k_0-k_1^2 k_4=0 .
\]
This is the cubic with roots \(k_4(\rho_i\rho_j+\rho_k\rho_l)\) for the three unordered partitions. Clearing the nonzero numerator and denominator of \(\Delta\) gives the pair polynomial of \((r,a)\)-bidegree \((30,36)\). Its formal \(r\)-resultant with \(F\) has degree 276. Its full-degree modular factor partitions are \((7,36,233)\) at 19 and \((17,259)\) at 29; the possible sums intersect only at 0 and 276, proving rational irreducibility. At 23 its leader is a unit and \(a=8\) is a simple root. The two \(r\)-polynomials retain their degrees and have gcd \(r-15\), so \(r\) is integral there and reduces to 15. Every one of the five early retained sites is raw. The actual trace-rule \(\zeta\) has unit denominator; coefficient-space pivots give two first-five cubics \(4e^3+11e^2-10e+5\) and \(-10e^3-11e^2+10e-4\), coprime at 23. Their leaders are units and their exact degrees are at most three, so an actual \(e\) would be integral and give an impossible common residue.

**Exactly one raw checkpoint.** The other three late proper roots are \(u,t,w_*\), with \(w_*\) the living checkpoint, and the fourth quartic root \(g\) is a true earlier living site through 10. The raw active checkpoint is the zero of the true affine \(R_1\), hence \(\rho_{\rm raw}=-\rho_u\rho_t\). Thus \(\rho_g=-K(a)/(K(0)\Delta)\). Put \(n=(r-1)^2K(0)\), \(d=n+r(12r^2-29r+20)K(a)\). The actual \(g=an/d\) is finite with \(nd\ne0\): \(n\ne0\) by the true simple proper hull, and \(d/n=1-\rho_g=a/g\ne0\). The paid conditions \(K(g)=0\) and \(P_5(g)=0\) now become two polynomial numerators. For the latter use \(P_5/(a^3(1-y))\), dividing only a nonzero true factor since \(g\) is proper. Neither polynomial requires comparing any \(\sigma\)-projected grade-seven profile.

Their formal resultants with \(F\) have exact degrees 392 and 364. Their primitive integer gcd has degree 256 and is irreducible by its full-degree irreducible reduction at 31. At 53 this factor has unit leader and simple root \(a=3\); all three \(r\)-polynomials preserve their degrees and their common gcd is \(r-14\). The actual \(r\) therefore reduces to 14, and \(d\) is a unit giving \(g=38\). The same early test has integral trace data and a unit pivot minor. If \(e\) is the actual raw fifth read, the divided quotient quadratics are \(-16e^2-25e+7\), \(10e^2-25e-14\), coprime modulo 53 with both leaders units. If \(e\) is the earlier living \(G\), the alternative true coefficient-span determinant is 25 at the same place, impossible. Thus this inventory is also excluded.

The same [targeted exact replay](erk12-thirteen-pool-lobatto-guards.py)
uses the degree cap \(d_r(F)d_a(Q)+d_r(Q)d_a(F)\) for each
formal resultant and exact integer interpolation with full
specialized \(r\)-degrees at every sample. It checks exact
gcd products and degree-preserving quotient coprimality.
Thus there is no surviving proper uncharged \(m=12\) case
in this actual phase. Together with the separate charged result,
this excludes a proper pole at twelve pools in this phase.
It leaves the numerical-zero pole
outside the proof and does not change the unrestricted
real ERK12 interval.

### A numerical-zero pole requires living 17

Here \(a=1\). If 17 were raw, the genuine inlet quadratic
\((Y-a)(Y-t)\) on \(\beta Av_0\) would give \(2t=a\).
Thus living 18 would have both reflected and forward clock
\(1/2\). At that true root of \(P\), \(D_5,T_0\) vanish but
\(L_6(1/2)=-5/16\), forcing \(b_0=1/42\). Then
\[
                        P(X)=((1-\lambda)X-1)D_5(X).
\]
Its six distinct nonendpoint roots would be the five proper
Lobatto nodes and one extra proper root \(\rho\). The exact
ordinary degree-seven test of \(X(1-X)D_5(X)\) has integral
zero by \(42D_5=L'_6\) and Legendre orthogonality. Among living
labels only \(\rho\) could contribute, with nonzero polynomial
value. Its pooled ordinary weight would therefore be zero,
requiring a proper repeated living clock away from the zero
\(\sigma\)-pole. This contradicts the nonraw trace. No
effective-pool count or tap determinant is needed for this exit.

#### The numerical-zero pole is impossible at twelve pools

Keep the same actual phase with numerical-zero pole \(a=1\) in
reflection and \(m=12\). In the [remaining raw ledgers](#the-terminal-scalar-hull-and-its-overlap-polynomial)
the nonraw trace forces \((g,\varepsilon)=(10,0)\): a living
pole member repeats literal origin, even when origin is raw.
The true \(\sigma\) is then the contrast joining origin and
the one living 15/16 zero; the other late pole member is raw,
\(h\)-active, and has \(\beta=\sigma=0\).

The true product \(h\odot F_3\subset W\) has zero clock pools by
the invariant \(U\). The twelve effective pools kill its cubic
multiplier, and its living pole read kills its \(\sigma\)
multiplier. Thus \(h\odot U=0\) by the true invariant hull,
so the four quiet anchored raw axes are literal \(U\)-pivots
and the six active raw labels are heads. In particular the
raw zero spends the unique linear \(K\) overlap. The proper
living and head labels are disjoint and the five early
retained labels are distinct, nonzero, seed one, with \(U\)
pointwise zero. The [same actual cutoff](#detect-the-cutoff-before-decoding-the-taps)
earns \(j_6=12\), the true \(F_7\) suffix, and distinct tap
equations (6), \(J_2\), with \(r_0\) zero through 10 and
\(Ar_0\) zero through 12. The raw late pole earns \(R_3(1)=0\)
directly. Physical 17 lives by the preceding result. Its
degree-seven canceled-pool argument also excludes the zero
Legendre coefficient itself, so the six proper living roots
are those of \(L_6+\ell D_5\) with affine \(\ell\).
Both 13/14 cannot be raw since their fresh clocks would be
distinct zeros of the nonzero affine \(R_1\). A possible raw
checkpoint is nonunit since \(D_2(0)=-2aR_1(0)=\delta ut\ne0\).

Write \(p=xz,q=x+z\) for the taps, \(\rho_y=1-1/y\), and
\(d=\rho_v\rho_{w_*}\) for the genuine checkpoints. At \(a=1\)
the paid equations give
\[
 q=1+(1-d)p,\qquad p=-d/(9d^2-17d+140),\qquad d\ne0 .
\]

**The two hypothetical living taps are the outer roots.**

Order the two numerical tap values as \(x<z\), without physically reordering the tableau. The paid equations give
\[
             (x-1)(z-1)=-d^2/(9d^2-17d+140).
\]
The definite denominator and \(d\ne0\) show \(x<1<z\). The two exact positive quadratics
\[
 (9d^2-17d+140)-50|d|>0,\qquad
 3(9d^2-17d+140)-25d^2>0
\]
give \(|x|<1/50\) (as \(z>1\)); when \(x<0\), they also give \(z<28/25\) since \(1-x>1\).

Write the five simple roots of \(D_5\) in order as \(d_1,\ldots,d_5\). They satisfy \(d_1\in(1/25,1/10)\), \(d_2\in(1/8,3/10)\) and \(d_3=1/2\), with symmetric upper roots, by the signs of \(D_5\) at the four displayed rational endpoints. The proper polynomial \(\Pi\) alternates sign at them because \(\Pi(d_i)=L_6(d_i)=-d_i(1-d_i)D_5'(d_i)\). Thus it has a root in each of the four consecutive gaps. As \(x<d_1,\ z>1\), these four are exactly its other proper living roots and all are interior.

If one checkpoint is raw, the genuine derivative with \(R_3(1)=0\) cancels the reciprocal of its affine \(R_1\)-root and gives \(-2=1/(1-u)+1/(1-t)+1/(1-w_*)\), impossible since all three living labels are interior. Therefore both checkpoints live, so \(d>0\) and in particular \(x<0\). Now the strict upper bound \(z<28/25\) follows from the second quadratic above.

**A real endpoint bound contradicts the derivative.**

On each exterior interval put \(J(y)=-L_6(y)/D_5(y)\). Its derivative is strictly below \(-7\): its polynomial part has slope \(-7\), and at each \(d_i\) the residue is \(d_i(1-d_i)>0\) by the displayed Legendre identity. Over the rectangle \(x\in[-1/50,0]\), \(z\in[1,28/25]\), the secant slope is greater than \(-7\): \(J\) is decreasing on each exterior interval, \(J(-1/50)=7898253631/5665832900<3/2\), \(J(28/25)=-3836904121/1396023775>-11/4\), and \(z-x\ge1\). For any \(0<y<1\), each partial derivative of that secant line's value at \(y\) with respect to its endpoints is negative: it is a positive multiple of the difference between the corresponding \(J'\) and the secant slope. The actual affine \(\ell\) interpolates \(J\) at the two living taps, so
\[
 \ell(y)\ge 1+\frac{J(28/25)-1}{28/25}y > 1-\frac{375}{112}y.
\]
At \(y=2/3\) and \(7/8\) the lower bound exceeds \(J(y)\), respectively \(-47/21\) and \(-18401/8808\). Because these points lie in the upper two \(D_5\)-gaps and \(D_5\) has the respective signs \(+,-\), the two upper interior roots of \(\Pi\) are strictly below \(2/3,7/8\).

Finally use the true four-label logarithmic derivative at \(a=1\),
\[
 R'_1(1)/R_1(1)-2=\sum_{y\in\{u,t,v,w_*\}}\frac1{1-y},
 \qquad R'_1(1)/R_1(1)=1+\frac{ut}{(1-u)(1-t)}.
\]
For \(s_y=(1-y)/y>0\) this is
\[
 1=s_u+s_t+s_us_t(5+1/s_v+1/s_{w_*}).
\]
It forces \(s_u+s_t<1\), so \(u,t\) are the upper two interior roots. Their two bounds give \(s_u,s_t\) (in some order) strictly above \(1/2,1/7\). The right side is then \(>1/2+1/7+5/14=1\), contradiction.

**At least one raw tap: a common normalized quartic.** Write
\(j\) for a raw tap and \(\mu=\rho_u\rho_t\). The exact
\(R_3(1)=0\) and its active raw \(j\)-root give
\((y-1)R_3=-4c_0J_4(0)(y-1)^2 B(y)\), where \(B(0)=1\),
\(\deg B\le2\), and \(J_4\) is the actual late four-label hull.
The constant comes from the true identity
\((y-1)R_3=4(R_1Q_0-c_0J_4)\) at zero. The two living \(u,t\)
calibrate \(R_1(y)/R_1(1)=((1+\mu)y-1)/\mu\), and
\(J_4(1)/J_4(0)=\mu d\). In normalized \(z=\rho_y\) the true
late quartic is therefore
\[
  K_4(z)=d(\mu+z)(1-5z+10z^2)+z^2(z-\rho_j)(z-\xi).
\]
Indeed \((1-z)^2B(1/(1-z))\) is monic by \(B(0)=1\), with
roots \(\rho_j,\xi\). This also allows \(\xi=1\); there is no
division by \(1-\xi\). All other divisions are by actual
nonzero clock factors or the guarded inlet constant. The
ordinary six-proper-root polynomial in \(z\) lies in
\(L_0+\operatorname{span}(D_0,zD_0)\), where
\(L_0=(1-z)^6L_6(1/(1-z))\), \(D_0=(1-z)^5D_5(1/(1-z))\).

**Shared actual first-five test.** The true four distinct-cut
densities give \(m_2,\ldots,m_6=((1-d)/3,1,2,10/3,5)\)
after \(m_3=1\): their indicated minor for the other four
moments is \(d/[460800(9d^2-17d+140)]\ne0\). Thus the anchored
fifth model is determined. Put \(b=P_5(1-X),q_4=b/X\),
\(J=J_0b/X\). At an earlier proper living label the true
\(Ar_0\) vanishes, so its true sixth trace fixes
\(\zeta=J/D_5\) there; both \(S=J-\zeta D_5\) and \(q_4\)
vanish at every such label. As in the
[true first-five lift](#a-true-first-five-test-for-the-remaining-orientation),
the early hull is proportional to \(S-\ell_1q_4\) for
affine \(\ell_1\). It is nonzero by the exact ordinary
\(bY^k\), \(k=2,3,4\), determinant \(d/9\): the literal-origin
and late living numerical-zero profiles vanish by the actual
anchor, strictness and trace, and the marks kill terminal.
The corrected true \(XG_4\) probe gives
\(\mathcal L G_4\in\mathcal E=\operatorname{span}(q_4,Xq_4,D_5,J)\).
For a raw fifth \(e\), use the same divided numerator
\[
        \mathcal L\left(\frac{S(X)q_4(e)-S(e)q_4(X)}{X-e}\right)\in\mathcal E.
\]
Divide by the product of \(e-G\) over the one or two earlier
living forward clocks \(G\): the factors divide the
polynomial and are nonzero at the actual raw fifth. For a
living fifth \(e=G\) use instead
\(\mathcal L(S/(X-G))\in\mathcal E+\mathbb R\mathcal L(q_4/(X-G))\).
These are the same true sixth-grade quotient tests, with no
seventh-grade comparison.

**Two raw taps.** The three distinct true \(R_3\)-roots are
\(1,x,z\) in reflection, so both checkpoints live and
\(\xi\) is the other normalized raw tap. The quartic has
coefficients \(1,16-140/d,d(10\mu-4),d(1-5\mu),d\mu\) in
descending powers. It divides the actual proper pencil,
so the three remainders of \(L_0,D_0,zD_0\) have rank at most
two. The maximal minors give three degree-30 projection
norms with common factor \(d^{12}\) times an irreducible
degree-12 polynomial. At a simple unit place \(p=23\),
\(d=5\), a full cubic leader and a linear gcd give \(\mu=1\).
A unit pivot fixes the ordinary affine pencil, leaving an
earlier forward quadratic with unit leader and distinct
roots \(11,22\) in residue. The true trace coefficient
reduces to 11. The raw fifth gives coprime linear tests,
and the two alternative living fifth determinants are
\(9,1\), both nonzero.

**Mixed taps.** Let \(r=\rho_f\) at the living tap. The paid
quadratic is \(T=dr^2+d^2-(10d^2-16d+140)r=0\), so
\(\rho_j=10d-16+140/d-r\). With one raw checkpoint, its
true \(R_1\)-root is \(-\mu\) and its \(R_3\)-root gives
\(\xi=-\mu\). Hence the proper living labels give the divisor
\[
              (z-r)[z^3+(16+r-140/d)z^2-5dz+d]
\]
of the ordinary pencil. The same three-remainder minors
with \(T\) give resultants of degrees \(20,20,21,21\) and
gcd \(d^5\), impossible.

With both checkpoints living, the four-proper quartic is
the pencil after removing \(r\) and the earlier proper
living \(g\) in normalized coordinates. Its exact coefficient
condition is \(k_1+5k_0=d k_4\) for the unscaled quartic.
The earlier true \(P_5\)-zero at \(g\) supplies the second
equation. Their \(g\)-resultant with the paid tap quadratic
gives an irreducible \(d\)-norm of degree 44. The simple
unit place \(p=13,\ d=12\) has full-degree leaders and
linear gcds giving \(r=8,g=2\) in residue. The earlier forward
clock is 2 at that place and the true trace coefficient is
11. The raw fifth yields coprime quadratics with unit
leaders, while the earlier living fifth determinant is 5.
No raw clock or unknown \(\xi\) had to be reduced.

The [shared exact replay](erk12-thirteen-pool-lobatto-guards.py),
mode `numerical-zero-twelve-taps`, checks the paid model
arithmetic, projections, full good-place degrees, and both
first-five tests. The direct two-living sign argument needs
no projection. Thus there is no numerical-zero pole at
\(m=12\) in this exact aligned rank-sixteen phase; together
with the proper-pole result this completes the \(m=12\)
count in this phase only. In particular \(m=11\), other
charts, and unrestricted ERK12 are not settled here.

## Eleven effective pools in the remaining localized phase

### Proper pole: the true twelve-pool cuts transfer

**Result and exact scope.** No real strictly explicit width-19 ordinary order-12 tableau in the same actual aligned late-localized rank-sixteen phase, with \(L_4=hP_2\), \(W=L_5=hP_3+\mathbb R\sigma=\operatorname{Ann}E_6\) (clock-local \(\sigma\)), invariant four-core \(U\), \(F_4\subseteq U,\ f_4=3\), wholly raw rank-one \(F_5=U+\mathbb Rw\), true proper resonant 15/16 pole, nonraw sixth terminal pure, and the tracked sole-unit/six-proper-root frame, has \(m=11\) effective total \(h\)-pools. This is the *proper pole* only; the numerical-zero eleven-pool case and the unrestricted interval are untouched. The late numerical consumers are reused, not widened by assertion of a new stage-order model.

#### The actual front and the two possible early exceptions

The [remaining raw ledgers and Cauchy overlap](https://github.com/dzhang314/RKResearch/blob/83f93599b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#the-terminal-scalar-hull-and-its-overlap-polynomial) have \((g,\varepsilon)=(10,0)\) or \((11,1)\), with local bank exactly \(U\). The latter has one living late pole member by the nonraw trace, so its active raw late member spends one local raw slot. The raw pole rank is at most two there, at most one in the first ledger. This permits at most one earlier *retained raw* pole read. Offpole active raws are singleton and pointwise \(U\)-silent by \(h\odot U\subset\mathbb R\sigma\), with the invisible quiet axes literal pivots. The same true four-bank calibration (including the clean-repeat-at-6 veto) gives pivots \(2,3,4,6\) and \(F_5\) detected through \(10\): the excluded early repeat would require two retained raw reads at its clock. Consequently the [rank-only cutoff](https://github.com/dzhang314/RKResearch/blob/83f93599b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#detect-the-cutoff-before-decoding-the-taps) gives actual \(j_6=12\), the fresh 13/14 active \(V\)-reads, and true \(F_7\) suffix injection. The nonpure \(r_0\in E_5\) zero through 10 has \(r_{0,11}\ne0,\ Dr_0=0\). These steps require the local bank and physical ingress, not \(m=12\); eleven effective pools suffice for the zero pool multiplier test. The complement \(K\) is now quadratic.

Do **not** initially forbid an earlier living copy of the pole. In \(g=10,\varepsilon=0\) a late living/raw pair could share its living \(\sigma\)-partner with an earlier proper living stage. Such a copy is excluded below by the paid \(P_5(a)\ne0\), not by the trace alone. If present it is through 10: the measured 12–14 roles and tail clocks are offpole; in the distinct case (6) excludes \(z=a\), and in the repeat case both taps are the fresh offpole label.

After the paid pole value removes any such earlier copy, the five retained positions \(5,7,8,9,10\) have no repeated read except a completed offpole head/living overlap (including an active raw numerical zero against literal origin). The only possible invisible retained site is the earlier raw pole; all other retained seeds equal one. Work in the true causal clockwise projection \(\pi\) along \(U\): \(\pi p(C)\mathbf1=\epsilon p(c)\), \(\pi\tau=\epsilon T_0(c)\) preterminal, and \(\omega=\pi w\).

We use the genuine **first-three** calibration, not a fourth-read comparison. Physical 5 is seeded, nonzero-clock and nonzero-head. The already tracked actual quartic input zero through 6, with nonzero scalar primitive at 5 (including dirty 6, where the primitive at the normalized 5-clock is \(-4/15\)), has zero strict advance through 7. Its true fifth pure correction at 5 has nonzero head multiplier. It rules out an invisible 7 (its head would be nonzero by true \(E_5\) injectivity through 11), and rules out a repeated 5 or literal zero by unequal heads on the two seed-one overlap sites. At 8 the actual \(E_4\) primitive test chooses a nonzero anchored polynomial vanishing at the two prior seeded clocks and corrects its pivots in \(F_4\). If 8 were invisible its nonzero head would force the primitive to vanish to order two at three labels in degree at most five. Thus 8 is seeded, and the actual Hermite comparison from the distinct first two rules out any unequal-head repeat there. At the first three genuine labels \(A,B,S\), the normalized head agrees with the calibrated \(F_{B/A}(X/A)\). No invisibility or repeat claim at 9 is needed.

#### Transfer of the late reductions

* **Distinct taps.** From \(Dr_0=0\), \(A_{12,11}=0\). The fresh \(x=Y_{12}\ne0\) follows from the actual \(U_AA\)-zero there and \(R_3(0)=4c_0utvw_*/a\) (if \(u=0\), it is old). Equation (6) excludes \(z=0,a,v,w_*\) before paying \(J_2\). Quiet offpole raw 11 deletes by the exact \(F_6\) axis and true suffix. Any active raw tap is an \(R_3\)-root, cannot echo a living \(u,t\) by their nonzero calibrated \(R_3\)-reads, or echo raw 17 by singleton. The [previous proper distinct-cut prerequisites and place selections](https://github.com/dzhang314/RKResearch/blob/83f93599b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#completing-the-proper-head-charged-twelve-pool-case) now apply: raw 17, zero Legendre and raw literal origin are excluded by their genuine paid equations, numerical living inventory and required earlier proper fifth zeros. None of their pre-early consumers needs the overlap degree to be one. For living origin, the same five places give \(P_5(a)\ne0\); a living echo of the pole through 10 would contradict the actual fifth zero. Retain the same five paid moment/root quartics \(q\) and their unit leaders and distinct roots.

* **Repeat.** Freshness is offpole; the nonraw trace forbids two living taps there, and quiet-axis deletion and active raw singleton forbid two raw. Thus the actual repeat is mixed and proper. The [true mixed tap mass and proper late consumers](https://github.com/dzhang314/RKResearch/blob/83f93599b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#a-sixth-grade-mass-at-the-mixed-tap) use the measured genuine suffix and mixed relay, not the linear overlap budget. They exclude raw 17, raw literal origin, zero Legendre, and living 11, so the remaining orientation is raw 11/living 12. For the canceled proper pool in this reuse, the \(\sigma\)-coincidence might join an earlier living pole copy to one living late member, with the other late member raw. Then \(\sigma\) has zero raw restriction and the actual zero \(U_AA\) at the active late raw gives \(R_3(a)=0\) individually; if both late members live and cancel, their genuine summed read gives it as before. This is why the derivative/mod-five and mixed p283 tests still apply. A proper canceled pool cannot occur away from \(\sigma\). The same [p23/p53 pre-early projections](https://github.com/dzhang314/RKResearch/blob/83f93599b/ai-generated/research/ERK12-SEVENTH-PHASE-PURE-AXIS-DELETION.md#the-two-checkpoint-inventories-feed-the-same-test) give \(P_5(a)\ne0\), checked now from \(q(1-a)=-2,3\), so again there is no earlier living echo. Their role guards, including the earlier living node in the one-raw-checkpoint case, are merely actual fifth zeros.

#### One overlap/seed rank test, then the old consumers

Write \(p=P_5(1-X)\) with the respective model normalization and \(q=p/X\). If an offpole overlap completes in the early prefix, the two seed-one reads of \(r_0\) at the same clock have unequal head; thus its true head coefficient is zero. Their genuine \(Ar_0\) reads vanish by strictness, and the scalar and \(\tau\)-reads agree there, so its affine head coefficient \(\lambda\) vanishes at that clock \(\rho\). This works even if there is a second early overlap or an invisible earlier pole. If instead there is an invisible pole and no completed overlap, its projected head is nonzero by the true \(E_5\) prefix rank. It forces the head coefficients of \(r_0\) and \(Ar_0\) to be respectively zero and \(\lambda(c_p)=0\), where \(c_p=1-a\). In either situation the first three seeded nonzero clocks are roots of \(q\), and the true \(Ar_0\) equalities, divided by their seeds and clocks, give the same rank test
\[
 \det_{A,B,S}\bigl(J_0p/X,\ D_5,\ (X-\rho)F_{B/A}(X/A)/X\bigr)=0 .
\]
The argument uses one affine zero, even if there are two; no fourth-read order or locality of a grade-seven projection is used.

For **distinct taps with a completed overlap**, the prior exact 600 tests apply since \(\rho\) is either zero or one of the roots of \(q\). If distinct with no completed overlap, the previous seeded and possible invisible-raw-pole comparisons apply unchanged: their hypotheses concern the five physical early labels and the actual cut, not disjointness beyond that prefix. This excludes the distinct orientation.

For a **repeat with an overlap or invisibility**, at p23 and p53 the quartic \(q\) has unit leader and four distinct nonzero roots with factor degrees \((1,3)\). Its ordered first three roots and \(\rho\in\{0,1-a\}\cup\operatorname{roots}(q)\) give 144 determinants at each place. All are nonzero in the same finite field helper, contradiction. The check does not reduce the possibly nonintegral head or \(\tau\) multipliers. This also allows an earlier invisible pole at 9 without importing a fourth visible head identity.

Finally if the repeat has neither exception, the same five actual early labels are distinct seeded nonzero. The old genuine first-five test extends to these nonzero seeds under \(\pi\): lift \(XG_4\), correct the true \(U\)-pivots, and its retained reads are \(\epsilon_i X_iG_4(X_i)\). It vanishes through 9 and advances to a genuine sixth pure discrepancy with zero actual reads through 10. After seed division the identical \(\mathcal L G_4\in\mathcal E\) test holds. The true \(\zeta\) is still set by the actual living pole mass; if one earlier read lives, its zero head still gives the same alternative living-fifth determinant. Thus the independently checked p23 and p53 first-five consumers already exclude this case. There are no other tap orientations in the stated proper-pole eleven-pool frame.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py) with `proper-eleven-pools` for the two additional proper-pole determinant groups.

### Numerical-zero pole: the extra clock factor is insufficient

**Scope.** Keep the real width-19 ordinary ERK12 late-localized aligned phase and the actual numerical-zero inlet of the tracked twelve-pool proof. In particular the terminal pure is nonraw, 19 is the sole living unit, 17 lives, and the ordinary proper pencil has a nonzero Legendre coefficient. Here \(m=11\), not 12. The prior nonraw trace at numerical zero gives \(g=10,\varepsilon=0\), exactly one late living zero and one anchored \(h\)-active raw zero, and \(\sigma\) on the literal-origin/late-living contrast. Neither literal-origin livingness nor the placement of the raw member in 15/16 is assumed. This does not exclude a proper pole or an unrestricted tableau.

#### The extra Cauchy factor does not change the true cutoff

The anchored raw local bank is the four-core \(U\). For \(q\in F_3\), every clock pool of \(h\odot q\in hP_3+\mathbb R\sigma\) vanishes by \(CU\subset U\), \(hU=0\). The eleven effective pools kill its cubic multiplier, and the actual living late zero kills its remaining \(\sigma\) multiplier because \(F_3\) is wholly raw. The same holds in the invariant hull \(U\). Thus every active raw label is a singleton (otherwise its nonzero \(h\)-neutral contrast is in \(U\)); the four quiet anchored raw axes are the literal core pivots. The active raw zero is late. The ordinary trace forbids any other same-clock nonanchored pair, so nonorigin retained stages before 15/16 are nonzero and seeded one.

In \(XG\widehat P=HK\), the actual zero head spends one factor of \(K\), leaving \(K=X(X-s)\). An off-zero mixed overlap spends the other factor and is proper by the only-living-unit condition. There can be at most one such numerical pair. A second zero factor or an omitted proper \(h\)-pool need not give another physical repeat. No effective \(h\)-read is imposed on an earlier living row. The tracked four-bank low-grade calibration still gives actual pivots 2,3,4,6 and a nonzero head at 5: its only exception would make both retained 5 and 6 raw and active at the same clock, impossible by the singleton just proved. In particular \(F_5\) injects through 6.

For physical 12–14 every strictly later \(U_A=VA\) read is zero: there are at most two later new active labels beyond the tail \(a=1,u,t\). Thus there \(TA=R(Y)U_A\) by the actual \(VD=0\) and weighted calibration. A quiet raw would be one of the four earlier pivots; a quiet living proper read is impossible by the nonzero \(\beta\)-coefficient in \(TA-R(Y)U_A\). If any of 12–14 repeated a strictly later active label, only a mixed pair off the pole could do so. At that proper label \(TA-R(Y)U_A=0\) makes their \(\beta/h\) ratios equal, whereas the raw one is zero and the living one is nonzero. There is no additional retained zero and no earlier living unit. Thus these three positions really are fresh active reads: \(j_6=12\), \(U_{A,12}\ne0\), \(V_{13}V_{14}\ne0\), and \(A_{14,13}=0\) by \( (U_A)_{13}=0\). The two checkpoint clocks are nonunit: a zero reflected clock in their zero \(U_A\)-row would give \(h(-a)R_1(0)\ne0\), since \(D_2(0)=\delta ut\) and \(u,t\) are proper. The actual \(R_3(1)=0\) is the late raw read; the four-label interpolation gives \(R_3(0)\ne0\) because the four nonzero offpole clocks and \(c_0\) are nonzero. Hence the active physical 12 cannot have reflected clock zero either.

As in the tracked paid cutoff, the true \(F_7\) suffix through 11 is injected by \(U_A,V,VY\) on 12–14, \(bP_3\) on the four distinct remaining living reads, and \(h\) on the remaining late raw. The five true supported model densities through 11, now \(x=Y_{12}\notin\{0,1\}\), and this suffix injection give true \(E_5\) injectivity through 11. A nonzero \(r_0\in E_5\) zero through physical 10 has nonzero anchored model and \(r_{0,11}\ne0\). Its genuine \(Dr_0\in F_7\) vanishes through 11 by strictness and is therefore zero.

#### Distinct taps: one extra early rank test

For distinct 11/12 the 12-read of \(Dr_0\) forces \(A_{12,11}=0\), and \(Ar_0=0\) through 12. Thus the original supported rows pay (6), \(J_2\) and the same normalized moments. Equation (6), before using any tap denominator, excludes the distinct \(z=Y_{11}\) from \(0,1,v,w_*\); \(x\) was already fresh. Every raw tap is active (the quiet axes are the earlier pivots), so its true zero \(U_AA\) read is the asserted \(R_3\)-zero. A raw active checkpoint likewise cannot be the unit by the affine \(R_1\) calibrated at \(u,t\). The tracked twelve-pool two-living sign proof, the both-raw exclusion of a raw checkpoint, and the mixed one-raw-checkpoint polynomial cut use just these late data. In the remaining both-raw or mixed both-living-checkpoint inventories, their already published arithmetic gives the same correct earlier ordinary labels and fifth model. If the early retained 5,7,8,9,10 are distinct, their unchanged actual first-five tests finish, regardless of a possible overlap with some label later than 10.

Otherwise a single proper mixed \(\rho\) repeats among these five sites. Their two \(r_0\)-zero reads at \(\rho\) have unequal head; the actual \(F_5=U+\mathbb Rw\) comparison makes the head coefficient zero. With the usual nonzero moment normalization, set \(p(X)=P_5(1-X)\), \(q=p/X\). Its four distinct nonzero roots are exactly the four early labels. The true \(E_4\) input vanishing through 6 with nonzero primitive at 5 rules out an unequal-head repeat at 7, by comparing its zero strict advance through 7 in \(F_5\). This nonzero primitive is the same four-bank input used in the tracked first-read proof (its dirty-6 variant needs no first-two distinctness). Now the calibrated first-two result applies at 5,7. The true Hermite \(T(F_r')=w\) comparison reads \(F_r(X/A)\) up to scale through the third distinct site. Its derivative input is zero at 0 and at both first retained labels, so an unequal-head repeat at 8 is impossible as well. Thus the first three clocks \(A,B,S\) are distinct and have the calibrated head reads, with \(r=B/A\) and
\[
 F_r(X)=-24X^5+(30r+45)X^4-(60r+20)X^3+30rX^2.
\]
Only this first-three comparison is used, not the fourth-read continuation.

The actual grade-six discrepancy of \(Ar_0\) is \(U+\ell(C)w+\mathbb R\tau\), \(\ell\) affine. Its two zero advances at \(\rho\) give \(\ell(\rho)=0\) since scalar, \(U\) and terminal-trace reads agree and heads differ. Hence the following three columns restricted to \(A,B,S\) have zero determinant:
\[
     J_0p/X,\qquad D_5,\qquad (X-\rho)F_r(X/A)/X .
\]
This is the already tracked proper-overlap determinant; no method coefficient or trace multiplier is reduced.

For mixed taps with both checkpoints living, reuse the good place \(p=13,(d,r,g)=(12,8,2)\) of the true scalar projection: the only earlier living clock, hence \(\rho\), reduces to 2. The model \(q\) reduces to \((X-2)(X^3+6X^2-X+5)\) with unit leader and four simple nonzero roots. The cubic splitting extension gives nonzero determinants for all 24 ordered triples (product \(5\)). For both raw taps, the same irreducible degree-twelve \(d\) factor has the additional good place \(p=61,d=27\), unit leader 13 and derivative 17. A full-degree minor makes \(\mu\) integral and the common linear gcd gives \(\mu=2\). The unit affine pivot has determinant 29; its coefficients are \((23,47)\), and the earlier living quadratic is \(29X^2+5X+14\), with roots 52,53. The unit-leading \(q\) has four simple nonzero roots \(18,50,52,53\). The two possible \(\rho\)-residues and all 24 ordered triples give nonzero products 24 and 28 respectively. These degree and unit guards make the early clocks integral before reduction. This closes the extra early repeat, hence all distinct tap placements.

#### Repeated taps: the shared mass polynomial has no real root at \(a=1\)

If the taps coincide, their common reflected \(f\) is finite, nonzero, and off the pole by the active fresh physical 12. Both living is excluded by the offpole nonraw trace, and both raw by the active raw singleton. For either mixed orientation, the actual zero \(U_AA\) read at 12 and nonzero \(h_{12}\) give
\[
 (U_AA)_{11}=M(f)(\beta_{11}h_{12}-\beta_{12}h_{11})/h_{12}\ne0 ,
 \qquad M(f)=f^2(6f^2-15f+10)/120 .
\]
The raw \(h\)-read and living \(\beta\)-read are nonzero. Strictness gives \((U_AA)_{11}=U_{A,12}A_{12,11}\), so this time \(Ar_0\) really is nonzero at 12. Its distinct-tap zero is **not** used.

The shared actual mixed-repeat mass derivation in the proper section makes no use of a proper pole until its later inventories. Its first four supported rows \(U_A(Y-f), U_A(Y-f)Y, (U_AA)(Y-f), U_A(Y-f)A\) annihilate \(r_0\) and give the same signed-minor normalization \((n_2,\ldots,n_6)\) at \(a=1\), with no division by a potentially zero moment. The nonzero \(\beta A(Y-f)r_0=f^2(5-6f+2f^2)\) separates \((Y-f)r_0\) from \(e_{19}\). Together with the first nonzero reads of \(r_0,Ar_0\) at 11,12, these form the true four-dimensional \(E_6\) suffix after 10: \(E_6\) has dimension 14, and \(E_5\) through 11 is bijective, giving ten independent prefix reads. The \(h\)-neutral mixed pair at \(f\) is off the \(\sigma\)-clock, hence is a genuine \(E_6\) column; normalize its ordinary mass by the nonzero living weight and raw \(h\)-read. Pair its true suffix representation against \(bY^k\), \(1\le k\le5\), exactly as in the shared proof. The Legendre integration-by-parts identity for \(m_1\) uses the literal anchor and does not use a proper \(a\). The coefficient determinant is \(10 f^4(1-f)^2(5-6f+2f^2)/3\ne0\). Thus the same actual mass equation is \(F(1,f)=0\). No subsequent proper-Lobatto consumer or fifth repeat density is needed.

The shared polynomial is \(F(1,r)=-2Q(r)\), with
\[
 Q=1332r^6-4312r^5+5578r^4-3675r^3+1494r^2-217r+10 .
\]
Its exact Sturm degrees are \(6,5,4,3,2,1,0\) and signs at \(+\infty\) are \(+,+,+,-,+,+,-\). At \(-\infty\) parity gives \(+,-,+,+,+,-,-\). Both have three variations, so \(Q\) has no real root. This excludes both physical orientations, and completes the numerical-zero eleven-pool chart only.

Run the [shared exact replay](erk12-thirteen-pool-lobatto-guards.py) with `numerical-zero-eleven-pools` for the numerical-zero section; `eleven-effective-pools` runs both. The existing twelve-pool selectors and historical checks are unchanged.

## Seven effective heads at the eight-site census

The [relative onset proof](ERK12-SEVEN-HEAD-RELATIVE-ONSET.md) treats the
seven-head complement of the eight-head census exclusion. It gives an
actual early reduction and does not rule out the seven-head case.
