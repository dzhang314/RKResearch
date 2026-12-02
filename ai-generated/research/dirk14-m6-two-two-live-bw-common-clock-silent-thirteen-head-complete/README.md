# Original real DIRK14 M6 (2,2): all thirteen-head varying h-silent shared-clock placements are impossible

**Theorem and exact scope.** A real ordinary lower triangular order-14 RK tableau on 19 physical stages cannot have full \(E_{11}\), the original \(M_6\) double gain \(E_7\to E_8\), actual invariant-core dimensions \((k,z)=(2,2)\), nonzero numerical \(q,bw\) pools, \(f_5=4,\ F_4=U_f\), exactly thirteen actual head labels, and \(d,e\) both at the second nonzero forward core clock \(\theta\) with four distinct varying-\(u\) profiles and \(h=0\) there. This packet proves the two remaining **single early shared return** cases, raw16 or raw15 but not both, and joins the earlier exact exits. It does not exclude another support type or advance the unrestricted 19–21 interval.

## 1. Exactly one shared row among the first three retained nonzero inverse heads

Use the [literal first five](../dirk14-m6-two-two-live-bw-common-clock-silent-four-first-five/README.md) and the [single earlier return calibration](../dirk14-m6-two-two-live-bw-common-clock-silent-four-shared-tail/README.md) §§1–4. The four physical shared indices are \(3,i,j,18\), with \(6\le i<j\) and \(j\in\{15,16\}\) in these two cases. In particular if raw16 and raw15 are not both shared, there is no intervening raw after the first \(d\)-pivot at raw18: the next three retained nonzero weighted heads, raw17,16,15, have distinct nonzero inverse clocks \((a,b,c)\) with precisely one shared \(s=1-\theta\) among \(b,c\). Their retained ordinary and head entries are nonzero even if a shared raw has original weight zero. All exterior raws in this suffix have nonzero actual ordinary weights and nonzero heads. An exterior can be the extra headed forward numeric-zero raw; its amplitude is the genuinely paid \(bw,bw^2\) ratio there. An exterior can also be a preterminal with inverse zero; then it has a **nonzero physical head**, unlike literal raw19. Exterior heads in this suffix cannot repeat one another: at nonzero forward clocks their same-clock profiles are identical by the actual \(W\) model and forbidden by the full local trace, and at forward numeric zero the same trace admits at most one headed raw beside the earlier pure origin. There is at most one extra inverse zero in the suffix. There are exactly four raw rows at the shared clock, with no additional silent coordinate there.

Use the actual causal \(d\)-only compensation from that source, with lower triangular \(L\), ordinary vector \(\beta=\pi b\), head \(\rho=r'/k\), normalized to the first-three primitive, and the independent localized \(e'=\pi[d(u-u_{18})]\). No same-clock shear is needed in the prefixes below. One may rescale by the actual nonzero third inverse clock, so \(c=1\), by dividing both the original inverse clock and \(L\) by that nonzero scale, and recalibrating \(k\). Both \(e'_s\ne0\) and \(\rho_s\ne0\) hold at the first retained shared raw, and \(e'=0\) at exterior raws and at the literal terminal. Write \(Y\) for the resulting diagonal clock, and use
\[
 p=X(X-a)(X-b)(X-c),\quad \varphi=J[X(X-a)(X-b)],\quad
 \Psi=J\varphi,\quad JF(X)=\int_0^X F,\quad f_t=\rho_t/\beta_t .
\]
By the actual three-debut lemma \(f=\varphi\) at all three heads, **including the compensated shared \(s\)**. The ordinary and head errors have the same true degree-four/five/six caps as in the [three-exterior proof](../dirk14-m6-two-two-live-bw-common-clock-silent-three-exterior-complete/README.md) §1: respectively \(\rho\mathcal P_1,\ \mathbb R e'+\rho\mathcal P_2,\ \mathbb R e'+\rho\mathcal P_3\). In particular \(L(\mathbb R e'+\rho\mathcal P_2)\subset\mathbb R e'+\rho\mathcal P_3\) by the original \(M_6\to M_7^0\) advance and the correction \(Nd\in M_4\); no projected \(e'\) advance is charged at grade five.

For \(P=\beta p,\ H=\rho-\beta\varphi\) use the same primitive calculation, independently of which first-three site is shared:
\[
       LP=\beta Jp-\rho(X-c-\ell),\qquad LH=-\beta\Psi+\rho\ell,\qquad
       \Psi-\ell\varphi=\epsilon Xp,\quad \epsilon=\ell(0)/(2c)\ne0.       \tag{1}
\]
In fact the true degree-four head is affine with **no independent \(e'\)**; the zero inputs \(P,H\) on the entire causal prefix through \(c\) calibrate the two polynomials from the three live \(\rho\)'s, whether exterior or shared. The affine \(T_A=(1-A)\epsilon X-A(1-A)\ell-A^2(X-c)\) has at most one real root whenever it has an actual finite root: the genuine cubic clock and true first-three values give exactly the nonzero-slope calculation of the three-exterior proof §2, with that actual root substituting for its fourth clock. This uses \(\Sigma\ne3,\ \Sigma\ne0,\ 2\Sigma-3\ne0\) in normalized coordinates, which depend only on genuine distinct real first-three calibration; there is no division by a moving clock that might be zero. At a nonzero extra label \(t\) different from \(a,b,c\), if \(H_t=A P_t\), then
\[
                     (L(H-AP))_t=-\beta_t p(t)T_A(t).                 \tag{2}
\]

## 2. A new exact obstruction for three consecutive extra exteriors

First take \(i\le11\), so the next three actual retained rows are exterior raw14,13,12, with respective clocks \(x,y,v\) distinct from each other and from \(a,b,c\). All three have nonzero \(\beta,\rho\), including whichever may be the separate extra inverse zero. None is \(s\).

Set \(\mathcal K=[Y,L]-L^2\). For \(P,H\), the cap and primitive cancellation of the three-exterior proof §2 give
\[
          \mathcal KP,\mathcal KH\ \in\mathbb R e'+\rho\mathcal P_2.
\]
Both vanish on the actual prefix through \(c\). In this geometry the part of the cap vanishing on the first-three readings has exterior coefficient proportional to \(U_2=\prod_{t\in\{a,b,c\}\setminus\{s\}}(X-t)\). Indeed the two exterior readings give its two distinct roots, and the shared reading fixes its \(e'\) coefficient using \(e'_s\ne0\). The remaining line is faithfully detected by the next exterior \(x\), since \(\rho_x U_2(x)\ne0\). This holds at physical \(x=0\) too, as the two initial exterior knots are nonzero and the literal repeat has a nonzero head.

Write \(\delta_t=L_{t,t}\). At the first extra row \(x\) the actual \(\delta_x\ne0\). Otherwise \(LP_x=LH_x=0\) since both inputs vanish on the whole preceding causal prefix. If \(x\ne0\), (1) first gives \(\Psi(x)=f_x\ell(x)\), then \((x-c)(f_x-\varphi(x))=0\). This contradicts \(\Psi-\ell\varphi=\epsilon Xp\) at \(x\), because \(x\notin\{0,a,b,c\}\). If \(x=0\), instead \(LH_x=\rho_x\ell(0)\ne0\) by (1), also a contradiction. No prescribed diagonal is imported from the different three-exterior case.

Choose the following **actual** input pair:
\[
\begin{array}{c|c|c}
       & V & G \\ \hline
  x\ne0 & P & H-A P,\quad A=(f_x-\varphi(x))/p(x)\\
  x=0   & H & P .
\end{array}
\]
In both cases \(V_x\ne0\) and \(G=0\) through raw14. Thus \(\mathcal KG=0\) there and, because \(x\) detects its possible one-dimensional cap just proved, \(\mathcal KG=0\) **globally**. At \(x\ne0\), equation (2) and \((LG)_x=0\) give \(T_A(x)=0\), with \(x\) its only root. We will use this only at genuinely nonzero later exteriors. At \(x=0\), neither \(A\) nor \((f_x-\varphi(x))/p(x)\) is defined or used.

At \(y\), \(G_y\ne0\). For \(x=0\) this follows from \(G=P\) and \(y\ne0,a,b,c\). For \(x\ne0,\ y=0\) it is the literal nonzero \(G_y=\rho_y\); for \(x,y\ne0\) otherwise \(G=0\) through \(y\), and (2) gives \((LG)_y\ne0\), contrary to causality. Since at \(y\) the commutator on \(G\) has zero earlier operands and cancels its own diagonal, \(\mathcal KG=0\) implies \(\delta_y^2G_y=0\), or \(\delta_y=0\). In particular \(LG=0\) through raw13.

The true grade-six calculation of the three-exterior proof §4 applies to this \(LG\) as well: by (1) it has ordinary part of degree at most five and an affine head; the ordinary parts in \(\mathcal K(LG)\) cancel by \(XJF-J[XF]=J^2F\). Thus \(\mathcal K(LG)\in\mathbb R e'+\rho\mathcal P_3\). It vanishes through raw13 just proved. There are now **four distinct exterior head outputs** there (two of \(a,b,c\), plus \(x,y\)), all with \(e'=0,\ \rho\ne0\), and a separate \(e'_s\ne0\) at the shared \(s\). The cubic is zero from those four, and then the shared read kills the \(e'\) coefficient. This proves \(\mathcal K(LG)=0\) globally, including when one of the four exterior measurements is at numeric zero rather than the actual terminal.

At \(v\) the paid equality \([Y,L](LG)=L^3G\) therefore has left side zero and right side \(\delta_v^2 (LG)_v\). This gives \((L^2G)_v=\delta_v (LG)_v=0\) (if \(\delta_v\ne0\), \((LG)_v=0\), otherwise the product is zero). Since \(\mathcal KG=0\),
\[
                        0=(v-y)L_{v,y}G_y,\qquad L_{v,y}=0 .
\]
Consequently \((LG)_v=\delta_v G_v\). If \(\delta_v\ne0\), then \(G_v=(LG)_v=0\). With \(x=0\), \(P_v\ne0\) contradicts this; with \(x\ne0,v=0\), the literal \(G_v=\rho_v\ne0\) contradicts it; and with \(x,v\ne0\), (2) at \(v\ne x\) contradicts it. Thus \(\delta_v=0\) in every case.

Now put \(Q=\mathcal K V\), a genuine grade-five-error covector in \(\mathbb R e'+\rho\mathcal P_2\). Its first possible support is \(x\), and \(Q_x=-\delta_x^2 V_x\ne0\). In particular at each of \(x,y,v\), \(Q_t=\xi\,\rho_t U_2(t)\ne0\) for a common \(\xi\ne0\). The true \(LQ\) is in \(\mathbb R e'+\rho\mathcal P_3\) and zero through \(c\) by causality. Its cubic vanishes at the two earlier exterior labels, so, at all three later exteriors,
\[
                   (LQ)_t=Q_t\,\ell_Q(t),\qquad \deg\ell_Q\le1 .
\]
At first possible support \(x\), \(\ell_Q(x)=\delta_x\). For \(t=y,v\), only the literal \(x\)-tap can contribute to the commutator/double advance on \(V\), except the earlier-only advances already zero: \(\delta_t=0\), \(L_{v,y}=0\), and \(V=LV=0\) before \(x\). In detail \((LV)_x=\delta_x V_x\), giving
\[
       Q_t=(t-x-\delta_x)L_{t,x}V_x,\qquad
       (LQ)_t=L_{t,x}Q_x .
\]
Because \(Q_t\ne0\), the actual \(t\leftarrow x\) tap and \(t-x-\delta_x\) are both nonzero. In particular a resonant \(t=x+\delta_x\) would already be impossible; no special case was dropped by a rational expression. Multiplying the two exact equations instead of dividing by either of those factors shows
\[
                   (t-x-\delta_x)\ell_Q(t)+\delta_x^2=0
                                     \quad(t=y,v).
\]
It also holds at \(t=x\) by the known diagonal. This polynomial has degree at most two, so with the three distinct real roots \(x,y,v\) is identically zero, yet its value at \(x+\delta_x\) is \(\delta_x^2\ne0\). This is the contradiction for all \(i\le11\). There is no division by a difference of measured head amplitudes, no special ordinary sign, and no reduction modulo a prime.

## 3. The late physical returns \(i\ge12\)

Work now in **original forward physical rows** to avoid mistaking a hidden repeated inverse coordinate for a deleted stage. Use the original genuine \(Z=u^2-u_3u\) in pure grade eight, supported on the common clock and zero through original raw \(i-1\), with \(Z_i\ne0\), as in the [late eigenline proof](../dirk14-m6-two-two-live-bw-common-clock-silent-late-forward-eigenline/README.md) §1. Set \(B=AZ\) in pure grade nine, also zero through raw \(i-1\), and let \(\mu\) be the pooled \(\sum b_j B_j\delta_{1-c_j}\). The five paid ordinary moments through degree four vanish, and the separate true \(bw\) read gives \(\sum b_jw_j B_j=0\) and \(d(B)=0\). On the shared block this \(bw\) contribution is exactly \(W(\theta)\mu(s)\) because \(w=W(\theta)+\nu u\), \(bu=\kappa d\), and \(d(B)=0\). This applies even if some shared original ordinary weights vanish.

If \(i\ge13\), at most five numerical labels occur after the first support raw \(i\): the actual tail has length at most seven and three shared raws \(i,j,18\) are one label. If \(i=12\), its tail has length eight and at most six labels, with precisely six only when there is no extra preterminal inverse zero. Whenever there are at most five, the five actual moments force \(\mu=0\) by Vandermonde at those **distinct numerical** labels. Off \(\theta\), each exterior suffix coefficient is then separately zero (ordinary weights actually live) unless it is a true preterminal inverse zero repeated with literal raw19. The repeated pair is split by \(bw\): all other summands are zero (including the whole shared contribution), the literal terminal has \(w=0\), and the preterminal has nonzero ordinary weight and actual \(w\ne0\) by its terminal equation. Thus \(B\) is zero on both physical rows of that repeat as well. No identification of the two raw weights or their head values occurred.

It remains \(i=12\) with six distinct numerical labels. The actual distinct suffix labels are now \(0,a,b,c,x,y\), with all five nonzero head ratios paid, including the shared \(s\in\{a,b,c\}\) from its compensated intercept. If \(\mu\ne0\), write \(\mu(t)=\omega/L_6'(t)\), \(\omega\ne0\), \(L_6=p(X)(X-x)(X-y)\) monic simple. This is the one-dimensional kernel of the five weighted polynomial moments and the usual leading Lagrange coefficient; no division by an individual ordinary weight was needed for its shape. At all nonzero labels use \(w/(\lambda k)=f_t\) for the \(bw\) contribution, with the shared pool interpreted as above. The literal terminal has zero \(w\). Subtract the actual \(\mu(\varphi)=0\) from this \(bw\) moment divided by \(\lambda k\ne0\). The first three cancel by \(f=\varphi\) there, and the zero at 0 is truly literal since \(\varphi(0)=0\). At \(x,y\), the divisors \(L_6'(x)=p(x)(x-y),\,L_6'(y)=p(y)(y-x)\) are nonzero by the actual clock distinctions. Cancellation gives exactly
\[
                  A=\frac{f_x-\varphi(x)}{p(x)}
                    =\frac{f_y-\varphi(y)}{p(y)} .
\]
The vector \(H-AP\) now vanishes on the entire physical prefix through both raw14 and raw13, including first retained shared and literal terminal. Hence (2) gives \(T_A(x)=T_A(y)=0\); the already paid real nonzero-slope guard contradicts \(x\ne y\). Thus \(\mu=0\) even here, with all five non-shared contributions singleton and zero.

In all late cases \(B\) is truly supported on the four \(\theta\) raws, and \(d(B)=0\). The local kernel is exactly \(\operatorname{span}(1,u,u^2)\) by the sharp four distinct \(u\)'s. Its nonzero local ordinary mass and the paid zero \(u,u^2\) ordinary sums show \(\mu(s)=0\) kills the constant coefficient. The actual \(B_3=0\) and \(u_3\ne0\) then give \(AZ=A_{ii}Z\) in original rows. The [genuine 18-stage quotient](../dirk14-m6-two-two-live-bw-common-clock-silent-eigenline-quotient-exclusion/README.md) applies to this exact invariant line and contradicts the known width-19 floor. This is not a claim that the deflated reverse matrix is an order-14 tableau.

## 4. Complete chart join and replay

The possible memberships of literal raw16 and raw15 at the true shared clock are exhausted: neither by the input-pinned three-exterior proof; both by the real 18-stage quotient of the double-return eigenline; exactly one by §§1–3 here. All use the original retained chronology and the actual independent \(e'\) care at its true grades. Thus the named **thirteen-head, invariant fourth, common-clock four-distinct h-silent varying** chart is closed. The eleven/twelve-head cases, noncommon or nonoverlapping reverse axes, constant-amplitude or \(h\)-active/formal blocks, noninvariant fourth or unsaturated fifth, other ranks/gains, and the unrestricted stage interval are not implied.

Both standard-library modes check the actual weighted rank-three-to-line and four-to-zero interpolation matrices, all three possible places for the separate inverse-zero head and both first-three memberships, the guarded literal \(Q,LQ\) matrix identities and quadratic obstruction, and the signed six-site and genuine inverse-zero split with explicit cardinal guards. They are exact arithmetic support for the mathematical proof, not a numerical search for tableaux or a new Lean result.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh
bash replay.sh direct
~~~
