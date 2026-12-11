# The deficient twelfth plateau cannot spend its surplus from grade seven to eight

**Theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with the actual deficient plateau \(E_{11}=E_{12}\) and grade ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,16,17,18,19,19).
\]
This is the deficient \(M_6\) double placement. Together with the independently sealed \(M_4,M_5\) placements it removes the whole deficient plateau. It does not exclude full-\(E_{12}\) tableaux or change the unrestricted real interval \(20\) to \(21\).

The [saturated live reduction](../dirk14-width-twenty-deficient-twelfth-plateau-m6-saturated-live-reduction/README.md) gives \(f_5=4\), live numerical \(q\)-pools, and the listed remaining core ranks. The [one-reverse join](../dirk14-width-twenty-deficient-twelfth-plateau-m6-one-reverse-complete/README.md) eliminates \(k=1\). The [escaping fourth proof](../dirk14-width-twenty-deficient-twelfth-plateau-m6-two-two-escaping-exclusion/README.md) eliminates the genuinely escaping fourth when \((k,z)=(2,2)\). We close the only remaining case: \(F_4=V\) with both \(q,bw\) numerical pools live. The proof uses the old invariant-fourth inverse tests on their exact original linear inputs, not a fictitious nineteen-stage order-fourteen tableau.

## 1. Two causal restrictions of the true inverse bank

Use original reverse physical order (clock \(Y=1-C\), lower triangular reversed transpose \(N\)). On the actual original tableau let \(U\) be the clock-invariant rank-three subspace of \(M_6=\operatorname{Ann}E_7\), and \(D_\infty=\operatorname{Ann}U\). The invariant \(M_3\) has rank two and contains the missing \(\eta\). By the lost grade \(5+8\) product the extra local axis can be taken \(e=p\odot\eta\in U\setminus M_3\) for a genuine \(p\in E_5\); it is supported at the original \(\eta\) clock \(\theta\). The real order data give exactly \(bV\subset M_3\) (localize an actual \(V\subset F_5\) direction and use \(M_5\cap U=M_3\)) and \(b\odot w\in M_4\), with nonzero head coefficient. The last is the actual saturated two-product comparison \(bw,bCw\in M_5\) from the saturated live reduction. No pointwise identity for a compact ordinary product is assumed.

First apply the clock-local section quotient \(\pi_\eta=S^{\mathsf T}\) of the original plateau. It removes the last forward \(\eta\)-supporting physical row. In reverse order its redistributed entries are all later than this discarded pivot, its kernel is \(\mathbb R\eta\), and it intertwines the original \(N\) and \(Y\) with the actual compact lower triangular scalar matrix \(\bar N\), compact clock \(\bar Y\), and ordinary column \(\bar b=S^{\mathsf T}b\). The compact first two reflected defects vanish, and the genuine third \(\bar d=D_3'\) is nonzero, lies at a single clock by the compact invariant core argument, and spans \(\bar M_3\). Indeed \(\bar M_4\cap\bar U=\bar M_3\) and two nonzero distinct components of \(\bar d\) would fill the invariant \(\bar U\) with \(\bar d,\bar Y\bar d\), contrary to \(\bar M_4\) noninvariance. The literal terminal was disjoint from \(\eta\) and remains the literal first reverse zero-clock, zero-row ordinary source. The earliest compact row with \(\bar Y_i\bar b_i\ne0\) is exactly the earliest \(\bar d\) pivot, by the true linear and quadratic primitive identities:
\[
   \bar N(\bar Y\bar b)=\bar Y^2\bar b/2,\qquad
   \bar d=\bar N(\bar Y^2\bar b)-\bar Y^3\bar b/3 .
\]
At that row \(i\), the diagonal is \(\bar Y_i/2\) and \(\bar d_i=\bar Y_i^3\bar b_i/6\ne0\). The actual scalar moments ensure such rows, with a clock off both original endpoints; the square \(c^2(1-c)^2\) has strictly positive exact integral. In particular the pivot is not the literal original first forward row.

Now causally compensate this single \(\bar d\) at its first true reverse pivot. For any inverse vector \(x\) subtract \(x_i\bar d/\bar d_i\) then restrict to the other rows; write \(\pi_d\) for this operator and \(E\) for zero insertion at \(i\). Both are clock local; the discarded pivot reads only into later inverse coordinates. Set
\[
        T=\pi_d\bar N E,\quad \beta=\pi_d\bar b,\quad
        R=\pi_d\bar N\bar d,\quad L=\pi_d\pi_\eta e.
\]
The tested stage matrix is lower triangular in the retained chronology. The combined covector map \(\pi=\pi_d\pi_\eta\) has kernel exactly the original invariant \(M_3\), not the whole \(U\). Every local sum is preserved when deleting either pivot, since both \(\eta\) and \(\bar d\) kill their local units. The literal first forward row was not removed by \(\pi_\eta\) (the missing support has at least four raws and its last supporting row is removed) or by \(\pi_d\); its literal evaluation remains the final reverse coordinate. Neither projection touches the marked terminal, and both leave its ordinary weight nonzero and its inverse clock zero.

For any inverse polynomial input \(P\) of degree at most \(j\le6\), the compact true discrepancy \(\bar N(\bar b P(\bar Y))-\bar b(IP)(\bar Y)\), \(I P(y)=\int_0^y P(x)\,dx\), lies in the projected true \(\bar M_{j+1}\), with the genuine terminal-zero grade seven when \(j=6\). This is the original grade-thirteen scalar Fubini pairing and \(\pi_\eta\) intertwining; it assumes no compact nonlinear weight at grade thirteen. The second quotient adds exactly a multiple of \(R=\pi_d\bar N\bar d\), by the removed single source. This \(R\) is nonzero: if zero the two compact exact \(D_2,D_3\) identities project to exact primitives of \(\beta y,\beta y^2\), requiring diagonals \(y/2,y/3\) at the first retained nonzero scalar-weighted inverse clock. Such a clock exists by the preserved local-sum moment rule. Thus \(R\) spans \(\pi M_4\), and
\[
  \pi M_5=R\mathcal P_1,\quad
  \pi M_6=R\mathcal P_2+\mathbb R L,\quad
  \pi M_7^0=R\mathcal P_3+\mathbb R L,\quad
  \pi(b\odot w)=\kappa R,\quad \kappa\ne0.                      \tag{1}
\]
The exact degree-zero, degree-one and degree-two comparison equations are also preserved with the same pivot source: if \(s=\bar Y_i\), \(\gamma=\bar b_i/\bar d_i\), then
\[
  T\beta=\beta y-\gamma R,\qquad T(\beta y)=\beta y^2/2-\gamma s R,\qquad
  T(\beta y^2)=\beta y^3/3-\gamma s^2 R .
\]
Indeed the compact \(D_1,D_2\) errors are zero and the compact \(D_3\) error is killed by \(\pi_d\), while the discarded ordinary input is always \(\gamma P(s)\bar d\). These are true ranks and clock advances. For example \(R\) has the nonzero \(r=q+\alpha e\) component modulo \(M_3\), and \(Cr\) lies in \(M_5\); one and two extra head shifts in \(M_6,M_7^0\) agree with their paid bands. Because \(\bar N\) advances the true signed grades and \(E\pi_d\) changes an actual vector only by \(\bar d\), we have the exact advances
\[
 TR\in R\mathcal P_1,\quad T(R\mathcal P_1)\subset R\mathcal P_2+\mathbb R L,\quad
 T(R\mathcal P_2+\mathbb R L)\subset R\mathcal P_3+\mathbb R L .
\]
The primitive caps for degrees \(3,4,5,6\) are respectively \(\mathbb R R,\ R\mathcal P_1,\ R\mathcal P_2+\mathbb R L,\ R\mathcal P_3+\mathbb R L\). Consequently every low commutator and capped head advance in the earlier invariant tests is an actual experiment on this same \(T\); none is a product on compact RK stages.

## 2. Re-earn all pointwise inverse ratios from original local data

The actual Gram results of the [escaping-fourth proof](../dirk14-width-twenty-deficient-twelfth-plateau-m6-two-two-escaping-exclusion/README.md), §2 before cube-dependent claims, used only the shared numerical bands and ordinary / signed moment budgets. They give the real radical \(V\) on \(D_\infty\), the formal cardinal lifts, and the head count \(m=11,12,13\). Write \(J\) for the hull of its \(13-m\) proper formal clean labels, \(f=D/J,\ g=P/J\) from the actual origin lift \(Z_0+e_s=D(c)+u_1+wP(c)\). All roots extra to \(J\) were excluded by the original no-extra-root proof whose pooled premises were paid there. Thus \(f,g\) are coprime, \(\deg f=m-7,\ \deg g\le m-11\), and \(f\) is nonzero on all heads. At every actual nonformal nonendpoint clock \(t\), the canceled origin lift says \(f(t)1_t+g(t)w|_t\in V\) on that block. Multiplication by the actual \(b\) puts it in the actual \(M_3\), including at \(\theta\). Hence
\[
                          f(t)\beta+\kappa g(t)R=0                 \tag{2}
\]
pointwise in the retained test coordinates at that clock. On an unheaded nonformal block \(1_t\in V\), so \(\beta=R=0\). If \(g(t)=0\) at a head, (2) forbids weighted retained entries there; there is no division by \(g(t)\) or automatic omission of a pure \(R\) there.

**Off-carrier classes.** At any clock \(t\ne\theta\), actual multiplication by every grade-five representative of \(1,V,w\) preserves \(U|_t=M_3|_t\), by the genuine \(E_5 E_5\) pairing with \(M_3\) proved in §1 of the escaping-fourth proof. Thus the local trace is a true coordinate-class algebra. Its annihilator at most one-dimensional either vanishes or is a genuine pair difference; it cannot span a larger supported group because the local profile classes already generate the whole class algebra. On those clocks \(\pi_\eta\) does nothing, and if a \(\bar d\) compensation occurs there it sums the true same-profile pair, preserving its constant \(w\). Hence \(\kappa R_i=w_i\beta_i\) literally on these retained coordinates. The radical is exactly the zero-mass classes; at a proper formal head this allows at most two weighted ratio values (one may be zero), and at a headless formal label one ordinary clean class. At a regular head at least one weighted ratio survives, because otherwise all \(R_i\) at that block would vanish, contrary to its actual head norm \(B(w_t,w_t)\ne0\) and the projected ordinary \(bw\). This ensures enough genuine distinct nonzero exterior weighted labels; even dropping the two endpoints, all proper formal labels and the one carrier leaves at least six of eleven heads, and at least eight of twelve or thirteen heads. In particular there are six exterior labels even with the carrier and both possible marked labels omitted, enough for the first six distinct nonzero detections and any optional local carrier compensation. The two literal endpoints are kept separately.

**Numeric origin.** The actual [two-forward-core-clock lemma](../dirk14-m6-invariant-fourth-two-nonzero-core-clocks/README.md), §1, uses only the original \(C(2)\), actual \(h,Ah\in F_4=V\), literal first and second distinct nonzero forward clocks and ordinary scalar moments. On the present unreduced tableau it therefore shows \(V|_0=0\). Put
\[
   K_0=b\odot(f(0)1_0+g(0)w|_0)-(f(0)/56)\,\mathbf e_1^{\mathsf T}.
\]
The actual origin lift gives \(f(0)1_0+g(0)w|_0=f(0) Z_0\), since \(D(0)=1\), \(V|_0=0\). Its true ordinary mass \(1/56\), orthogonality to the genuine local \(w\), and the literal first row's \(w_1=0\), give \(K_0\in U\). Hence on every **nonliteral** retained original-zero coordinate,
\[
                      f(0)\beta+\kappa g(0) R=\pi K_0 .
\]
If \(\theta\ne0\) the right side is zero. If \(\theta=0\) and it is nonzero choose \(L=\pi K_0\); otherwise use the same homogeneous law with the original \(L\). The literal original first row is not assumed to have this law and occurs too late for all early measurements. The actual retained number of coordinates at any clock is \(\dim D_\infty|_t+\mathbf1_{t=\theta}\): their original local dimension was \(\dim D_\infty|_t+\dim(U|_t)\), and \(\pi\) removes exactly \(\dim(M_3|_t)\) physical rows there. At original zero in the carrier case, this leaves at most **two nonliteral** coordinates if headed and one if headless, after the literal last inverse row is accounted for. Thus the earlier origin-phase counts require neither a raw weight sign nor any equality of compact products.

**Unit and formal carrier.** If \(\theta\ne1\), the local trace at numeric one is full, since the compact \(d\) pivot has nonzero inverse clock and both \(\eta,e\) are at \(\theta\). Its signed radical consists of zero raw ordinary weights; hence there is at most one additional oriented-zero live head besides the literal terminal, and it has \(R\ne0,L=0\). If \(\theta=1\), \(L\) stays at inverse zero; at that clock the scalar probes are anchored, so the tested oriented-zero shapes use \(R,L\) columns only. No removal of actual preterminal unit stages is used. At a proper formal carrier that is headed, \((\beta,R,L)\) has rank three. Any dependence would put a true combination of \(b,bw,e\) in \(M_3\) locally. Pair with the true local \(1,w\) rows of \(D_\infty\); their ordinary Gram has a nondegenerate positive formal line and nonzero head line, so both coefficients of \(b,bw\) vanish, then \(e\notin M_3\) kills the last coefficient. At a headless formal carrier \(R=0\) literally on the whole clock, and positive \(\beta\)-pool and zero \(L\)-pool make \((\beta,L)\) independent. Thus this bank exactly has the previously used formal repeat and zero-head alternatives, not assumptions of a regular value at a marked measurement.

For completeness, both true reflected axes in the compact \(M_4=\operatorname{span}(\bar d,\bar N\bar d)\) vanish before the compact \(d\)-pivot. Any compact ordinary weighted row before that pivot has inverse clock zero by its firstness. The test therefore has the literal first inverse terminal and anchored zero-clock contingencies counted above, whether or not intermediate silent raw rows exist. Subsequent same-clock lower triangular shear in \(T\) retains the first weighted row of each ratio class and at the carrier the first weighted source, making later visible carrier rows pure. The remaining \((R,L)\) pairs are retained greedily in their actual order, not permuted. A wholly silent coordinate is removed only from these tests, since all the paid inputs, primitive errors and successive advances are zero there. This verifies precisely the linear model conditions of the older invariant dispatches. It neither identifies \(A\) with that restricted linear matrix nor charges a higher compact nonlinear order.

## 3. Three exact linear dispatches, with their original nonzero budgets

The applicable implications of the earlier manuscripts are the following; the input is our original scalar/adjoint bank, not their top-level raw-width hypothesis.

| Head count | Earlier mathematical steps and exactly what is transferred |
| --- | --- |
| \(m=11\) | The [invariant eleven-head proof](../dirk14-m6-two-two-live-bw-eleven-head-invariant-fourth-complete/README.md), §§1–4, uses a fixed quartic \(f=D/J\) and constant nonzero \(g\) at all \(L\)-free regular readings, with exactly two optional proper marked labels. Its four-free gate allows 0,1 or 2 measured marks and treats all true zero marked heads before using a nonzero ratio. The corrected origin law, regular homogeneous carrier, headless formal rank-two and headed formal rank-three options are exactly those paid in §2. In the chronological sections the first four and five are actual relative tested rows, and any exterior repeat has the independent retained pair in §2. The pure, extra-unit, clean-fifth/sixth, and next-row tests then have the very same caps (1) and rank pairs. Neither these subcases nor their fixed factor eliminants use an original raw support count beyond the origin count we have paid. They give the contradiction for every \(\theta\). |
| \(m=12\) | The [invariant twelve-head saturated join](../dirk14-m6-two-two-live-bw-twelve-head-invariant-fourth-saturated-complete/README.md) uses the same \(\pi(bw)=\kappa R\) and the actual affine-or-constant \(g=P/(x-a)\), with one formal proper mark \(a\). Its input stops at unit 1, formal headless, corrected origin, or proper regular carrier (including zero-exterior marked heads) depend only on (1), homogeneous (2), and the finite ranks and origin equation above. In particular a regular carrier return cannot be an independent weighted/pure head with nonzero \(R\) once the genuine ratio law is paid, but an unweighted \(g(\theta)=0\) clock is treated by the \(L\)-free fifth test, not by a division there. At formal headed \(\theta=a\), the cited join §§1–3 uses only the rank-three carrier, the \(\beta\)-zero pure pairs after causal shear and the literal relative prefix. It treats zero weighted head at the carrier, headless or zero formal exterior conditions via the earlier fully paid scalar gates rather than imposing a nonzero fit. All numerical and pivot premises hold in §2, hence its same early-gaps and post-fifth determinants close this case. |
| \(m=13\) | There are no proper formal marks. In the [first-two gap reduction](../dirk14-m6-two-two-live-bw-thirteen-head-first-two-independent-gap-reduction/README.md), the [first-four ingress](../dirk14-m6-two-two-live-bw-thirteen-head-fourth-charged-ingress/README.md) and §§1–2 use precisely the capped bank (1), one local carrier, at least five true exterior nonzero detections and the absence of exterior unequal proper repeats. Their orientation-zero stages are expressly anchored; first-four charge rules out \(\theta=1\). They require only the measured scalar equations and independent (head, carrier) pair for the two surviving gaps. Section 3 of the first-two gap reduction excludes all proper original carrier clocks in our branch, since (2) is homogeneous and the required pure nonzero-\(R\) pair would need a nonzero charge, impossible with \(bV\subset M_3\). At original zero, if the charge is nonzero, \(F_0=f(0)=1\) and \(G_0\) is the same normalized \(g(0)\), as the actual corrected equation forms the two-row law. The [corrected-origin completion](../dirk14-m6-two-two-live-bw-thirteen-head-corrected-origin-complete/README.md), §§1–3, uses just that law on nonliteral rows, the degree-at-most-two \(g\), and the fixed absolute inverse scale 1. Its early and delayed checks have exactly the same effective ratio (or exact zero when \(G_0=0\)), and no extra raw count beyond the two retained nonliteral slots or assumption of an escaping cube. This gives the final contradiction. |

In particular these transfers do not join the older escaping-fourth physical shared-carrier proofs, which use different raw product constraints; that branch was independently excluded in this deficient setting. They do not require an original nineteen-stage tableau as an oracle. We paid each order-dependent signed or ordinary pairing on the original twenty-stage method, then used the exact same relative linear tests and fixed arithmetic.

This closes the invariant fourth and the complete deficient \(M_6\) placement, as claimed.

## Replay

Both modes verify all direct source manifests and independently check the two localized quotient controls, origin counts, and head-count dispatch. The pinned prior arithmetic packets contain their own exact modular/real gates; no Lean-native theorem or claim about full \(E_{12}\) is supplied by this proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
