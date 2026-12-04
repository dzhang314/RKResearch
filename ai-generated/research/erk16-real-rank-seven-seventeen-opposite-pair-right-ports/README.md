# Opposite-pair reverse ports in the seventeen-seed empty-uniform chart

Work over the reals in the original strictly explicit width-26 order-16 chart \(f_8=10\), zero first reflected seed, \(\dim L_6=7\), and seed-supported \(P=E_8^\perp\). There are seventeen physical quadratic seed sites on at least fifteen numerical seed clocks; the uniform fifth seed trace is empty.

* In the localized reverse band, **three physically living offseed stages are impossible**, at any literal origin (seed, living offseed, or silent offseed), for any paid initial surplus grade. The localized case with four physical living stages but only three numerical living clocks is likewise excluded.
* Separately, in the polynomial or divided reverse band with three physically living offseed stages, a literal seed origin is impossible.
* With three physically living offseed stages the compensated uniform sextic cannot have a root at the unit clock. These assertions leave other seventeen-seed cases open. They do not give an unrestricted width exclusion.

Here the “uniform” trace uses ordinary polynomial evaluations on the original seed sites. All adjoint row calculations use the original physical tableau and keep its repeated copies separate.

## 1. The localized row is a literal opposite pair

Use \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), \(N=A^{\mathsf T}\). Write \(\xi\) for the localized **forward** clock, and \(\mathbf h\) for its nonzero signed row. The [early surplus classification](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands) gives \(\mathbf h\in L_\tau\) with actual \(\tau\le4\), hence \(\mathbf h\in L_4\subset E_{10}^{\perp}\). It also gives \(L_5=\mathbf d\,\mathbb R[X]_{\le4}(\mathbf c)+\mathbb R\mathbf h\), \(P=\mathbf d\,\mathbb R[X]_{\le5}(\mathbf c)+\mathbb R\mathbf h\); consequently \(NL_5\subset P\). All these are original weighted rows.

The [empty uniform fifth ingress](../erk16-real-rank-seven-seed-only-eighteen-empty-uniform-only/README.md#3-no-uniform-fifth-trace-at-most-eighteen) gives a nonlocal true \(F_5\) lift \(\mathbf w\), with normalized seed values \(W=Q+\alpha\mathbf h/\mathbf d\), \(\deg Q\le5,\ Q\ne0,\ \alpha\ne0\). Also
\[
                       \mathbf b\odot\mathbf w
                                =\mathbf d\,P_0(\mathbf c)+\nu\mathbf h,\qquad
                       \deg P_0\le3 .
\tag{1}
\]
For the degree compare the actual weighted first and second clock marks in \(P\); away from the one special clock there are at least fourteen numerical seed labels. The zero ordinary total of \(\mathbf h\) follows from its actual grade. Nothing is identified across physical copies.

At the localized clock there are two or three seed sites, since \(\mathbf h\ne0\) is supported there, has total zero, and there are at least fifteen numerical labels on only seventeen physical sites. The true row \(\mathbf h\) annihilates \(1,\mathbf w,\mathbf w^{\odot2}\): these are actual full grades zero, five and ten, not just a scalar model. Grouping by the actual \(w_i\) values on this fibre and using at most three Vandermonde rows forces each group sum of \(\mathbf h\) to be zero. If three sites all had the same \(w_i\), the seed-trace formula \(W=Q+\alpha\mathbf h/\mathbf d\) would make \(\mathbf h/\mathbf d\) constant nonzero on the whole triple, so the actual quadratic \(\mathbf d\) pool at \(\xi\) would vanish. The other fourteen seed clocks would then be singletons, with signed moments through degree thirteen, forcing their nonzero pools to vanish as well. Thus this all-equal triple is impossible.

Consequently \(\mathbf h=h_p(\mathbf e_p-\mathbf e_q)\) for two actual sites \(p,q\) at \(\xi\), with \(h_p\ne0\) and \(w_p=w_q\). Their \(h_i/d_i\) are equal, and \(d_p+d_q=0\). This proves the opposite-pair assertion for **all** early localized surplus grades, not just the fourth-grade triple. Put \(\mathbf v=\mathbf e_p+\mathbf e_q\) and \(B=b_p+b_q\). Equation (1) at the two sites gives \(BW_p=0\).

For later use, the span for \(N\mathbf h\) is specifically \(L_5\) as above. Therefore its two normalized pair reads are equal; the first in reverse physical order is zero by causality, and the other could only read this first copy in \(\mathbf h\). Hence the direct pair-to-pair entry of \(A\) is zero. This gives \((A\mathbf v)_p=(A\mathbf v)_q=0\). Moreover \(N\mathbf h\) is seed-supported, so the actual physical rows of \(A\) at \(p,q\) agree on **each original offseed column**. This latter equality is not an assertion about pooled taps.

## 2. A true stop at one of two numerical clocks

Away from \(p,q\) the actual seeded ordinary \(Q\) fit is \(\mathbf d\,P_0\), including the third copy of the localized fibre if present: there \(W=Q\). On the supported pair any remaining zero-total part is a multiple of \(\mathbf h\). Thus the actual seed-supported portion is
\[
           (\mathbf b\odot Q(\mathbf c))|_{\rm seeds}
                  =\mathbf d\,P_0(\mathbf c)+u\mathbf h+\tfrac12 BQ(\xi)\mathbf v
\tag{2}
\]
with the notation that both sides are zero offseed. In particular actual ordinary power moments yield
\[
      \int_0^1 Q(X)R(X)\,dX=
               \sum_{\text{living offseed }i} b_iQ(c_i)R(c_i)
                       + B Q(\xi)R(\xi) \qquad(\deg R\le10).
\tag{3}
\]
The ordinary degree is at most fifteen and the signed degree at most thirteen.

Let \(j\) be the last physical individually living offseed site with \(c_j\ne1\), \(\beta=c_j\). Such a site is ensured by the actual two-dimensional endpoint Gram on the compensated uniform trace. The true reverse primitive for \((1-X)Q\) (input degree at most six) has its original residual in \(L_6=P\). In (2), even after multiplying by \(1-X\), the first two rows are in \(L_5\) by \(\deg P_0\le3\) and localization of \(\mathbf h\). Their advances vanish at \(j\). Every physically later living offseed input has clock one, so its factor \(1-c_i\) is zero.

* If \(B=0\), the pair residue in (2) is absent. Thus directly \(\int_\beta^1(1-X)Q=0\), with no assumption on the two normalized \(b\)-values or pair order.
* If \(B\ne0\) and at least one pair copy is before \(j\), its tap from \(j\) is zero by strictness; the other copy's tap is the same because \(N\mathbf h\) is seed-supported. Thus both actual pair taps from \(j\) vanish and again \(\int_\beta^1(1-X)Q=0\).
* If \(B\ne0\) and both pair copies are later than \(j\), use the normalized difference of the two true reverse primitive rows for the same input. The residual in \(P\) has equal normalized pair reads. Their subtraction, multiplied by \(d_p\), gives
  \[
     \mathbf v^{\mathsf T} N\bigl(\mathbf b\odot(1-\mathbf c)\odot Q(\mathbf c)\bigr)
                                =B\int_\xi^1(1-X)Q .
  \tag{4}
  \]
  The seeded portion on the left disappears: the first two terms of (2) advance into \(P\) which annihilates \(\mathbf v\), and \(\mathbf v^{\mathsf T}N\mathbf v=0\) from the direct pair calculation. The offseed contribution is \(\sum_i b_i(1-c_i)Q(c_i)(A\mathbf v)_i\). If both copies are later than \(j\), strictness makes \((A\mathbf v)_i=0\) at every nonunit living offseed row. Thus the actual stop in this case is \(\int_\xi^1(1-X)Q=0\).

These conclusions do not install a virtual stage at \(\xi\). At actual grade-four surplus the [original reverse event](../erk16-real-fourth-reverse-surplus-localized/README.md#1-the-required-physical-event) additionally shows that one supported copy is physically after \(j\): the offseed event is impossible by seed support, and the differing repeat in the reverse prefix necessarily compares the third unpaired copy with a supported one. This literal event is not needed for the three-way right-port alternative.

## 3. Close the fixed sextic and the remaining localized three-live cases

The [rank-three seventh trace theorem](../erk16-real-rank-seven-seventeen-third-trace-fixed/README.md) writes the compensated ordinary generator of \(T_7\) as \(J=(X-\xi)Q\), with \(J,XJ\) ordinary seventh seed traces and \(J\) actually realized in \(F_6\). The three physical living offseed case forces rank-three seventh trace and three distinct living clocks, by its endpoint Gram. Four physical living offseed sites with only three numerical clocks also have this rank-three case; their five silent axes already lie in \(F_6\), hence their literal origin is not silent offseed.

Let \(H\) denote the hull of these **three numerical** living clocks, including the terminal one. If the literal origin is not silent, \(JH\) is the fixed nine-point Lobatto hull by the same rank-three theorem. For a literal silent origin and \(JH(0)=0\), it is also fixed: the actual \(J\)-moment formula through degree nine gives \(\int JH R=0\) through \(\deg R=6\), and the endpoint factors leave the unique degree-seven orthogonal polynomial for \(X(1-X)\). In these fixed cases \(Q\) is the quintic containing five of the six omitted nodes of \(JH\), whereas \(\xi\) is the sixth omitted node, and \(\beta\) is a live node. Thus both \(\xi,\beta\) are outside \(Q\), possibly zero but not unit. The [147 exact proper quintic right tests](../erk16-real-rank-seven-seed-only-eighteen-closed/README.md#3-a-true-backward-primitive-at-the-penultimate-living-offseed-site) and [21 zero-clock tests](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md#4-exact-scope-of-the-extra-arithmetic) make **both** right integrals nonzero. Each of the three actual right alternatives contradicts this. Specifically at fourth-grade surplus, nonzero \(B\) and (4) require a supported copy before \(j\), while the original reverse event puts the other after it; row equality on offseed columns then kills both \(j\)-taps. For \(B=0\) the contradiction is the direct stop, not an asserted straddle.

The only remaining localized three-physical-live situation has literal silent origin and \(JH(0)\ne0\). If \(B Q(\xi)=0\) or \(\xi\in H\), then (3) has at most the three live numerical clocks. In that case \(QH\) is orthogonal to polynomial degrees through seven, but \(QH/(X-1)\) has degree at most seven and gives a positive self-test for \(1-X\). Thus \(B\ne0,\ Q(\xi)\ne0,\ \xi\notin H\). In particular \(W=0\) on the pair, and **all actual \(F_7\) values there are zero**, since their seed traces are \(W\mathbb R[X]_{\le2}\) by the rank-three theorem. The scalar rule (3) now uses the four distinct clocks \(H'=(X-\xi)H\). The monic \(G=QH'/(X-1)\), after harmless scalar normalization of \(Q\), is orthogonal through degree six for \(1-X\); it is either the fixed monic degree-seven polynomial \(K_7\), or \(K_8+\eta K_7\). None of the chosen ordinary endpoints used below is zero or one: the moving case has \(JH(0)\ne0\), and \(\xi\) is outside \(H\) which includes one.

For a real left stop, let \(q\) be the earlier *physical* supported pair copy and \(a\) the first physical living offseed row. If \(q\) is before \(a\), test \(XQ\) at \(q\); otherwise test it at \(a\). The actual degree-six primitive discrepancy and the advance of \(C\mathbf w\) both belong to \(F_7\), hence vanish at the selected pair or live row. At seed sites their input difference \(XQ(\mathbf c)-C\mathbf w\) is supported only on the two pair copies, neither of which can precede the selected receiver. All nonorigin silent offseed axes lie in \(F_6\) by the actual rank-five kernel and silent anchor. Their advances are quiet at the receiver; the literal origin is killed by the **forward** factor \(X\). There is no earlier living offseed contribution. Thus
\[
                                 \int_0^{u} XQ(X)\,dX=0,
                     \qquad u=\xi\ \text{or}\ u=a .
\tag{5}
\]
In the fixed \(K_7\) case \(Q\) is quartic, and the right stop of Section 2 alone contradicts the [105 fixed right tests](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md#3-five-and-six-living-stages). In the moving case \(Q\) is quintic. Its actual roots, the distinguished left root \(u\), and the distinguished right root from Section 2 are exactly selections in the [two degree-210 Radau norms](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md#4-the-literal-origin-cannot-be-silent-offseed). The corresponding zero is impossible by their exact gcd one; the distinguished left and right choices may be the same factor index of the complement. A complement factor may have the same value as a selected \(Q\) root at a collision, but its factor index remains distinct. These arguments close the whole localized three-live case.

## 4. Separate polynomial and divided bands at the literal seed origin

For three living offseed stages and literal seed origin, the [rank-three theorem](../erk16-real-rank-seven-seventeen-third-trace-fixed/README.md#5-shape-of-the-actual-quadratic-labels) proves that in these two bands all seventeen physical seed clocks are **numerically distinct**. Its signed polynomial or divided measure is nonzero at every seed and has moments through fifteen, so at most sixteen numerical labels would force all pools zero, impossible with seventeen sites on at least fifteen labels. Thus the literal seed origin is the sole seeded numerical zero.

The actual fixed sextic \(J\) has \(J(0)=0\). The genuine ordinary fit is \(b_iJ(c_i)=d_i P(c_i)\) on seeds, of degree \(\deg P\le4\), by the compensated lift (polynomial band directly; divided band after the true denominator mask). Applying this at the literal origin with \(d_i\ne0\) gives \(P(0)=0\). Write \(J=XQ,\ P=XP_0\), \(\deg P_0\le3\). On all other seeds \(b_iQ(c_i)=d_iP_0(c_i)\); the possible discrepancy is one **literal earliest seed coordinate**, not an unspecified repeated zero group. The seed-supported part of the true \((1-X)Q\) input, other than that discrepancy, lies in \(L_5\): in the divided form use \(\mathbf d=(C-\eta I)\mathbf g\), so the signed coefficient degree is at most five. At the last physical nonunit living offseed row the exceptional literal origin has no reverse tap by strictness. The reflected factor \(1-X\) is not asserted to vanish there; it is the absence of a tap into that original column which removes the discrepancy. Offseed later unit values are masked. Thus the same true degree-six stop \(\int_\beta^1(1-X)Q=0\) contradicts the fixed quintic right test, since \(Q\) is five omitted nodes and \(\beta\) is a living proper node.

## 5. A separate endpoint restriction for the other three-live cases

In any of the high seed-supported three-physical-live cases still under consideration, the genuine compensated polynomial \(J\) has degree at most six and \(\mathbf b J\) on seeds lies in \(L_5\). This follows from the degree-at-most-four quadratic fit for this compensated lift, with the divided weight costing one additional degree. If \(J(1)=0\), the **unmasked** degree-six \(J\) input already gives \(\int_\beta^1 J=0\) at the actual last proper living site: all later living values are killed at one, its seeded advance is in \(P\), and the entire reflected primitive error is in \(P\). Here \(H\) has three distinct living clocks and \(\int JH R=0\) through degree six. Since \(J(1)=0\), \(JH/(X-1)\) has a root one. Orthogonality for \(1-X\) forces degree eight (the degree-seven orthogonal polynomial has no endpoint root), so
\[
                       JH/(X-1)^2=K_7^{(2)}
\]
is the fixed monic degree-seven polynomial orthogonal for \((1-X)^2\). The displayed right stop is now \(-\int_\beta^1(1-X)\,Q_5=0\), where \(Q_5=J/(X-1)\) is the product of five of its seven proper roots and \(\beta\) is outside those five. The attached exact finite splitting-field replay excludes all 42 choices at each of 1033 and 100483. This never assumes an origin anchor.

These closures do not concern positive uniform fifth traces, the generic four-distinct-live cases, or five living offseed sites. In the polynomial/divided bands the three-live case with literal living or silent offseed origin and \(J(1)\ne0\) is not closed here.
