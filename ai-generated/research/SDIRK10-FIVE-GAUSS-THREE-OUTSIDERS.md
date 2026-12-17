# Strict SDIRK10 at width 15: two outside abscissae on three stages

Consider real strict SDIRK tableaux of ordinary rooted-tree order at least ten with 15 stages and exactly five abscissae of nonzero pooled output weight. Those five are Gaussian. Assume exactly three physical stages are outside those five abscissae, two at one abscissa and one at another. Then:

- The first and last abscissae are Gaussian, and both outside abscissae occur among rows 2–5.
- The last four output weights are nonzero and their reflected evaluation matrix is invertible. The row (KG), defined below, is zero on all stages. If the weights at the repeated outside abscissa are both zero, all four terminal abscissae are Gaussian.

These results refine the [five-node analysis](SDIRK10-FIVE-GAUSS-CLOCKS.md). They do not exclude all tableaux in this case or change the unrestricted real interval (15–17 stages). The proof is written mathematics with exact replay of its finite nonvanishing tests, not a Lean certificate.

## The first and last abscissae are Gaussian

**Result.** Let a real strict fifteen-stage SDIRK tableau have ordinary rooted order at least ten, exactly five numerical abscissae of nonzero pooled output weight, and exactly three physical outsiders, two at one numerical label \(\alpha\) and the singleton at a different label \(\beta\). Then both the first and last physical abscissae are among those five Gaussian labels. Together with the established early census, both outside labels must occur among physical rows 2–5, not row 1. This neither excludes the remaining placements nor changes the unrestricted real interval 15–17. The all-distinct three-singleton case already has Gaussian endpoints by zero singleton weights, and the same-label case was excluded separately.

Use the existing normalization \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ M=XL-LX-L^2,\ K=qM,\ g=Lx-x^2/2,\ G=\operatorname{diag}g\). Use the established signed result \(qG=0\) for this exact double-plus-singleton chart: the \(\beta\) weight is zero, and the \(\alpha\) weights are either both zero or a cancelling pair. The result uses the true width-fifteen saturated order flags, not reflected rooted order.

### The only outside first clock would have a clean early partner

The last weight is nonzero by literal deletion against the unconditional fifteen-stage floor, and \(qL=qY\) puts its original physical clock at \(1-\gamma\). The first clock is \(\gamma\), with \(g_1=1/2\). If \(\gamma=\alpha\), then \(qG=0\) kills the first weight and hence both \(\alpha\) weights; only Gaussian last weight is then possible, which by reflection makes \(\gamma\) Gaussian. If the first clock is outside it must therefore be \(\gamma=\beta\). The last is not Gaussian (reflection), and is not the singleton \(\beta\); it must be \(\alpha=1-\gamma\). Its nonzero weight forces the other \(\alpha\) weight nonzero as well, so the other \(\alpha\) is clean. By the independently established early census that other \(\alpha\) belongs to the first five, in one of physical slots 2–5. Every other clock there is Gaussian except the first singleton \(\beta\).

The penultimate weight is active because \(qL=qY\) would otherwise delete its only later tap. The literal reverse first two clocks are distinct (a repeat gives a padded reverse duplicate forbidden by full \(D_8\)). In this case the second and third physical clocks from the end are Gaussian, since all outside rows are the first and the early/last \(\alpha\) copies. Suppose the third-last were dead. For the positive-length active suffix its true raw equations on the two active reads are the established ones: a nonzero tap, after \(\lambda(1)=0\), forces the normalized reflected third clock to be \(2y-1\) and
\[
 H(y-1)=0,\qquad H(u)=-2+u+4u^2-u^3
\]
where \(y\ne1\) is the second reflected ratio. This uses the actual \(q[L,M]=0\) and \(K(Y-I)=\kappa_{\rm rev}K(L-I)\) before any \(\kappa_{\rm rev}\) division. With \(u=y-1\) and normalized third-dead clock \(\xi\), the two active reads give the divided-difference equations \(u(\xi-1-2u)=0\) and \(\xi-1=\kappa_{\rm rev}(1-u/2)\). In physical reflected units the two Gaussian values then put the first reflected clock \(\gamma\) in the Gaussian splitting field by the common progression. Hence \(y\) belongs to that field, of degree a power of two by the explicit centered Gauss radicals. The rational-root test gives irreducible cubic \(H\), impossible. In the remaining zero-tap case the dead coordinate deletes, again impossible. Thus the first three reverse reads are consecutive active, with two distinct Gaussian clocks following their outside first clock. Their true low-grade identities are the existing STAR (zero mutual tap) or AP (nonzero mutual tap) ingress, before any \(H\) or \(\kappa\) division. In reflected physical units the two Gaussian values \(a,b\) give \(\gamma=(a+b)/4\) in STAR and \(\gamma=2a-b\) in AP. These are exactly the 20 STAR and 16 AP first-slot-outside frames of the shared provider, including exact exclusion of the four AP choices that are all Gaussian. This argument never treats a dead fourth-last stage, and does not use the separate dead-\(\alpha\) raw guard.

### Four clean placements, three true primitive reads

Use the split prime \(1579\) of the archived early provider. In the Gaussian splitting field, at a place above it all five roots reduce distinctly to \(403,772,790,808,1177\); the linear frame solutions therefore transport exactly, not by approximate root pairing. Their \(\gamma\)'s are units and \(\gamma\) differs from all five Gaussian residues by the original frame guards. Also \(1-\gamma\) differs from those residues by reflection. Put \(w=(1-\gamma)/\gamma\). For slots 2/3 use the **reverse** first-three frames just earned to know \(\gamma\). For slots 4/5 the **forward** first three also have \(\gamma\) as their sole outside, and give the same enumerated frame set. No common-frame identification is assumed.

* **Slot 2.** The true clean second value would give \(1+2(w-1)-(w-1)^2=0\), by the actual two-row clock defect. All 36 residues are units.
* **Slot 3.** The true STAR comparison forces \(c_2=5\gamma-1\) because the third clock is \(1-\gamma\). None of the five Gaussian roots can have this value in any of the 36 possible \(\gamma\) frames. In AP the required middle clock is \(1/2\) exactly. Let \(u=(1/2)/\gamma-1\ne0,\ t=L_{32}\). The actual third grade-three identities at this centered progression give \(H(u)t=2u(3u-2)\) and \(2g_3=1+4u-4u^2+2tu\). The first identity follows by comparing \((X-I)g=\kappa Ng\) after the true third clock \(1+2u\) is fixed; only the nonzero \(u\) is canceled. Thus \(g_3=0\) requires \(H(u)(1+4u-4u^2)+4u^2(3u-2)=0\), no \(H\) inverse. All 36 residues are units.
* **Slot 4.** On the forward first-three frame let \(U\) be the actual quadratic interpolation of the three defects, and \(m=(J-I)U\). The true fourth ordinary comparison \(B(w)g_4=m(w)\) makes a clean fourth require \(m(w)=0\), without dividing by \(B(w)\). All 36 evaluations are units.
* **Slot 5.** The fourth is Gaussian. By the existing exact early frame provider a repeated Gaussian fourth duplicates an earlier strict row; for the three legitimate Gaussian fourth choices the actual \(V=(1,x,x^2,g)\) on the first four is invertible and their defects nonzero. Hence \(F_4=GE_2\). With \(g_5=0\) the true strict tap row on those four predecessors solves the transpose system with targets \((w-1,w^2/2-w,w^3/3-w^2,0)\), the actual consistency, quadratic, cubic and \(Ng\) comparisons. The genuine \(e=Lx^3-x^4/4\in F_4\) must have zero fifth read. Its literal scalar read is \(e_5=\ell x_{\rm pre}^3+w^3-w^4/4\). The 108 evaluations of this single primitive are units. No extra fifth fit or unknown-clock root scan enters.

Thus first outside is impossible, and reflection now also makes the last Gaussian. The 36 enumerated frames are role counts, not a claimed number of distinct possible actual diagonals.

## The terminal four have nonzero weights

**Result.** Consider a real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled abscissae and precisely three physical outsiders, at two numerical clocks. Let \(\alpha\) be the physical double clock and \(\beta\) the singleton. The earlier census gives \(qG=0\) and an occurrence of each label among the first five. The last four physical weights are all nonzero, their actual weighted reverse bank \(V=(1,\widehat x,\widehat x^2,\widehat g)\) is invertible there, and \(KG=0\) globally. In particular if the two \(\alpha\) weights are zero then the last four numerical clocks are Gaussian. The new step excludes a dead fourth-last \(\alpha\), by fixing its clock from the true raw affine read and reusing only small forward bank tests. The chart is not excluded, and the unrestricted width interval is unchanged.

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ N=L-I,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ K=qM\). All annihilator and product grades below are the real saturated width-fifteen ordinary rooted ones. A dead unused column can be deleted, and a genuine padded strict duplicate can contract, by the unconditional width-fifteen floor; neither operation has to preserve the clock inventory. In particular this proof does not replace a zero **pooled** outside weight by a zero individual one unless stated.

### A dead fourth-last outsider fixes the earlier copy exactly

Suppose physical stage twelve is outside and dead. The singleton \(\beta\) is already in the first five, so this stage is \(\alpha\); its only mate is in the first five. Both individual \(\alpha\) weights now vanish by their zero pool, and \(\beta\)'s own weight is zero. The last and penultimate stages are active (deletion and the consistency \(qL=qY\)), hence Gaussian, and their reflected clocks are distinct. The actual raw third-dead equations give either deletion or the old irreducible cubic \(H(u)=-2+u+4u^2-u^3=0\) at the two active Gaussian reflected ratios, where \(u=y-1\). That is impossible in the \(2\)-power-degree Gaussian splitting field. Thus the last three are genuinely active Gaussian and form the true centered progression in reverse normalized coordinates. Reflection in physical units sends \(c\mapsto1-c\); since the last physical clock is \(1-\gamma\), \(\gamma\) is Gaussian, and the centered distinct triple pays \(\gamma\ne1/2,\ \kappa\ne0\). The actual reflected first-three quadratic interpolant is the usual \(U=U_\gamma\) for this centered frame. Do not use that \(U\) for a non-Gaussian first-three **forward** frame.

Set \(a=\alpha/\gamma\) and \(\zeta=\gamma^{-1}-a\). The two known true raw equations after \(\lambda(1)=0\), at the dead site, have determinant
\[
 \delta(\zeta)=(\zeta-1-\kappa U_1)(U_2-\tfrac32)
                    +\kappa U_2(\zeta+1+U_1).
\]
If it were nonzero those equations would kill \(\lambda(\widehat x)\) and \(\lambda(\widehat x^2)\); the three actual distinct reflected clocks then give zero taps, contradicting deletion. Thus \(\delta(\zeta)=0\). Crucially this is not a new polynomial: with
\[
 B(X)=(X-1)/\kappa-U_1-U_2D_1(X),\qquad
 D_1(X)=\tfrac23\big(X+1+(X-1)/\kappa\big),
\]
exact expansion gives \(\delta(X)=-(3/2)\kappa B(X)\) over characteristic zero. If \(B_0,B_1\) are its affine coefficients, the four Gaussian frame checks at a single split place retain \(B_1\ne0\). Hence the real normalized outside value of the earlier and later \(\alpha\) is the **known value**
\[
                    a=\gamma^{-1}+B_0/B_1 .
\]
All coefficients in this expression are integral at the chosen split place except for inverted denominators which are units there. The replay also checks \(a\) keeps a distinct residue from all five Gaussian normalized values and that \(m(a),B(a),T(a)\) are nonzero for the centered Gaussian frame, where \(m=(J-I)U\) and \(m-BU=\eta T\).

### If either outsider is in the first three, the actual fifth bank suffices

Exactly two outsiders are in the first five in this dead-terminal branch, one of each label. The first physical clock is Gaussian, so any outsider among the first three occupies slot 2 or 3. From the exact first-two calibration the literal first three are distinct. Their true column identities, before any division by \(\kappa\) or \(H\), give either the zero-mutual-tap relation \(c_2+c_3=4\gamma\) or the progression \(c_3=2c_2-\gamma\).

* If only \(\alpha\) is in the first three, the other two first-three clocks are actual Gauss nodes. These equations give the old finite candidates at this slot. The 56 comparisons against the fixed \(a\) exclude all such frames.
* If only \(\beta\) is in the first three, the same finite frame calculation gives its actual value and the two Gaussian ones. The remaining early outsider \(\alpha\) is then the fourth or fifth physical clock, with normalized value \(a\). For a fixed fourth, the actual three-tap solve gives \(g_4=m_{\rm frame}(a)/B_{\rm frame}(a)\); the fourth is dirty and \(V\) invertible by the unit checks. Test the actual fifth quadratics at every Gaussian fifth clock (280). For a fixed fifth, the possible distinct Gaussian fourth clocks use the existing invertible three-tap frames, giving 168 fifth comparisons.
* If both are in the first three, their normalized values are \(a\) and its \(4-a\), \(2a-1\), or \((1+a)/2\) partner, according to position and true branch. There are four frames per \(\gamma\). The fourth/fifth physical clocks are Gaussian; there are 320 fifth comparisons.

These are the existing `three_frame`, `fourth_frames` and `fifth_rows` operations at explicitly fixed clocks. For each frame admitted to the fifth comparisons, the first-three denominators and nonzero defects (including \(\kappa\) and the progression \(H\)) are retained *after* the affine clock substitution; a singular real candidate would fail the respective unit check, not silently disappear. On each fourth, \(B\) and the fourth defect are units and the literal \(V\) is invertible. Any fourth repeat would duplicate before entering the fifth comparison. The two true fifth grade-four defects are \(Lx^3-x^4/4\) and \(L(Xg)\). The same two quadratic polynomials in its actual \(g_5\) come from the literal four-tap moment inversion and \(F_4=GE_2\). At a fifth repeat the exact padded duplicate is a common root, removed by division by the literal linear factor; any other root must remain. Leading coefficients and the resultant of the retained pair are nonzero at the chosen place. Nothing enumerates actual unknown \(g_5\) or divides by it.

### Both late in the first five: one known abscissa and one paid scalar probe

The actual first three forward clocks are now Gaussian and hence the same centered progression, with the same \(U,T,B,m,\eta\). Write \(v=x_4,w=x_5\). They are distinct outsiders and one is the known \(a\). As \(m(v)-B(v)U(v)=\eta T(v)\) and \(T(v)\ne0\), the actual fourth equation \(B(v)g_4=m(v)\) earns \(B(v)\ne0\) and the full fourth pivot \(\Delta=g_4-U(v)\ne0\). Thus \(V\) and the \(F_4=ME_2\) first-four read are invertible even when \(g_4=0\).

If \(g_4=0\), then \(m(v)=0\). This rules out \(v=a\) by the fixed-clock guard, so \(w=a\). The true rank-three product relation \(g^2=gU(X)\) follows since \(GE_2\subset F_4\) has clean fourth read and the first three detect \(g,Xg,X^2g\). Thus the actual \(g_5\) is either \(0\) or \(U(w)\). For either value, the two true residuals \(e-gP_e(X), f_{\mathrm d}-gP_f(X)\), with \(e=Lx^3-x^4/4,\ f_{\mathrm d}=L(Xg)\) and first-three fits \(P_e,P_f\), lie in the one-dimensional kernel of the genuine first-three \(F_4\) evaluation. Their actual fourth reads are the old \(e_0(v),f_0(v)\); their actual fifth reads are \(A(v),C(v)\) from the same literal affine fit at \((w,g_5)\). Therefore \(e_0(v)C(v)-f_0(v)A(v)=0\). The eight multiplication norms modulo the full cubic \(m\) exclude this. The leading coefficient of \(m\) is a unit; no actual clean-row defect is inverted.

If \(g_4\ne0,\ g_5=0\), the previous paid quartic and its graph give \(Q(w)=(J-I)m(w)=0\) and \(v\,m(w)=(J-I)(XU)(w)\): they follow from the zero first three reads of \(g-U(X)\), strict chronology through row five, and \(F_4=GE_2\). If \(w=a\), the four \(Q(a)\) units exclude this. If \(v=a\), the four norms of \(a\,m-(J-I)(XU)\) modulo full quartic \(Q\) exclude this without a division by \(m(w)\).

Finally suppose both defects are nonzero. The actual first-five \(E_3\) evaluation has rank five, and all five reads are dirty, just as in the old both-late regular proof. There are three distinct nonzero active terminal Gaussian \(K\)-reads already on the last **three** sites. The signed pooled clean-capacity lemma from the early-census proof, using \(KG,KG^2,KG^3\) and the three distinct dirty first Gaussian sites, gives at least eight clean Gaussian physical sites. There are twelve Gaussian physical sites, so at most one dirty Gaussian site is available after the first five. The sixth and seventh sites are Gaussian, because the only later outsider is at physical twelve.

Let \(f\) be the genuine first-five null column of scalar model \(p_3\). If row six is clean, the actual \(Nf\) read and \(F_4=GE_2\) give \((J-I)p_3(x_6)=0\). If sixth is dirty, seventh is clean. If \(f_6=0\) the same first probe works there; otherwise the six dirty coordinates detect all of \(E_3\), hence \(GE_3=F_5\), and the true \(N^2 f\) gives \((J-I)^2p_3(x_7)=0\). This pays one of the old first- or twice-strict regular \(\Phi\) probes at a Gaussian label. The subsequent exact identity of the old both-late paid proof, \(\Phi p_3=0\Rightarrow Q_e(v,w)=Q_f(v,w)=0\), uses only the first-five actual rows and that probe. The arguments cancel only the nonzero actual \(m(v), B(v), T(w), w-v\) factors and use the checked \(C_*\ne0\) for the respective probe. The characteristic-zero bidegree cap on each is \((5,2)\). With \(v=a\) or \(w=a\), respectively, use the padded \(2/2\) or \(5/5\) Sylvester determinant in the other clock. All eighty are units, including both powers in each Gaussian frame. This does not use the old two-probe continuation or the old second scalar root. No zero-output row is declared clean without proof.

### Actual terminal read dominance for all double-plus-singleton tableaux

If both \(\alpha\) weights are zero, the first three reverse physical rows are active Gaussian as above; any dead fourth Gaussian row deletes by the old affine determinant, and a dead fourth outside was just excluded. Thus the last four are truly active Gaussian. If the \(\alpha\) weights are nonzero, their two opposite weights are active and both original sites are clean by \(qG=0\). The first five already have both outside labels, so only \(\alpha\) may occur in the last four and at most once. A dead third or fourth there would be Gaussian. At a dead third the raw equations force an arithmetic progression also containing at least one of the first two actively reflected Gaussian clocks, hence at least two Gaussian values among the three. Even a possible remaining value outside then belongs to the Gaussian splitting field by the exact linear relation. The first reflected physical clock is \(\gamma\), so the normalized ratio of the second is in the same field. The impossible \(H\) or zero-tap deletion argument gives the actual last three active. At a dead Gaussian fourth use the old Gaussian determinant if all three trailing active clocks are Gaussian, or the 540 audited one-active-outsider affine guards if exactly one is outside. So all last four are again active.

The actual reflected \(V\) there is invertible: use the old literal Gaussian bank, the one-outside first-three/then Gaussian fourth bank, or the true \(B\)-fit and \(\eta T/B\ne0\) fourth pivot after three Gaussian active rows. The last pivot does not require a nonzero reflected fourth defect. Consequently the true \(D_2M=\operatorname{Ann}(E_5)\) is detected on the last four through the invertible reflected \(\widehat M V\). Every active original row is clean by \(qG=0\), so \(KG\in D_2M\) vanishes there and is therefore zero globally. At least three distinct terminal Gaussian labels carry nonzero \(K\); if all four are Gaussian, all four do. Each needs a second clean physical partner by the genuine physical degree-six cardinal, and other positive Gaussian pools have a clean site. Thus there are at least nine clean Gaussian sites if all four terminal clocks are Gaussian, and at least eight otherwise. This is a conditional chronology and clean-rank sharpening, not an exclusion of the remaining \(2+1\) cases.


## Exact checks

From this directory run both checks with assertions enabled:

```sh
python3 sdirk10-five-gauss-width15.py --double-single-outsider-gaussian-endpoints
python3 sdirk10-five-gauss-width15.py --double-single-outsider-dead-fourth
```

The first uses the split prime 1579 and verifies 36/180/36/36/108 nonvanishing checks, with products 1159/1504/382/1105/933. The second uses the split prime 2617; the 56/280/168/320 early tests have products 1312/211/739/9. Its 8/8/80 both-late tests give product triples (1830,755,1734), (1226,2264,1929), (510,1897,2106), and (982,558,1348) by diagonal. These are reductions of proven rational functions in the Gaussian splitting field (and monic multiplication algebras), not tests at approximate real roots. All 27 earlier runner modes preserve stdout and stderr byte for byte and exit successfully.

## A terminal five-clock gate forces a true grade-five clean-pair split

**Reusable result.** Let a real strict fifteen-stage SDIRK tableau have ordinary rooted order at least ten and exactly five nonzero pooled abscissae. Suppose the last five **physical** clocks are Gaussian and at least nine **physical** sites on Gaussian clocks are quadratic-clean (\(g_i=0\)). Then some true \(F_5\) column differs across two clean sites at the **same** Gaussian clock. In particular \(\dim(GE_3)\le5\); if \(\dim(GE_3)=5\), every physical outsider is dirty. The hypotheses do not assume that the last five weights are individually nonzero, and there is no numerical replay.

Use the usual \(L=A/\gamma,\ X=\operatorname{diag}(L\mathbf1),\ g=L(L\mathbf1)-(L\mathbf1)^2/2,\ G=\operatorname{diag}g,\ K=qM,\ M=XL-LX-L^2\), with true rooted stage flags \(E_j,F_j\). Here \(F_j\) is the paid zero-mark space in \(E_j\); the needed widths at fifteen are \(\dim E_5=11,\ \dim F_5=6\), and \(GE_3\subset F_5\) by the rooted product. The five Gaussian pools have positive mass. The pure columns of degree at most four are complementary to \(F_5\) in \(E_5\): the five pure marks through degree four detect their scalar coordinates by the positive Gaussian Gram matrix. This is a statement about stage vectors, not identification of \(F_5\) with vanishing pointwise scalar polynomials.

Let \(C\) be the set of clean Gaussian coordinates, and let \(d\le5\) be the number of numerical labels represented in \(C\). The subspace \(W\) of vectors constant within each clean Gaussian fibre has dimension \(15-|C|+d\le11\). It is \(X\)-invariant, as \(X\) multiplies by the same scalar throughout each of those fibres. If \(F_5\subset W\), then \(E_5\subset W\) because the pure columns also lie in \(W\). At dimension eleven either this is impossible outright or \(E_5=W\). The latter is impossible by the previously verified **terminal-five non-invariance gate**: last five physical Gaussian implies \(XE_5\nsubseteq E_5\), including a dead fifth-last original row. This gate uses the actual reverse primitive, raw derivative and the forty established Gaussian tests, not reverse rooted order and not a forward zero-\(\kappa\) hypothesis. Thus \(F_5\not\subset W\).

Since \(GE_3\) vanishes on all clean sites, it lies in \(W\cap F_5\); hence its dimension is at most five. If the dimension is five, the restriction of \(F_5\) to **all** clean sites has rank at most one, and specifically has a nonzero same-Gaussian-fibre contrast. The pure Gaussian nodal column \(P_{\rm G}(X)\mathbf1\) lies in \(F_5\) because its true five pure marks vanish by the zero-weight outside pools. If a clean outsider existed, its \(P_{\rm G}\)-read would be nonzero. This column would then span the one-dimensional clean restriction, which is impossible because \(P_{\rm G}\) is zero on every Gaussian row. Thus rank five forces all outsiders dirty. Equivalently, under the same hypotheses even one clean outsider forces \(\dim(GE_3)\le4\).

### Consequences in the actual double-plus-singleton chart

Assume exactly three physical outsiders on two numerical labels, and assume all of the first five quadratic defects are nonzero. The established early census places an occurrence of each outsider label among the first five. Since \(qG=0\), the early member of the double clock has zero weight, so its mate also has zero weight by their zero pool; the singleton has zero weight separately. Apply the actual terminal-four theorem: the last four sites are active Gaussian, their reverse \(V\) is invertible, and \(KG=0\). Their four distinct nonzero \(K\)-labels each have a second clean Gaussian site, because the actual degree-six physical cardinals kill every pooled \(K\). The fifth positive Gaussian pool contributes another clean site. Thus \(|C|\ge9\).

In this case \(K\) is zero at **each** outsider, not just pooled there: it vanishes on the early dirty outsider by \(KG=0\), then also on any mate by the vanishing pool, and vanishes on the singleton by its physical cardinal. If a fifth-last physical site were outside, it would therefore be dead with \(K_i=0\). The same original raw equations give zero \(\lambda(1),\lambda(\widehat x),\lambda(\widehat x^2),\lambda(\widehat g)\) using the paid terminal \(\kappa_{\rm rev}\ne0\); actual invertible \(V\) would delete the site. Thus the last five sites are Gaussian, regardless of whether the fifth-last Gaussian is active. All hypotheses of the reusable result hold. No endpoint theorem beyond the active Gaussian last four in this dead-pair branch is required.

If, in addition, the first-five \(E_3\) evaluation has rank five, then \(\dim GE_3\ge5\) because those sites are dirty. Hence it equals five and all outsiders are dirty. The actual first-five kernel of \(E_3\) is then \(\ker(G|_{E_3})\): it contains that kernel and both have the same dimension. Its nonzero vector \(f\) therefore vanishes at *every* dirty site, including any later outside mate at its literal physical position. This also works when all three physical outsiders are already among the first five; no E3 rank-five assertion is made without the stated evaluation guard.

If the actual \(F_4=GE_2\) has been earned as well (e.g. by invertible first-four \(V\) with those four dirty), let \(s\) be the first clean Gaussian site after the first five. No earlier \(f\)-read can be nonzero, because all clean sites are Gaussian and every preceding site is dirty. Thus its strict \(Nf\)-read is zero. Its true scalar model is \((J-I)p_3\) for the scalar model \(p_3\) of \(f\); the difference is in \(F_4\) and vanishes at the clean site. The first existing probe alone pays
\[
                         (J-I)p_3(x_s)=0 .
\]
In particular an intervening outside sixth row does not require a second primitive, an unknown tap calculation, or any new root norm. This is an entrance to old first-probe exclusions, not a claim that every two-label placement meets their hypotheses.

Finally, if exactly two outsiders are among the first five and all five sites are dirty, three Gaussian sites are already dirty among twelve. Thus there are exactly nine clean Gaussian rows. At each of the four terminal labels there is exactly one clean partner, with opposite nonzero \(K\), and the fifth clean Gaussian label is a singleton with \(K=0\). For any \(u\in E_4\), the four genuine reads \(KX^j u=0\) for \(j=0,1,2,3\) isolate the four pair differences by Vandermonde, so all four clean pairs still agree through grade four. For \(u\in E_5\), the three true marks \(j=0,1,2\) make the four weighted pair differences lie on the one-dimensional Vandermonde null line; every nonzero member has all four entries nonzero. The reusable result supplies an actual \(u\in F_5\) with a nonzero pair difference, so the **same** true grade-five defect separates all four pairs. This is an exact first-splitting statement, not literal duplication or a new width exclusion.

The rank argument uses the [terminal no-invariance lemma](SDIRK10-FIVE-GAUSS-ZERO-KAPPA-BINARY-STAR.md#reusable-gate-the-terminal-five-cannot-see-an-x-invariant-e_5), independently of the surrounding opening hypotheses.

## Double-plus-singleton outsiders: both late prefix clocks cannot be all dirty

**Result.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten, with exactly five nonzero pooled Gaussian abscissae and three physical outsiders on two numerical labels, cannot have physical rows 4 and 5 as the only early (first-five) outsiders with all first-five quadratic defects nonzero. Each label occurs in the first five by the prior census; precisely one of these late-prefix clocks has a third outside stage repeating it later. The tableau is excluded in this actual all-dirty placement, whether the later mate repeats the fourth or fifth label and wherever it is. The clean-fourth/fifth cases and the other early placements are not excluded here, and the unrestricted real 15–17 interval does not change.

Use the shared strict normalization \(L=A/\gamma,\ X=\operatorname{diag}(L\mathbf1),\ N=L-I,\ G=\operatorname{diag}(g),\ \mu=J-I\) and the genuine rooted \(E_j,F_j\) flags. The actual first-three Gaussian clocks give the centered progression and the four old Gaussian diagonals. Use \(U,T,m=\mu U,B,\eta\) as in the audited both-late regular proof. Write \(v=x_4,w=x_5\), distinct outsiders, and \(\delta=g_5-U(w)\). The first-four actual fit gives \(B(v)g_4=m(v)\), \(B(v)\ne0\), \(\eta\ne0\), and \(\Delta=g_4-U(v)=\eta T(v)/B(v)\ne0\). Thus \(V=(1,x,x^2,g)\) is invertible on the actual first four and, since those sites are dirty, \(F_4=GE_2\). The five early \(E_3\) reads have rank five as before: the five clocks are distinct, and either \(g\) adds to the pure cubics or its cubic representative has nonzero cubic coefficient by \(V\), in which case \(Xg\) adds the missing rank.

By the new terminal clean-pair result, \(\dim GE_3=5\), every outsider is dirty, and the genuine first-five \(E_3\) kernel vector \(f\) vanishes on **all** dirty sites. Indeed the last five physical clocks are Gaussian and there are exactly nine clean Gaussian sites, as the first five already use three dirty Gaussian sites. In particular the later repeat is the only dirty stage after row five. Let \(s\) be the first clean Gaussian site after the first five and \(t\) the first subsequent clean site on a different numerical label. Both exist by the positive Gaussian pools and \(qG=0\). The true strict \(Nf\) read at \(s\) is zero since all earlier \(f\)-reads vanish. The \(F_4=GE_2\) discrepancy vanishes at the clean \(s\), paying \(\mu p(s)=0\) for the scalar model \(p\) of \(f\).

### The paid line and its one residual guard

Take \(\Phi h=(\mu h)(s)\), \(R_0=\Phi U,\ R_1=\Phi(XU),\ H=\Phi T,\ r=R_1-vR_0,\ a_v=B(v)/\eta,\ b_v=v+U_2 a_v\). The exact first-five paid line of the old regular proof, after the same nonzero rescaling on the true column and its model, is
\[
 f=-rT(X)\mathbf1+\ell_v(X)(g-U(X)\mathbf1),\qquad
 \ell_v(X)=a_vr-(H+a_v R_0)(X-v),\qquad
 p=-rT-\ell_vU .
\]
The paid denominator \(D=(w-v)H+a_v(wR_0-R_1)=-\ell_v(w)\) is nonzero on the real frame by the old stated \(C_*=\eta H+B_0R_0+B_1R_1\ne0\) guard. This is the same genuine rescaling and \(C_*\) check used by the old both-late regular \(Q_e,Q_f\). The real equation \(T(w)r+D\delta=0\) is the actual first paid condition, not a formal interpolation at an unobserved site.

Here \(r\ne0\). For otherwise \(\delta=0\) by \(D\ne0\). In the notation of the previous regular fit,
\[
 A=T(w)Z_e(w)+C_e(w)\delta+a_v\Lambda,\qquad
 C=T(w)Z_f(w)+C_f(w)\delta+b_v\Lambda,\qquad
 \Lambda=B(w)\delta-\eta T(w).
\]
The true fifth fit equations give \(A=C=0\) when \(\delta=0\), since \(m(v)\ne0\) and the right sides both contain \(\delta\). Substitution and \(T(w)\ne0\) yield
\[
 Z_e(w)=B(v),\qquad Z_f(w)=\eta v+U_2 B(v).
\]
There is no division by a fifth defect or by an unguarded initial reading. At the assumed \(r=0\), the actual \(v\) must be \(R_1/R_0\); the twenty new Gaussian \(R_0=m(s)\) units pay this exact denominator. The two true \(Z_e,Z_f\) are affine in characteristic zero: their exact numerators are \(e_0+U C_e,f_0+U C_f\) of degree at most four, divided by the whole monic cubic \(T\). The pure \(e_0=-\mu T\) has degree at most four; \(f_0=\mu(XU-U_2T)\) has degree at most three, and each \(C_e,C_f\) degree at most two. Hence the padded affine Sylvester determinant of these two equations in \(w\) is necessary, even if one leading coefficient specializes away. All twenty determinants at the explicit \(v=R_1/R_0\) are units at the same split prime \(10079\). This excludes \(r=0\) without enumerating the still-unknown other clock.

### The later mate pays the second strict row, not just the first

We now have \(\ell_v(v)=a_vr\ne0\) and \(\ell_v(w)=-D\ne0\). At either actual repeated label, the known relation \(f=0\) therefore fixes its original \(g\)-value uniquely at that label. The later mate has the same pair \((x,g)\) as its corresponding early row. This alone is **not** used as a padded duplicate. Instead, the genuine \(Nf-(\mu p)(X)\mathbf1\) lies in \(F_4=GE_2\). Every such actual error read depends only on \((x,g)\), since \(E_2\) is spanned by \(1,x,x^2,g\). Thus \(Nf\) has the same read at the later mate as at its early copy. The early \(Nf\) is zero by strict chronology on the first-five null. It follows that \(Nf\), and not only \(f\), vanishes at the sole later dirty site.

Now use the old rank-five simple two-read cut literally. The actual \(N((X-sI)f)\) has zero reads at the chosen \(s,t\): every earlier nonzero \(f\)-read before \(t\) is clean at \(s\), and so is killed by \(X-sI\). The true \(N^2 f\) likewise has zero reads at \(s,t\), since earlier dirty \(Nf\)-reads are zero and earlier clean reads at clock \(s\) have \(Nf=\mu p(s)=0\). Both are genuine grade-five columns. The respective actual model errors belong to \(F_5\), whose clean restriction has dimension at most one by \(\dim GE_3=5\). Thus with \(P_2(y)=(\mu^2p)(y)\), \(V_s(y)=(\mu((X-s)p))(y)\), the required determinant is
\[
                     P_2(s)V_s(t)-V_s(s)P_2(t)=0 .
\]
The existing eighty Gaussian simple two-label norms of the old both-late regular proof already rule this out in conjunction with the same paid \(Q_e,Q_f\) resultant. Their scalars involve only \(v\), the actual first-five fit, and the distinct Gaussian \(s,t\). They never use the numerical clock of an intervening dirty stage. The old more involved live intervening-dirty cut is not used. This completes the all-dirty both-late \(2+1\) placement.

## The live doubled outsider cannot occur in physical row thirteen or fourteen

**Result.** Let a real strict fifteen-stage SDIRK tableau have ordinary rooted order at least ten, exactly five nonzero pooled numerical abscissae, and exactly three physical outsiders: a double clock \(\alpha\) and the singleton \(\beta\). The doubled clock cannot occur in physical row 13 or 14. The known actual terminal-four theorem already makes those rows active; the present obstruction removes their active \(\alpha\)-roles, not the active \(\alpha\) role at row 12 or any earlier placement. It does not close the double-plus-singleton chart or change the unrestricted real 15–17 interval.

We use the established \(qG=0\), Gaussian first/last endpoints and early census (both labels in physical rows 2–5). Normalize \(L=A/\gamma,\ N=L-I,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ g=Lx-x^2/2,\ G=\operatorname{diag}g\). Write \(F_j\) for the true paid zero-model spaces; scalar \(J\) is the primitive from zero and \(\mu=J-I\). These are the actual width-fifteen rooted and dual word flags, not a reflected ordinary-order assumption.

### Fix the outside clock from the genuine terminal triple

Suppose \(\alpha\) is at original 13 or 14. Then its other copy is in 2–5 by the early census; the two copies are active (nonzero terminal weight and zero mass for the \(\alpha\)-pool), and each is clean by \(qG=0\). The first three actual reflected rows form a consecutive active block by the verified terminal theorem. Its first reflected physical clock is the Gaussian common diagonal \(\gamma\). Its other Gaussian clock is distinct from \(\gamma\), and the outside reflected value \(1-\alpha\) is in literal reverse slot 2 or 3. The actual first-three word identities give STAR or AP before any \(\kappa\) or \(H\) division. Thus \(1-\alpha\) is one of the finite one-outside affine frames from two genuine Gaussian values. There is no unknown real root extraction.

Write \(c_{\rm out}^{\rm rev}=1-\alpha\) for the actual reflected outside physical clock. In AP it is \((\gamma+r)/2\) in reverse slot 2 or \(2r-\gamma\) in reverse slot 3, where \(r\) is the other Gaussian value. In STAR it is \(4\gamma-r\). Use the 72 reverse roles (two possible outside slots, 20 STAR and 16 AP frames at each slot). The argument for the **forward** cuts is always
\[
                    w=\frac{1-c_{\rm out}^{\rm rev}}{\gamma},
\]
not the reflected outside ratio. The forward one-outside first-three frames for a possible early \(\beta\) are drawn independently at the same \(\gamma\), not assumed to coincide with the reverse roles.

At the split place \(1579\), the Gauss roots \(403,772,790,808,1177\) are simple and distinct; \(1-c\) permutes them faithfully. Each affine frame has integral unit denominators, each chosen \(\gamma\) is a unit and the outside residue stays outside the Gauss list after taking the physical reflection. The code evaluates the forward tests at \((1-c_{\rm out}^{\rm rev})/\gamma\) explicitly.

### Pay the clean early placement without solving a free tap

Let \(w=\alpha/\gamma\) on the original forward tableau. If \(\alpha\) is second, the genuine clean second defect requires \(\kappa(w-1)=0\), \(\kappa(t)=1+2t-t^2\). If \(\alpha\) is third and the actual mutual tap is zero, write \(y=x_2\). The true STAR comparisons give \(w=4-y,\ g_3=g_2\), so clean third requires \(\kappa(y-1)=0\), the same polynomial \(\kappa(w-1)\) since \(\kappa(2-s)=\kappa(s)\). These cases do not assume the second forward clock is Gaussian. For a true AP with \(\alpha\) third, \(u=x_2-1=(w-1)/2\ne0\) and the actual third tap \(t\) gives \(H(u)t=2u(3u-2)\), \(2g_3=1+4u-4u^2+2tu\). Thus a clean third requires the cleared expression
\[
                 H(u)(1+4u-4u^2)+4u^2(3u-2)=0 ,
 \qquad H(u)=-2+u+4u^2-u^3 .
\]
No division by \(H\) is needed.

If \(\alpha\) is fourth or fifth, the first three forward sites are either all Gaussian (both outsiders in physical slots 4,5), or \(\beta\) is at slot 2/3 of a one-outside forward frame with the same \(\gamma\). Use its actual first-three quadratic interpolation \(U\) of \(g\), with \(m=\mu U,\ Q=\mu m,\ R=\mu(XU)\) as polynomials in a formal scalar \(X\), and its actual \(B,\eta,T\) satisfying \(m-BU=\eta T\). The inputs \(\gamma,\kappa,H\) needed to compute each \(U\) are paid by the already tracked Gaussian/one-outside guards; the exact replay retains their unit reductions. In the fourth case \(B(w)g_4=m(w)\) pays \(m(w)=0\) without any inverse of \(B(w)\).

For the fifth case put \(v=x_4\). If the fourth is Gaussian with \(\beta\) in the first three, the existing one-outside fourth gate forces distinct clocks and a nonzero fourth defect, with actual invertible \(V=(1,x,x^2,g)\). If the first three are Gaussian and the fourth outside, the true \(B(v)g_4=m(v)\), \(\eta\ne0\), and \(T(v)\ne0\) give both \(B(v)\ne0\) and the actual fourth pivot \(g_4-U(v)=\eta T(v)/B(v)\ne0\). Thus for an actual dirty fourth the first four dirty sites and their \(V\) give \(F_4=GE_2\). The true grade-two \(u_0=g-U(X)\mathbf1\) has first three zero reads; strictness makes \(N^2u_0\) vanish through the fifth. Its discrepancy \(N^2u_0+Q(X)\mathbf1\in F_4\) is zero at the clean fifth. Hence \(Q(w)=0\), in either head. It uses no free fourth or fifth tap and makes no deflation at a possible coincidence of reduced outsiders.

Only the centered Gaussian head can now have both fourth and fifth clean. Its real fourth outsider \(v\) satisfies \(m(v)=0\). The genuine grade-four profiles
\[
 N^2u_0+Q(X)\mathbf1,\qquad
 N(X-vI)u_0+\bigl(R(X)-v m(X)\bigr)\mathbf1
\]
belong to \(F_4\). Their actual strict parts are zero through row five (the second input \((X-vI)u_0\) is zero through row four). At the first three, fit and subtract \(g\) times a quadratic from each; the first three distinct dirty clocks pay the fit. The resulting profiles are in the one-dimensional kernel of the first-three \(F_4=ME_2\) evaluation (true first three \(M\) block invertible, and three pure Vandermonde reads). Their two clean fourth/fifth read pairs are unchanged by the fits, so their determinant gives
\[
              Q(v)\big(R(w)-v m(w)\big)-R(v)Q(w)=0 .
\]
This uses \(m(v)=0\) and no division by a zero fourth defect, \(Q(w)\), or a read of a clean tap. Its multiplication norm modulo the full cubic \(m(v)\) is the fifth bank. This is the same true first-three rank payment for all 56 centered-head frame roles.

## Reproducing the two additional exclusions

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-both-late-all-dirty
python -B sdirk10-five-gauss-width15.py --double-single-outsider-active-alpha-13-14
```

The first check uses split prime 10079. The four Gaussian-diagonal pairs of products are (2603,828), (7201,6096), (4236,7889), and (2637,2534); the existing 80-case replay handles the final cut. The second uses split prime 1579 and yields counts 72/72/1096/1096/56, products 149/1506/832/566/1546. Both exit with empty stderr, and all 29 predecessor modes preserve stdout, stderr and exit status. The rank argument needs no new arithmetic. None of the three results changes the unrestricted real interval.

## The two outside abscissae cannot first occur at stages four and five

In the three-outside-stage 2+1 pattern, suppose the first five physical stages contain exactly two outside rows, at distinct abscissae, and these are rows four and five. The later copy of the doubled abscissa can occur anywhere after row five. This placement is impossible. The proof separates the four zero/nonzero patterns of the quadratic defects at rows four and five. When both defects are nonzero, use the [all-dirty argument above](#double-plus-singleton-outsiders-both-late-prefix-clocks-cannot-be-all-dirty). The other three patterns are treated below. No claim is made here about a first occurrence before row four.

### Double-plus-singleton outsiders: dirty fourth and clean fifth

**Result.** In real strict width-fifteen SDIRK of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian abscissae, suppose there are exactly three physical outsiders on two numerical labels and precisely two early outsiders, in physical rows 4 and 5. Then \(g_4\ne0,\ g_5=0\) is impossible. The repeated outside clock may be either fourth or fifth, and its later mate may be clean or dirty, active or dead. This uses the earlier genuine terminal and clean-capacity results, the old clean-fifth quartic, and only four new scalar evaluation norms. Together with the separate both-late all-dirty result, every such both-late chart with \(g_4\ne0\) is excluded. Clean-fourth cases, other early positions, and the unrestricted 15–17 interval are not settled here.

Use the shared strict normalization \(L=A/\gamma,\ X=\operatorname{diag}(L\mathbf1),\ N=L-I,\ G=\operatorname{diag}(g),\ \mu=J-I\) and true rooted \(E_j,F_j\). By the early census, the two early outside clocks \(v=x_4,w=x_5\) are different and one has exactly one more physical occurrence after row five. The first three actual Gaussian clocks are the centered progression, with old \(U,T,B,\eta,m=\mu U\). As before the true fourth read \(B(v)g_4=m(v)\) gives \(B(v)\ne0\) and \(\Delta=g_4-U(v)=\eta T(v)/B(v)\ne0\); first-four \(V=(1,x,x^2,g)\) is invertible. All four are dirty, so \(F_4=GE_2\) and the first-four \(E_3\) evaluation has rank four.

The old clean-fifth proof gives the full quartic \(Q(w)=\mu m(w)=0\), the unit payment \(m(w)\ne0\) on that quartic, and the actual graph \(v=R(w)/m(w)\) with \(R=\mu(XU)\). These are from \(N^2(g-U(X)\mathbf1)\) and the true first-grade-four primitive at the clean fifth, and depend only on the first-five actual block. The same nonzero genuine first-five null column \(f\) and scalar model \(p\) are obtained from \(R_f=\Delta T(X)-T(v)(g-U(X)),\ S_f=(X-v)(g-U(X))\) and their actual fifth reads, in the normalization of the old clean-fifth argument. Its coefficient vector in the quartic algebra is the same legal, nonzero rescaling by the paid \(m(w),\Delta\) as in that argument. In particular the old Gaussian tests exclude \(\mu p(z)=0\) and \(\mu^2p(z)=0\) on all five Gaussian labels \(z\).

#### At most one preceding live dirty site for the first clean Gauss

Every active stage is clean by \(qG=0\), and the terminal-four theorem gives genuine active rows, global \(KG=0\), and at least eight clean Gaussian physical sites. If the doubled outside pair is dead, the last four are all Gaussian and this count is at least nine. There are twelve Gaussian physical rows, of which the first three are dirty. Thus there is at most one later dirty Gaussian row, and none if the doubled pair is dead. If the outside mate itself is dirty, both its paired weights must be zero, so it is then the only possible later dirty site.

Let \(s\) be the first clean Gaussian site after the first five. If the mate repeats \(w\) and is clean, it has \(f=0\) because both clean sites at \(w\) have the same \((x,g)\) and the true \(f\) is of the form \(p_3(X)\mathbf1+g\ell(X)\). It also has \(Nf=0\), by a separate genuine payment: \(Nf-\mu p(X)\mathbf1\in F_4=GE_2\) is zero on clean sites, and \(Nf=0\) at the literal clean fifth by the first-five null. Therefore \(\mu p(w)=0\), and that model gives the zero strict read at any later clean mate with the same \(w\), even if its earlier strict inputs are no longer all zero. Do not infer the latter from \(f\)-equality alone.

If instead the mate is clean and repeats \(v\), both outside weights vanish because the fourth is dirty. There are then no later dirty Gaussian sites. Except when that mate is physical sixth, site six is itself the first clean Gaussian. The exceptional clean sixth at \(v\) is treated below.

In every other case the only possibly nonzero earlier \(f\)-read before \(s\) is at one actual later dirty site \(d\). Earlier non-Gaussian clean site reads either belong to the already null first five or are the clean mate at \(w\) just treated, where both \(f\) and \(Nf\) vanish. If no earlier \(f\)-read is nonzero, true strictness gives \((Nf)_s=0\) and hence \(\mu p(x_s)=0\). Otherwise the literal dirty read \(f_d\ne0\) adds a rank to the first-four dirty \(E_3\) evaluation. Thus \(\dim GE_3\ge5\), and \(GE_3\subset F_5\) leaves clean restriction dimension at most one. The actual pure Gaussian hull \(P_{\rm G}(X)\mathbf1\) is in \(F_5\) by its five true zero pooled pure marks; it has a nonzero clean fifth read and vanishes at all Gaussian clocks. Thus \(F_5\) vanishes on the clean Gaussian \(s\). All earlier \(Nf\)-reads are zero: those on the first five by chronology, that on \(d\) because all preceding \(f\)-reads vanish, and any clean outsider mate at \(w\) by the genuine \(F_4\) payment. Therefore \((N^2 f)_s=0\), giving \(\mu^2p(x_s)=0\) by the true degree-five model. The unchanged Gaussian units exclude both alternatives. This proof does not assume that all earlier zero-\(f\) reads would automatically give zero \(Nf\) after the dirty hit.

#### The clean repeated fourth at literal row six

The actual \(f\) vanishes through row five, so \((Nf)_6=0\) regardless of the sixth tap row. Here \(x_6=v\) and \(g_6=0\), so \(F_4=GE_2\) gives \(\mu p(v)=0\). Use the same actual quartic algebra and graph \(v=R(w)/m(w)\); this is an evaluation at the fixed fourth label, not a free sixth-row clock. The polynomial \(\mu p\) has degree at most four in its scalar argument. Its homogeneous evaluation \(m(w)^4 (\mu p)(R(w)/m(w))\) over the old quartic is computed by coefficient Horner evaluation with powers of \(m\), then the multiplication norm. The checked unit of \(m\) is exactly the division guard. The four norms \(1747,353,4417,6708\) at \(10079\) exclude this read, completing the dirty-fourth/clean-fifth placement.

### The clean fourth doubled clock has no dirty fifth singleton continuation

**Result.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian clocks and exactly three physical outsiders (double clock \(\alpha\), singleton \(\beta\)) cannot have \(\alpha\) clean at row 4 and \(\beta\) dirty at row 5. This holds regardless of the weight, defect, or position of the later copy of \(\alpha\). It neither treats clean singleton fourth / dirty double fifth, both outsides clean, nor changes the global real 15–17 interval.

Here is the actual shared scalar statement. Suppose the first three clocks are the genuine centered Gaussian progression, the fourth clock \(v\) is an outside clean clock, the fifth \(w\ne v\) is an outside dirty clock, all clean physical outsiders (if repeated) have clock \(v\), and at each Gaussian label some physical read is clean. Under the same saturated real width-fifteen ordinary rooted hypotheses the chart is impossible. The last clean-availability hypothesis follows in the double-plus-singleton chart from the paid \(qG=0\) and positive Gaussian pools; no terminal-four or terminal-five hypothesis is needed for this continuation. The first-three progression follows in the chart because the first three physical clocks are Gaussian and distinct, as already earned.

Normalize \(L=A/\gamma,\ N=L-I,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g\), and set \(\mu=J-I\). Use the old actual quadratic \(U\) through the three first dirty values and \(m=\mu U,\ B,\eta,T\), with \(m-BU=\eta T\). The actual fourth \(B(v)g_4=m(v)\) with \(g_4=0\) pays \(m(v)=0\). Since \(v\) is outside, \(\eta T(v)\ne0\), hence \(U(v)\ne0\) and \(B(v)\ne0\). The literal first-four \(V=(1,x,x^2,g)\) is invertible. The spaces \(F_4=ME_2\), \(F_5=ME_3\) have dimensions four and six, and the rooted product inclusions \(GE_i\subset F_{i+2}\) and pure stage mark \(XF_4\subset F_5\) are paid.

Let \(u=g-U(X)\mathbf1\). Put \(j=Mu\in F_4\). Its first three reads vanish and its fourth is \(U(v)\ne0\) by the actual triangular \(M\) with diagonal \(-1\). Because \(GE_2\subset F_4\) vanishes on clean rows, it then has rank at most three. The three distinct dirty Gaussian prefix reads detect \(g,Xg,X^2g\), proving equality and the actual identity \(g^2=g\,U(X)\mathbf1\) from \(g^2\in GE_2\). Thus \(u=0\) at all dirty rows. The clean restriction of \(F_4\) is the line generated by \(j\).

Take the true grade-three profile \(f=(X-vI)u\) with scalar model \(p=-(X-v)U\). All its dirty reads are zero; all its clean outside reads are also zero since their clock is \(v\). This last statement uses the same numerical factor at every physical copy, not deletion or equality of their strict taps. Let \(s\) be the first clean Gaussian site. Every earlier \(f\)-read is zero. Hence the actual \(Nf\) read there is zero, while its grade-four model discrepancy has read \(-(\mu p)(s)\). The old first cubic-module comparisons make \(\mu p(s)\ne0\) for every Gaussian choice; therefore the actual clean line has \(j_s\ne0\).

There are four distinct dirty clocks in the first five (three Gaussian and \(w\)). The pure cubics in \(E_3\) separate them, so \(GE_3\) has rank at least four, and the clean restriction of \(F_5\) has dimension at most two. The true Gaussian hull \(P_{\rm G}(X)\mathbf1\in F_5\) by the five paid pooled marks; it is zero on every Gaussian row and nonzero on the clean fourth. Consequently \(P_{\rm G}\) and \(j\) are independent on clean rows by the actual \(s\)-read, and span their \(F_5\) restriction. There is no need for the clean outside support of the hull to have just one physical coordinate.

The genuinely paid \(Xj\in F_5\) restricts on clean rows to \(\lambda j+cP_{\rm G}\). At Gaussian \(s\), this forces \(\lambda=s\), so every clean Gaussian site with numerical value \(t\ne s\) has \(j_t=0\) and hence zero \(F_5\) read. Take the first physical clean Gaussian at a different label \(t\) after \(s\); such a label exists by the five clean Gaussian pools. Before it every read of the genuine grade-four \((X-sI)f\) vanishes: dirty and outside reads vanish already, and earlier clean Gaussian reads have clock \(s\). Its actual strict primitive at \(t\) is zero, and its grade-five discrepancy at \(t\) is zero. This forces \(\mu((X-s)p)(t)=0\), contrary to the old shifted cubic-module comparisons for all distinct Gaussian \(s,t\). This proves the stated shared result and the clean double / dirty singleton case without any new determinant.

### Clean fourth singleton / dirty fifth doubled clock

**Result.** In real strict width-fifteen ordinary order ten with five nonzero Gaussian pools and three physical outsiders on two numerical labels, suppose the two first-five outsider occurrences are a clean singleton \(\beta\) at row 4 and a dirty doubled label \(\alpha\) at row 5. This chart is excluded. The dirty later \(\alpha\) mate is the already audited situation where every clean outsider has the single clock \(v\). The new case is a clean later mate at the other clock \(w\). This does not treat the both-clean chart, mixed early placements, or the unrestricted width.

Use the actual Gaussian centered first-three \(U,T,m=\mu U,B,\eta\), \(m-BU=\eta T\), \(v=x_4,w=x_5\), \(u=g-U(X)\mathbf1,\ j=Mu\), \(f=(X-vI)u\) with scalar model \(p=-(X-v)U\). This is the same actual width-fifteen ordinary rooted flag as in the old clean-fourth proof. Since \(v\) is outside and \(g_4=0\), the true fourth comparison pays \(m(v)=0,\ B(v)U(v)=-\eta T(v)\ne0\). Thus first-four \(V\) is invertible and \(F_4=ME_2\) detects that prefix. The true \(j_4=U(v)\ne0\); \(GE_2\) has rank exactly three (supported away from this clean fourth, and already detecting the first three). Hence \(g^2=gU(X)\mathbf1\), \(u=0\) at every dirty site, and the clean restriction of \(F_4\) is exactly the line through \(j\).

The early fifth is dirty, so \(g_5=U(w)\), and its weight is zero by \(qG=0\). The outside pair has zero pooled weight, so the later mate is also dead, regardless of its defect; the singleton is dead too. The four actual terminal rows are Gaussian, and at least nine Gaussian physical sites are clean by global \(KG=0\) and the signed terminal count. Exactly three Gaussian sites precede the early outsides, all dirty, so all later Gaussian rows are clean. In the new branch the only dirty rows are the first three and the fifth. The first-five \(GE_3\) rank is at least four (pure cubics separate those four dirty clocks), so the clean restriction of \(F_5\) has rank at most two. The genuine pure hull \(P_{\rm G}(X)\mathbf1\in F_5\) with the five paid pure marks is zero on Gaussian sites and nonzero on the clean first outsider.

#### A single genuine grade-four row determines the other outside clock in the old cubic

Put \(e=Lx^3-x^4/4\) and let \(P_e\) be the quadratic fitted to \(e_i/g_i\) at its three genuine first reads. Both \(j\) and \(e-gP_e(X)\mathbf1\) belong to the one-dimensional kernel of the first-three \(F_4\) evaluation; this is the literal \(ME_2\) bank, with invertible first-three \(M\) and three pure Vandermonde reads. The clean fourth read of the latter is \(e_0(v)=-\mu T(v)\), so
\[
 U(v)(e-gP_e(X)\mathbf1)= e_0(v)j.
\]
This relation is not a condition involving the later mate's taps.

The literal fifth strict comparison gives \((Nu)_5=-\eta T(w)\) because \(g_5=U(w)\). Only predecessor four has nonzero \(u=-U(v)\), hence \(N_{54}=-B(v)T(w)/T(v)\). The identity \(M=-I+[X,N]-2N-N^2\) now gives \(j_5=\eta(v+2-w)T(w)\) (the \(u_5\) and \(N^2u_5\) reads are zero). Write \(S=X^3-T\). The true strict read on \(x^3=S(X)\mathbf1+T(X)\mathbf1\) has only the fourth defect contribution \(N_{54}T(v)\) in the \(T\) term. With the existing true two lower moment targets this gives fifth read of \(e-gP_e(X)\mathbf1\) equal to \(T(w)[Z_e(w)-B(v)]\), where \(C_e=S_1+S_2D_1-P_e\) and \(Z_e=(e_0+UC_e)/T\) are the already exact polynomial quotient data. Their affine cap follows from degree at most four before division by the monic cubic. Since \(T(w)\ne0\), the true fifth line equation becomes
\[
 U(v)\,[Z_e(w)-B(v)]=\eta e_0(v)(v+2-w).
\]
Consequently \(D(v)w=R(v)\) with
\[
 D=U(Z_e)_1+\eta e_0,\qquad R=U(B-(Z_e)_0)+\eta e_0(X+2).
\]
The four norms of \(D\) in the full \(m\)-cubic are units at split \(10079\), paying the **only** new graph denominator. No independence of a second \(e/f\) determinant is assumed.

#### Earn a truly visible Gaussian label before making its shift

Let \(s\) be the first clean Gaussian site after row five; every Gaussian site after row five is clean. The clean fourth at \(v\) has \(f=0\); dirty sites have \(u=f=0\). If the clean later \(w\)-mate is not sixth, the actual \(Nf_s\) is zero before encountering it. The old \(\mu p(s)\) units in the \(m\)-cubic then give \(j_s\ne0\) through the genuine clean line of \(F_4\). As usual \(P_{\rm G},j\) are independent on clean rows.

For the mate at sixth, it is a distinct clean outside label \(w\). Here \(Nf\) is zero both at fourth and sixth by the actual first-five null. Put \(I_v=(\mu p)(v), I_w=(\mu p)(w)\). Its true grade-four error restricts to the same line through \(j\), so \(I_v j_6=I_w U(v)\). The exact units of \(I_v\) and of \(P_{\rm G}(v)I_w-P_{\rm G}(w)I_v\) after using the graph \(w=R/D\) show that \(P_{\rm G},j\) are independent on the **two actual clean outside sites**. This fills the at-most-two-dimensional clean restriction of \(F_5\), but by itself does **not** determine any Gaussian visibility. To earn it, take the actual grade-four input \((D(v)X-R(v))f\). It vanishes on all dirty and both clean outside sites (same \(f=0\) on \(v\), and the real clock factor at \(w\)). Its true strict read at \(s\) is zero. The twenty exact scalar \(\mu[(D(v)X-R(v))p](s)\) norms make its grade-five error nonzero there; as \(P_{\rm G}(s)=0\) this gives the required \(j_s\ne0\).

In both cases \(P_{\rm G},j\) span the actual clean \(F_5\) restriction. The paid \(Xj\in F_5\) is then of the form \(\lambda j+cP_{\rm G}\) on clean sites; the earned \(s\)-read gives \(\lambda=s\). It follows that all of \(F_5\) vanishes at clean Gaussian labels \(t\ne s\).

#### Use a true grade-four input with both clean outside reads zero

Let \(t\ne s\) be the first later clean Gaussian label distinct from \(s\), which exists by positive pools. Set the real scalar \(A=(s-v)U(s)U(v)\), the affine polynomial \(\Lambda(Z)=(s-Z)U(s)T(v)+(Z-v)U(v)T(s)\), and use the actual grade-four input
\[
      F=(D(v)X-R(v))\big(A T(X)\mathbf1+\Lambda(X)u\big).
\]
Every preceding read is genuinely zero: at dirty first-three sites \(T=u=0\); at dirty fifth and clean later mate the \(w\)-factor is zero; at clean fourth (\(v\)) and earlier clean Gaussian sites (\(s\)) the equality \(A T(z)-\Lambda(z)U(z)=0\) is exact. There are no other dirty rows or earlier clean labels. No division by a stage value or by \(U(s)\) was made. Hence \((NF)_t=0\) by strict chronology. Its genuine grade-five error is zero at this \(t\), and therefore its scalar model pays
\[
 \mu\big((D(v)X-R(v))(A T-\Lambda U)\big)(t)=0.
\]
The eighty exact norms in the same cubic, for all distinct Gaussian \(s,t\), are units. Thus the branch with a clean later \(w\)-mate is impossible as well. The case with a dirty later \(w\)-mate was already the proof-only clean-outsider-clocks-all-\(v\) statement. This completes this clean-fourth/dirty-fifth role without solving a free tap, using a new root scan, or considering both-clean.

#### Arithmetic controls

The coefficient algebra is the old full cubic \(m(v)\), not a newly guessed root polynomial. For the \(w\)-evaluations in the outside contrast use homogeneous numerators \(D^4 I_w\) and \(D^5 P_{\rm G}(w)\), and multiply the former by \(D\) before crossing with \(P_{\rm G}(v), I_v\). The \(D\)-norm certifies the real denominator factors. The first and final Gaussian evaluations use the already genuine scalar argument factor \(D X-R\), so no other graph inverse enters.

### Both early outsiders clean in the double-plus-singleton chart

**Result.** A real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian abscissae and exactly three physical outsiders on two numerical labels cannot have rows 4 and 5 the two early outsiders on distinct labels with both quadratic defects zero. The later copy of the double clock may be dead or active, dirty or clean, subject to the deductions below. The proof uses the old exact both-clean nine-dimensional bank unchanged. It neither treats other first-five placements nor changes the unrestricted real 15–17 interval.

Write \(v=x_4,w=x_5\), where \(x=L\mathbf1,L=A/\gamma,\ X=\operatorname{diag}x,N=L-I,M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,K=qM\). Let \(\alpha\) be the doubled numerical outsider and \(\beta\) the singleton, so \(v,w\) are their normalized values in one order. Use the known early census, Gaussian endpoints, \(qG=0\), and the separately verified terminal-four theorem (genuinely active and \(KG=0\)). The actual first three original clocks are the distinct centered Gaussian progression, with their true \(U,T,m=\mu U,B,\eta\), where \(\mu=J-I\). Their defects are all nonzero.

#### Literal initial fits and the unchanged nested bank

The old both-clean initial fits are local to the first five and continue to hold. In detail, \(u=g-U(X)\mathbf1\) vanishes on the first three. The actual reads give \(Nu=B(X)g-m(X)\mathbf1\), hence \(m(v)=0\) by fourth cleanliness, and \(B(v)U(v)=-\eta T(v)\ne0\). The actual first-four \(V=(1,x,x^2,g)\) is invertible. Put \(j=Mu\in F_4=ME_2\); its first three reads vanish and its genuine fourth/fifth reads are \(J_v=U(v)\), \(J_w=U(w)-(w-v-2)m(w)\), since the actual \(N^2u\) is zero through row five. The first three dirty reads detect \(g,Xg,X^2g\); the clean fourth \(j_4\ne0\) makes \(\dim GE_2=3\) and makes the clean restriction of \(F_4\) the single line through \(j\). These statements need no later label count.

In particular the old first-three kernel comparison with the true \(e=Lx^3-x^4/4\) gives
\[
 U(v)\bigl[e_0(w)-(B(v)/\eta)m(w)\bigr]-e_0(v)J_w=0,\qquad e_0=-\mu T.
\]
Together with \(m(v)=0\) this is exactly the retained monic cubic-over-cubic bank after the old exact \(w-v\) deflation. The actual distinctness \(v\ne w\) is retained. Use the old genuine nonzero first-five null \(f\in E_3\) with its unit-scaled model \(p\), on exactly this bank. Its reads are zero through row five. Since \(F_3\) in this centered nonzero-\(\kappa\) frame is spanned by \(g,Xg\), at every clean row it reads its pure \(p\). Thus \(p(v)=p(w)=0\), and any **clean** late mate has \(f=0\) as well. Let \(P_{\rm G}\) be the pure Gaussian hull; \(P_{\rm G}(X)\mathbf1\in F_5\) by the five paid zero pooled moments.

For clean restriction notation, the old exterior determinant is
\[
 C_a=P_{\rm G}(v)(w-a)J_w-P_{\rm G}(w)(v-a)J_v;
\]
write \(C_0^{\rm base}=P_{\rm G}(v)J_w-P_{\rm G}(w)J_v\) for the unmarked two-read determinant. Their relevant nonzero norms, the first and twice-strict \(\mu p,\mu^2p\), the outside read \(\mu p(v)\), and the shifted/dense Gaussian determinants are the original norms, on the same degree-nine bank.

#### Signed inventory with a possible repeated late outsider

Each numerical clock has zero pooled \(K\) by its genuine degree-six physical cardinal. The singleton has \(K_\beta=0\), and the two \(K\)'s at \(\alpha\) are opposite. Since \(qG=0\), the two individual \(\alpha\) weights are either both dead or both active clean. If dead, the last four are Gaussian and give at least nine clean Gaussian rows; among the twelve Gaussian physical rows the three early ones are dirty, so exactly those three are dirty Gaussian. Only the later mate can be an additional dirty stage. If the \(\alpha\) weights are active, the mate is clean and the last four give at least eight clean Gaussian rows, so at most one additional dirty Gaussian stage is possible. If there is such a dirty Gaussian and \(\alpha\) is active, the last four cannot all be Gaussian (which would give nine clean Gaussian rows), so the clean mate is in those terminal four. In every case the total number of dirty sites is \(d=3\) or \(d=4\).

The genuine \(j\in F_4\) has zero pooled \(qj\) on every individually weighted numerical label: there are at most six such labels, and the degree-at-most-five active-label cardinals are paid. Thus if the \(\alpha\) weights are active, their opposite signs give the same \(j\) on its two physical clean copies, and hence zero pooled \(Kj\) at \(\alpha\). If its late mate is dirty, \(KG=0\) kills its \(K\), so the zero \(K\)-pool kills the other \(\alpha\) \(K\), again giving zero pooled \(Kj\) at \(\alpha\). The singleton has zero \(Kj\)-pool independently.

The row \(K\operatorname{diag}j\) annihilates \(E_3\) by \(jE_3\subset E_7\), so its four pure marks vanish. At each of the \(k\in\{3,4\}\) Gaussian terminal nonzero-\(K\) labels, two clean sites are needed by the zero \(K\)-pool and \(KG=0\); every other Gaussian label has at least one clean site. There are at most nine clean Gaussian sites. If \(k=4\) there are exactly nine, and the nonterminal fifth group is a clean singleton with \(K=0\). If \(k=3\) there are eight or nine, so at least one of the two nonterminal groups is such a singleton. Consequently, **when the \(\alpha\) \(Kj\)-pool vanishes, all five Gaussian \(Kj\)-pools vanish**, by the four pure marks and Vandermonde on their at-most-four nonzero possible labels. In each minimum terminal pair they then give equal \(j\) by opposite nonzero \(K\); zero pooled \(qj\) and the positive Gaussian mass make both reads zero. The same conclusion holds at every minimum singleton by its positive mass. There can be at most one Gaussian label with any nonzero clean \(j\)-read, using the single possible extra clean Gaussian site.

#### The same three old exits

Let \(s\) be the first clean Gaussian site after the first five. If \(d=4\), first note that the \(\alpha\) \(Kj\)-pool vanishes: a dirty mate kills its \(K\), or the active mate gives the equal-\(j\) comparison. The clean Gaussian groups are all minimal (nine for a dead dirty mate, eight for the active mate and an additional dirty Gaussian). Thus \(j\), and hence \(F_4\), vanish on all clean Gaussian reads. In this branch \(s\le7\): a late dirty outside is the only possible later dirty row when both \(\alpha\) weights are dead, and an active clean outside mate lies in the terminal four if there is an additional dirty Gaussian row. Thus if there is a predecessor between row five and \(s\) it is only the additional dirty row at six. If absent or \(f_6=0\), the true \(Nf_s=0\) forces \(\mu p(s)=0\), contrary to the old first norm. Otherwise the dirty sixth detects \(f\), which vanishes at the three independent early dirty reads, so \(\dim GE_3\ge4\). The independent clean restrictions \(P_{\rm G},j\) (by \(C_0^{\rm base}\ne0\) at the literal early \(v,w\)) then span the clean \(F_5\) image of dimension at most two. Both vanish on clean Gaussian reads. The true strict \(N^2f_s=0\) by the first-five null and \(s=7\), forcing \(\mu^2p(s)=0\), contrary to the old twice-strict norm.

Now \(d=3\), so all dirty sites are exactly the first three. Any clean mate has \(f=0\) as noted, so the genuine \(Nf_s=0\) still holds. The nonzero \(\mu p(s)\) forces \(j_s\ne0\) on the true clean \(F_4\) line. If the \(\alpha\) \(Kj\)-pool is zero, \(s\) must be the only \(j\)-visible Gaussian label by the signed argument above. The two clean restrictions \(P_{\rm G},(X-sI)j\) are independent on the literal early outsiders by \(C_s\ne0\) and vanish at every clean Gaussian. Add \(j\) detected at \(s\); these span the clean \(F_5\) space (dimension at most three because \(GE_3\) detects the first three). At the first later clean Gaussian label \(t\ne s\), all of \(F_5\) has zero read. The true \((X-sI)f\) is zero at all earlier sites (first five null, any later clean mate null, and clean Gaussian label \(s\) killed), so its actual strict primitive gives \(\mu((X-s)p)(t)=0\). The same old shifted norm excludes it.

The remaining case has nonzero \(\alpha\) \(Kj\)-pool, so the \(\alpha\) weights are both dead; the last four are Gaussian. The clean Gauss counts are four exact terminal pairs and one \(K\)-zero singleton. There are just five possible nonzero \(Kj\)-pools (the four terminal labels and \(\alpha\)), and four paid pure marks. Thus all five are nonzero, in particular \(j\) is visible on at least two distinct Gaussian labels. This, not visibility at all five, is what the old dense exit needs: \(P_{\rm G},j,Xj\) are independent on clean rows and fill the actual clean \(F_5\) restriction.

For completeness, the two actual grade-four lifts and their chronology for that exit are unchanged. For a polynomial \(p_*\) of degree at most four, choose a quadratic \(r_*\) from the first-three interpolation of \(p_*(x_i)/U(x_i)\), and write \(p_*=T\ell_*+Ur_*\), \(\deg\ell_*\le1\). The genuine \(T(X)\ell_*(X)\mathbf1-u\,r_*(X)\) reads zero at all dirty sites (exactly the first three) and \(p_*\) at every clean site. Take \(p_1=(X-v)(X-w)(X-s),p_2=Xp_1\) and \(g_i^*=\mu p_i\). Both lifts are zero at all preceding physical sites at each cut \(v,w,s,t\) (with \(t\) the first different clean Gaussian after \(s\)): the extra clean mate has clock **one of \(v,w\)** and is also zero wherever it intervenes. Thus all four actual strict reads are zero, not fitted from hypothetical taps.

The actual grade-five errors have clean reads \(c_iP_{\rm G}+\mathcal L_i(X)j\) with affine \(\mathcal L_i\). The true \(Nf\) reads at \(v,s\) are zero and the clean \(F_4\) line gives \(j_s=J_v\,\mu p(s)/\mu p(v)\), with the old nonzero denominators. Put \(E_i^*=P_{\rm G}(w)g_i^*(v)-P_{\rm G}(v)g_i^*(w)\). The two outsider reads and the \(s\)-read give \(C_s\mathcal L_i(t)=C_t\mathcal L_i(s)+(t-s)E_i^*\), exactly as in the old calculation. At \(t\), after clearing the common nonzero \(C_s j_s \mu p(v)\), the true equations make the two rows
\[
 \left(g_i^*(t),-C_t\,\mu p(v)\,g_i^*(s)+(t-s)J_v\,\mu p(s)\,E_i^*\right),
 \qquad i=1,2 ,
\]
dependent. This is the unchanged dense signed determinant, whose old 80 exact norms exclude the case. No division by \(j_t\), and no assumption that the fifth Gaussian label is \(j\)-visible, enter.

### Reproduction

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-both-late-clean-fifth
python -B sdirk10-five-gauss-width15.py --double-single-outsider-clean-fourth-beta
python -B sdirk10-five-gauss-width15.py --ap-both-late-clean-fourth-dirty-fifth
python -B sdirk10-five-gauss-width15.py --ap-both-late-clean-clean
```

The first two checks share homogeneous evaluation in a quotient polynomial algebra. At the split prime 10079, the first returns the four graph/read product pairs (6289,1747), (1512,353), (315,4417), (3541,6708); the second returns the products (514,807,6527,8241,9991), (8920,643,7017,8607,2706), (1834,7752,4605,5032,6388), (2393,5869,1892,2713,8461). The last two modes verify precisely the existing scalar tests used by the proof-only reductions. All 31 predecessor modes preserve stdout, stderr and exit status. This is written mathematics with exact arithmetic checks, not a full Lean proof.

## If all three outsiders are early, both outside abscissae occur by stage three

In the same five-pool, 2+1 case, assume all three outside stages are among physical rows 1–5. Then both outside numerical abscissae must occur among the first three. The first physical stage is Gaussian, and the first three actual abscissae are distinct. If only one outside label occurs in the first three, then rows four and five are also outside. If the early label is the singleton, those two rows must be the double, excluded below. If the early label is the double, its second occurrence cannot be row four by the [existing repeated-fourth test](SDIRK10-FIVE-GAUSS-CLEAN-SAME-OUTSIDER.md): the actual common fourth equation fixes the same defect, and the literal tap solve duplicates the earlier row. The other order is the second case below. The result does not exclude openings with both outside labels in the first three.

### Early singleton followed by a same-clock double in rows four and five

**Result.** Consider real strict width-fifteen SDIRK of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian abscissae and exactly three physical outsiders, at a double clock \(\alpha\) and the singleton \(\beta\). The literal placement with \(\beta\) in row 2 or 3 and the two copies of \(\alpha\) in rows 4,5 is impossible. This includes STAR and AP, and all actual fourth and fifth defects. It does not exclude other three-early patterns (in particular \(\beta\) at 4 or 5), or change the unrestricted interval 15–17.

Normalize as \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ \mu=J-I\). Use the true saturated rooted flags \(E_j,F_j\) and the existing terminal and clean-pair results. Because all outsiders are early, the authentic last five are Gaussian, the Gaussian endpoint \(\gamma\) is noncentral by the true centered terminal triple, and the paid \(qG=0,KG=0\) terminal pairing gives at least nine clean Gaussian sites. These implications use the actual terminal rows. The forward first-three bank is the existing one-outside STAR/AP atlas (its only outside is \(\beta\)); in particular its three defects are nonzero and the usual first-three normalization and polynomial identities are paid. There are 32 STAR and 24 AP ordered roles after selecting the noncentral Gaussian diagonal and one of slots 2,3.

#### One necessary clock factor for both clean and dirty fourth

Use the shared first-three quadratic defect fit \(U\), the monic clock cubic \(T\), and \(m=\mu U,\ B,\eta\) with \(m-BU=\eta T\). Write \(v=x_4=x_5\) for the common normalized \(\alpha\), and \(c=g_4,a=g_5\) for its two actual defects. This \(v\) is different from all three previous values (including \(\beta/\gamma\)), so \(T(v)\ne0\). The true fourth \(B(v)c=m(v)\) earns \(B(v)\ne0,\ \Delta=c-U(v)=\eta T(v)/B(v)\ne0\). Hence the actual four-tap matrix \(V=(1,x,x^2,g)\) is invertible, and \(a=c\) would duplicate the padded strict fourth row by the same four true targets. Thus \(a-c\ne0\).

Use the existing same-clock formulas with \(e=Lx^3-x^4/4,\ f_{\rm d}=L(Xg)\), \(S_e=X^3-T,\ S_f=XU-U_2T\), fourth pure baselines \(e_0=-\mu T,\ f_0=\mu S_f\), and \(P_e,P_f\) interpolating \(e_i/g_i,f_{{\rm d},i}/g_i\) on the first three. Write \(A_c=(S_e)_1+D_1(S_e)_2,\ B_c=X+(S_f)_1+D_1(S_f)_2\), with \(D_1\) the true cubic-defect coefficient. The real same-clock row differences, divided by \(a-c\), give
\[
 T_e=A_c+B^2/\eta-P_e,\qquad T_f=B_c+XB+U_2B^2/\eta-P_f .
\]
The exact normalized degree-four fits \(e_2,f_2\) have numerator identities
\[
 \eta T e_2=B e_0+m(A_c-P_e),\qquad
 \eta T f_2=B f_0+m(B_c-P_f).
\]
These are the established same-clock moment formulas, with the \(\beta\)-frame in place of the centered frame. The first-four moment solve is the same, including the actual diagonal difference \(v(a-c)\) in \(f_{\rm d}\).

If \(c\ne0\), \(F_4=GE_2\) gives \(cT_e=e_2(a+c-U),\ cT_f=f_2(a+c-U)\) at \(v\). Hence \(C=f_2T_e-e_2T_f\) vanishes at \(v\), and
\[
                    mT_e-\eta e_2T=B e_2 a
\]
at the same literal clock. If \(c=0\), the two true grade-four discrepancies \(e-gP_e,\ f_{\rm d}-gP_f\) belong to the one-dimensional first-three kernel of \(F_4=ME_2\) (the known first-three Vandermonde earns rank three). Their row-four reads are \(e_0(v),f_0(v)\), and their row-five minus row-four differences are \((a-c)T_e(v),(a-c)T_f(v)\). Thus \(e_0T_f-f_0T_e=0\) at \(v\). Since \(m(v)=0\), the exact numerator identities give \(e_0(v)=\eta T(v)e_2(v)/B(v)\) and its \(f_{\rm d}\) counterpart. Therefore **the same \(C(v)=0\)** holds in the clean fourth case; no inversion of \(c\), \(a\), or \(e_2\) is made.

Substituting these numerator identities gives
\[
 \eta T C
 = B\big[f_0 T_e-e_0 T_f + m((B/\eta)T_f-(X+U_2 B/\eta)T_e)\big].
\]
Here \(B\) is nonzero at each of the actual first-three labels by the old frame guards, so it is coprime to \(T\). Thus \(B\) divides \(C\) before reduction and the actual outsider must be a zero of \(C/B\). This division does not discard a physical \(B(v)=0\), which was already impossible.

#### STAR is algebraic, AP uses the same exact quadratic as before

In STAR the normalized first-three clocks are \(1,y,4-y\) with true third mutual tap zero, and \(k=\kappa(y-1)\ne0\), \(\kappa(t)=1+2t-t^2\). The unshifted defect interpolation is \(U=(-X^2+4X-2)/2\), and \(T=(X-1)(X^2-4X+k+2)\). At all three readings the literal predecessor formula gives \(e_i=(x_i-1)+x_i^3-x_i^4/4\) and \(f_{{\rm d},i}=(x_i-1)/2+x_i U(x_i)\). Using the values of \(U\) (one half at 1 and \(k/2\) at the other two) gives
\[
 P_e=\frac{(k+4)X^2-4X+2k}{2k},\quad P_f=\frac{(k+1)X-1}{k},\quad
 B=\frac{(k+4)X-(5k+4)}{3k},\quad \eta=\frac{2}{3k}.
\]
Substitution in the exact numerator identities yields \(e_2=-(2k-1)/2,\ f_2=k/2\). Equivalently these computations use \(U^{-1}\equiv 2+2/k-4U/k\) modulo \(T\), so they do not assume \(y\) or \(4-y\) separately generic. Expanding \(8(f_2T_e-e_2T_f)\) now gives \((X-1)[(k+4)X-(5k+4)]\), i.e.
\[
                         C/B=\tfrac38 k(X-1).
\]
The root \(1\) is the first Gaussian label, not the outsider \(v\). This rules out every possible fourth/fifth defect in STAR with no new residue scan.

For AP, the exact leading-degree identity of the shared repeated-clock proof uses only \(1,1+u,1+2u\), the actual tap \(2u(3u-2)/H(u)\) and the unit \(g_3,\kappa,H\). That rational polynomial identity is valid for all such progressions before reduction (its cleared degree-eight numerator is zero identically), not just for the centered Gaussian progression. Hence \(\deg C\le3\); the 24 AP \(\beta\)-frames with noncentral \(\gamma\) have affine unit-leading \(B\) and full monic-normalized quadratic \(Q=C/B\) at split \(1579\). The exact multiplication norm of \(m\) modulo \(Q\) excludes the clean fourth, and the norm of \(mT_e-\eta e_2T\) excludes a clean fifth by the true actual equation. They make all first-five defects nonzero. There are no lost-degree fibers or scale inversions at an unobserved actual stage value.

The actual grade-three \(f=(X-vI)(U(X)\mathbf1-g)\) is zero through the first five; its scalar model is \(p_3=(X-v)U\). The four distinct prefix clocks and the unequal actual fifth defect at the repeated clock give evaluation rank five in \(E_3\) (pure cubics separate the four labels and \(g\) separates the repeat). Thus this is a genuine nonzero kernel column. Since all outsiders are early, the terminal-five clean-pair theorem applies with its nine clean Gaussian sites. It gives \(\dim GE_3\le5\); the five dirty evaluations give equality and identify the first-five kernel with \(\ker(G|_{E_3})\). Hence \(f\) vanishes on every dirty row, not just on the first five. At the first clean Gaussian after these five there are no preceding nonzero reads of \(f\): every outsider was early and every earlier Gaussian is dirty. The true strict \(Nf\) is zero there; \(F_4=GE_2\) makes its actual model discrepancy zero as well, forcing \((\mu p_3)(s)=0\). The 120 Gaussian first-norm comparisons in the same 24 quadratic algebras exclude it. No second-stage or hidden later-tap condition is imposed.

### Early doubled outsider repeated at fifth, with singleton fourth

**Result.** In real strict fifteen-stage ordinary order-ten SDIRK with exactly five nonzero pooled Gaussian abscissae and three physical outsiders at two numerical labels, the following literal placement is impossible: a copy of the doubled clock \(\alpha\) at row 2 or 3, the singleton \(\beta\) at row 4, and the other \(\alpha\) at row 5. This includes STAR/AP and all actual fourth/fifth defect patterns. It does not exclude an opening with **both** outsiders in the first three, or alter the unrestricted interval 15–17.

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ \mu=J-I\). Use the established genuine width-fifteen flags, the five-pool \(2+1\) results \(qG=0,\ KG=0\) and the active terminal-four theorem. All outside occurrences are in the first five, so the literal last five are Gaussian. In particular \(\gamma\) is Gaussian and noncentral by the actual centered reverse first-three triple. The actual first-three forward clocks contain only one outside clock, the first \(\alpha\), with the other two Gaussian. The paid STAR or AP equations make this one of the known finite one-outside frames after their exact denominator guards. For noncentral \(\gamma\), the atlas has 16 STAR and 12 AP frames at each of slots 2,3. Their first three true \(g\)'s, and the corresponding \(\kappa\) and AP \(H\) guards, are nonzero.

#### One repeated-fifth polynomial for either fourth defect

Use the old first-three defect interpolation \(U\), clock cubic \(T\), and \(m=\mu U,\ B,\eta\) with \(m-BU=\eta T\). Put \(v=x_4=\beta/\gamma,\ w=x_5=\alpha/\gamma\). We have \(T(w)=0\) **literally** because the fifth repeats an actual first-three label, while \(T(v)\ne0\) and \(v\ne w\). The fourth comparison \(B(v)c=m(v)\) for \(c=g_4\) gives \(B(v)\ne0,\ \Delta=c-U(v)=\eta T(v)/B(v)\ne0\). Hence \(V=(1,x,x^2,g)\) is invertible on the first four, also when \(c=0\). Set \(a=g_5,\ \delta=a-U(w)\). If \(\delta=0\) the fifth repeats the earlier actual clock and defect; the true four strict moment targets through \(V\) would give the identical padded strict row. So \(\delta\ne0\).

Let \(e=Lx^3-x^4/4,\ f_{\rm d}=L(Xg)\), \(P_e,P_f\) their old quadratic first-three fits after division by the three nonzero defects, and \(e_0=-\mu T,\ f_0=\mu(XU-U_2T)\). Use the genuine first-three \(C_e,C_f\) and \(e_2,f_2\) fits of the existing paid model, so the exact numerator identities are
\[
 \eta T e_2=B e_0+m C_e,\qquad
 \eta T f_2=B f_0+m C_f .
\]
In particular \(e_2,f_2\) have true degree at most two (degree-at-most-five numerators divided by the whole monic cubic), not just residue degree. Define
\[
 b_v=B(v)/\eta,\qquad d_v=v+U_2b_v,\qquad
 E(v)=C_e(w)+b_v B(w),\quad F(v)=C_f(w)+d_v B(w).
\]
The actual residuals \(e-gP_e(X)\mathbf1,\ f_{\rm d}-gP_f(X)\mathbf1\) have fifth reads \(\delta E(v),\delta F(v)\). To see the two clock corrections directly, the old fifth comparison against the first-three \(U\) has strict fourth-tap contribution \(\lambda=N_{54}\Delta=B(w)a-m(w)=B(w)\delta\). In the true interpolation of \(X^3\), the remainder \(T\) then gives the tap correction \(\lambda T(v)/\Delta=b_v\lambda\); for \(Xg\) the two remainders give \((v+U_2 b_v)\lambda\). The remaining pure terms plus \(U(w)C_e(w),U(w)C_f(w)\) vanish at the old clock since the corresponding exact quotients are multiples of \(T(w)\). This is the old repeated-fifth identity, retaining the genuine diagonal terms and not fitting a stage after row five.

If \(c\ne0\), \(F_4=GE_2\) gives the same residuals at stage five as \(a\delta e_2(v)/c,\ a\delta f_2(v)/c\); hence \(cE=a e_2,\ cF=a f_2\) and the necessary equation is
\[
                         P(v)= f_2(v)E(v)-e_2(v)F(v)=0 .
\]
If \(c=0\), the two true residuals lie in the same one-dimensional \(F_4=ME_2\) kernel on the first three actual reads (the first-three \(M\) block and pure Vandermonde give rank three). Their fourth reads are \(e_0(v),f_0(v)\); with the fifth reads just obtained and \(\delta\ne0\) the same determinant gives \(e_0F-f_0E=0\). At \(m(v)=0\), the exact numerator identities make \(e_0,f_0\) proportional to \(e_2,f_2\) by the same nonzero factor \(\eta T(v)/B(v)\). This gives exactly the **same** necessary \(P(v)=0\) without dividing by \(c\), \(a\), or a residual. The declared degree cap of \(P\) is three.

#### Clean fourth, clean fifth, then a simple first paid row

If \(c=0\) the two requirements \(P(v)=m(v)=0\) are excluded by the 56 norms modulo full cubic \(m\). If \(c\ne0\) and \(a=0\), the first four are dirty and \(F_4=GE_2\). The genuine grade-two \(g-U(X)\mathbf1\) has its first three reads zero, so its double strict primitive vanishes through the fifth. Subtracting its true model makes the grade-four discrepancy vanish at the clean fifth and pays \((\mu m)(w)=0\). The 56 actual old-label scalar evaluations exclude it.

It remains that the first five are dirty. The four distinct prefix clocks and the unequal defects at the repeat give rank five of the actual \(E_3\) evaluations. Put \(b_v=B(v)/\eta\) as above and form the true column
\[
 f=(w-v)T(X)\mathbf1+b_v(X-wI)(g-U(X)\mathbf1),
       \qquad p=(w-v)T-b_v(X-w)U .
\]
It is zero through row five: at the first three from their fits, at the fourth from \(b_v\Delta=T(v)\), and at the fifth from the literal old clock. Its scalar model is nonzero (at either of the other first-three labels \(x_i\ne w\), its value is \(-b_v(x_i-w)U(x_i)\ne0\)). Thus it is a genuine first-five kernel column. The last-five clean-pair split, paid by the Gaussian terminal block and at least nine clean Gauss sites, gives \(\dim GE_3\le5\). The five dirty rows now force equality and identify the first-five kernel with \(\ker(G|_{E_3})\). Hence \(f\) vanishes at every dirty site. All outsiders were early, and at the first clean Gaussian site \(s\) all earlier reads of \(f\) vanish. The true first strict read and its discrepancy in \(F_4=GE_2\) pay \(\mu p(s)=0\).

Writing \(H=(\mu T)(s),R_0=(\mu U)(s),R_1=(\mu(XU))(s)\), that last constraint is the actual affine-in-\(v\) equation
\[
        D(v)=(w-v)H+b_v(w R_0-R_1)=0.
\]
Together with \(P(v)=0\) it is ruled out by the 280 already-shaped repeated-fifth padded \((1,3)\) determinants. No leading-degree claim beyond the characteristic-zero caps is required; these padded determinants retain every finite common root even when one leading coefficient specializes away. There is no need to solve for \(v\) when the affine slope vanishes. All reductions are of exact known first-three coefficients at one simple split place, not of a hypothetical \(v\) or actual stage defect.

In the sibling pattern with the same early \(\alpha\) repeated at row 4 and \(\beta\) fifth, the old literal repeated-fourth gate \(B(\alpha/\gamma)\ne0\) fixes the same defect and gives an actual duplicate before row five. Together with the separately checked \(\beta\)-early double 4/5 result, this leaves only openings with both outside labels in the first three when all three outside sites lie among the first five. No claim is made about that remaining repeat pattern.

### Exact reproduction

These checks factor the existing repeated-clock quadratic and repeated-fifth polynomial into shared helpers rather than repeating them.

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-beta-early-alpha-repeat
python -B sdirk10-five-gauss-width15.py --double-single-outsider-alpha-early-repeat-fifth
```

At the split prime 1579 the respective check counts are 24/24/120 and 56/56/280, with products (174,415,85) and (370,143,1534). All 33 earlier modes preserve stdout, stderr and exit status. These are exact scalar checks for the written proof, not a Lean certificate.

## Exactly two early outsiders: transfer of all nonzero-kappa prefixes

**Scope.** In real strict width-fifteen SDIRK of ordinary rooted order at least ten with five nonzero Gaussian pools and exactly three physical outsiders on two numerical labels, suppose exactly two physical outsiders are among rows 1–5. The early census and endpoint results put one occurrence of each extra numerical label in rows 2–5. This subsection excludes every such case with nonzero first-three \(\kappa\), using the [both-late exclusion above](#the-two-outside-abscissae-cannot-first-occur-at-stages-four-and-five) for slots \(\{4,5\}\). The remaining placements use only the previously certified scalar banks and one proof-only lost-degree repair. Zero \(\kappa\), three early physical outsiders, other clock inventories, and the unrestricted order-ten interval are not addressed.

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g\), and let \(\mu=J-I\). These are the true width-fifteen rooted flags \(E_j,F_j\), not a reflected ordinary-order hypothesis. The endpoint theorem gives Gaussian \(\gamma\). Denote a literal fourth/fifth abscissa in normalized units by \(v,w\), when used.

### The shared scalar entrance needs only the first clean Gaussian

The old regular prefix proofs proceed from an invertible actual first-four \(V=(1,x,x^2,g)\), five nonzero early quadratic defects, and actual first-five \(E_3\) evaluation rank five, to a null column \(f=p(X)\mathbf1+g\ell(X)\) whose scalar model must satisfy \((\mu^r p)(s)=0\) at a Gaussian label, for \(r=1\) or \(2\). With a later extra physical copy one cannot assume both sixth and seventh clocks are Gaussian.

Use instead the clean-pair grade-five split. Under those paid local hypotheses both extra-label weights are dead: the early doubled member is dirty so its weight, and hence its mate's weight, vanish, and the singleton's own weight is zero. The actual four terminal rows are Gaussian and active with \(KG=0\). Moreover \(K\) is individually zero at every outsider by the early dirty reads and the true zero \(K\)-pools. A dead outsider at fifth-last would therefore delete by the true terminal four raw moments. The resulting last-five physical Gaussian gate and at least nine clean Gaussian sites give \(\dim GE_3=5\) and make the first-five \(E_3\) null vanish on **each** dirty site. Every outsider is dirty, including the later mate. At the first later clean Gaussian site \(s\), all earlier \(f\)-reads vanish, so the actual strict \(Nf\)-read is zero. Since \(F_4=GE_2\) here, it gives \(\mu p(s)=0\). This is the old paid scalar entrance with \(r=1\), with no stipulation on physical rows 6/7 and no division by \(g\) at a clean stage. Positive Gaussian pools and \(qG=0\) ensure such an \(s\) exists.

### Local regular hypotheses, by physical placement

* **Mixed slots** (one outsider in 2/3 and one in 4/5). The earlier distinct-mixed AP proof's zero-fourth cubics, clean-fifth fixed/variable quartic or affine fits, and no-repeat actual fourth solve use just the literal first-five block. The same is true in the distinct-mixed STAR proof: the clean-fourth one-line fit, the fixed relation \(3v-2w-1=0\) or the exact zero-fourth-tap relation, and their retained module graph units earn all five nonzero defects, including the regular fifth. Neither calculation needs the later inventory to establish its exact local degree, nonzero leading factors, or the complete padded duplicate when a repeated **Gaussian** site matches. Their actual first-four \(V\) and first-five \(E_3\) rank-five guards are therefore unchanged. Apply the shared first-\(\mu\) entrance above and then their exact signed module norms or paid Sylvester determinants. The former use the same retained actual graph and the latter the same actual coefficients; no new root or tap is selected.
* **Both slots 2 and 3, STAR.** Literal \(L_{32}=0,\ \kappa\ne0\) gives \(x_2+x_3=4,\ g_2=g_3=\kappa/2\). Here \(v,w\) are independently Gaussian because precisely two first-five sites are outside. The old genuine fifth factor \((3v-2w-1)\Lambda=0\), the Gaussian nonzero factor guard, and \(\Lambda=0\) give the same exact graph fixing \(\kappa\) and both later defects, distinct new Gaussian clocks, full \(V\), and all-dirty first-five rank five. These are local first-five facts. Use the shared \(\mu\) entrance and its old first norms.
* **Both slots 2 and 3, AP with \(\eta\ne0\).** The first two normalized outside clocks are \(1+u,1+2u\); both \(v,w\) are Gaussian. The old clean-third and clean-fourth cubic modules, and the clean-fifth full-\(V\) guard, are true fits on the first five only. If \(v\ne1\), then \(T(v)\ne0\) and the true \(m(v)-B(v)U(v)=\eta T(v)\), \(B(v)g_4=m(v)\) pay the actual fourth pivot. If \(v=1\), the fourth cannot have the old first defect (the literal strict solve would duplicate); hence \(V\) is again full, and the old conditional clean-fifth guard applies. The regular fresh \(v,w\ne1,v\ne w\) case and three repeated cases \(v\ne1,w=1;\ v=w\ne1;\ v=1,w\ne1\) then use the same rank-five prefix as originally and their exact first-\(\mu\) scalar exit. In the remaining double-\(1\) case \(v=w=1\), the old two genuine grade-four fits exclude both repeated dirty reads directly: no rank-five assumption, no first-\(\mu\) probe, and no division by \(B(1)=m(1)=0\) is used.
* **Both slots 4 and 5.** The first three physical clocks are Gaussian and form the genuine centered progression; a distinct Gaussian triple cannot be a STAR. This placement is precisely the separately verified complete both-late group: all dirty, dirty fourth/clean fifth, either assignment of labels with clean fourth/dirty fifth, and both clean. It is not inferred from either of the mixed or both-early scalar banks.

### AP in slots 2 and 3, \(\eta=0\): repair the formerly singleton-based branch

The actual AP coefficient formula \(\eta=-u^3(u-2)(u-1)^2/(3\kappa H^2)\) with paid nonzero \(u,\kappa,H\) leaves \(u=1,2\).

At \(u=2\), the old genuinely local constant-prefix and clean/dirty fourth-fifth argument uses only that \(v,w\) are Gaussian, not that the earlier outside clocks \(3,5\) may never recur after row five. The actual constant-prefix comparison (with the no-\(7\) Gaussian guard) forces the first change to be at fourth with \(v=1,c\ne1/2\), and its true grade-four and repeated-read checks leave the same all-dirty first-five null model \(P_w=(29w-95)(X-1)-(w-7)T(X)\). The old full first-four \(V\) and rank-five first-five \(E_3\) read follow in this surviving branch. The shared first-\(\mu\) entrance and the old \(P_w\) first units close it. In particular the clean-fourth alternative in that package is excluded locally before this entrance, not by assuming an all-dirty rank in advance.

At \(u=1\) the old proof relied on the absence of any later normalized clock \(2\). Here it might recur, but the contradiction is already at row four. The true first-three rows have clocks \(1,2,3\) and all strict entries equal to \(1\) on their own predecessors: \(N_{21}=1,\ N_{32}=2u(3u-2)/H=1,\ N_{31}=1\). The true \(U=X/2,\ B=(X-2)/2,\ m=BU\) give \(Nf=B(X)f\) for the actual \(f=g-x/2\). This \(f\) vanishes on the first three and is not identically zero (otherwise \(E_2=\operatorname{span}(\mathbf1,x,x^2,g)\) would have dimension at most three). Its first nonzero read requires clock \(2\) by strictness. The fourth is Gaussian, so it differs from clock \(2\) and \(f\) vanishes there too.

Put \(j=Mf\in F_4\); its first nonzero read at that same site is minus the first nonzero \(f\), from the triangular \(-1\) diagonal. The true \(g,Xg,X^2g\) detect the first three distinct dirty rows, so \(F_4=\operatorname{span}(g,Xg,X^2g,j)\). The actual primitive error \(e=Lx^3-x^4/4\) has \((e/g)(X)=X^2+X/2\) on those three summation rows, hence \(e=(X^2+X/2)g+\sigma j\) for a scalar \(\sigma\). Through the literal fourth row \(g=x/2,j=0\). The genuine formulas \(Lx=x^2/2+g\), \(Lx^2=x^3/3+(X+1/3)g\) (here \(D_1=X+1/3\)), and this actual \(e\) show that \(L(1,x,x^2,x^3)\) there are exactly the four polynomial sums \(\sum_{j=1}^x (1,j,j^2,j^3)\), extended in the scalar argument. Applying \(L-I\) at the fourth to \(T=(X-1)(X-2)(X-3)\), its actual strict read is zero since all predecessor clocks are its roots. Those same exact sums give
\[
 0=\sum_{j=1}^{v-1}T(j)=\tfrac14(v-1)(v-2)(v-3)(v-4),
\]
where the displayed equality of polynomials follows by telescoping the consecutive values. The Gaussian \(v\) is neither outside value \(2,3\). If \(v=1\), its actual first three strict pure reads vanish, so the literal Vandermonde solve copies row one, contradicting the unconditional width-fifteen floor. If \(v=4\), \(4\gamma\) would be a Gaussian node. The exact old Gauss boxes \((.046,.047),(.230,.231)\), midpoint \(1/2\), and their reflected boxes exclude that: their first two quadruples are in \((.184,.188),(.920,.924)\), and the other quadruples exceed \(1\). Thus no new exact runner is needed for the repaired \(u=1\) branch.

This proof uses the existing [mixed AP](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-AP.md), [mixed STAR](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-MIXED-STAR.md), [both-early STAR](SDIRK10-FIVE-GAUSS-TWO-DISTINCT-STAR.md), and regular AP inputs. It invokes their previously checked first-primitive or local identities; no new arithmetic or Lean certification is needed.
