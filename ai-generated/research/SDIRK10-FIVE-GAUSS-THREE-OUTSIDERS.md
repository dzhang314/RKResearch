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
