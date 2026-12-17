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

## The zero-kappa case reduces to a late zero-weight repeat

Continue with real strict order-ten SDIRK at width fifteen, exactly five nonzero Gaussian weight pools, and exactly three physical outside stages at two abscissae. Let \(\alpha\) be the repeated outside abscissa and \(\beta\) the singleton. Suppose the first-three parameter \(\kappa\) is zero. Then a candidate must have exactly two outside stages among the first five and both weights at \(\alpha\) must be zero. The first three stages already contain both outside abscissae. The proof first constrains a repeated label with nonzero individual weights, then excludes that case and separately excludes all three outside stages being early.

### A live doubled outsider with nonzero cubic read must be fourth from the end

**Result.** In a real strict width-fifteen SDIRK tableau of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian clocks and exactly three physical outsiders on two labels, let \(\alpha\) be the doubled label. Suppose its two individual weights are nonzero, and its true \(h=Lg\) read is nonzero at either copy. Then the second physical occurrence of \(\alpha\) must be row 12, and there are at least ten quadratic-clean Gaussian physical sites. In particular there are at most two dirty Gaussian physical sites. In the actual \(\kappa=0\) first-three chart, both outside clocks occur in the first three and have nonzero \(h\), so this conditional applies to every live pair. The result does not infer activity from a numerical pool, does not treat both \(\alpha\) weights zero, and does not exclude row 12 itself or change the real unrestricted 15–17 interval.

Use \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ h=Lg,\ K=qM,\ M=XL-LX-L^2\). Here \(h\) is a genuine grade-three zero-model column. The published \(2+1\) results give \(qG=0\), Gaussian endpoints, both outside labels in the first five, the true active terminal four, and \(KG=0\). In particular at least three of the four terminal labels are distinct Gaussian labels with nonzero \(K\); if all four are Gaussian, all four have nonzero \(K\). The stage-one defect \(g_1=1/2\) is at a Gaussian site, so at most eleven of the twelve physical Gaussian sites are clean.

#### Two signed moments with a possible live outside label

The degree-six physical cardinals give zero pooled \(K\) at all seven numerical labels. At \(\alpha\) its two individual \(K\)'s are opposite (not assumed nonzero yet); at the singleton outside label \(K_\beta=0\).

The actual row \(q\operatorname{diag}h\) annihilates \(E_6\) by the grade-three product and total grade nine. Similarly \(K,KX\in\operatorname{Ann}(E_6)\), since \(K\) annihilates \(E_7\). They are independent by the distinct nonzero terminal \(K\)'s, and \(\dim\operatorname{Ann}(E_6)=2\). Thus \(q\operatorname{diag}h=K\ell(X)\) for an affine \(\ell\). It is not the zero polynomial by the stipulated live \(\alpha\) read with \(h\ne0\).

The two live \(\alpha\) weights are opposite because their numerical pool is zero. On the actual active numerical labels there are at most six labels, so the degree-at-most-five active-label cardinals multiplied by this true grade-three \(h\) give zero pooled \(qh\) at each. At \(\alpha\) this gives **equal actual \(h\)** on its two physical sites. In particular its pooled \(Kh\) vanishes, using the opposite actual \(K\)'s; the singleton also has zero \(Kh\)-pool. The genuine row \(K\operatorname{diag}h\) annihilates \(E_4\) by the same product into \(E_7\), and now has at most five possibly nonzero numerical pools, all Gaussian. The pure marks of degrees zero through four give zero pooled \(Kh\) on each by Vandermonde. Multiplying this pooled identity by the common value \(\ell(x)\) at a label gives zero pooled \(qh^2\), using the same actual affine row relation. This also gives the already obtained zero first moment \(qh\); no third \(h\)-power of a cancelling outside pool is used.

At a Gaussian label with at most two active sites, these two signed output moments force all active \(h\)-reads to be zero. For two sites with nonzero weights \(b_1,b_2\), subtraction gives \(b_1 h_1(h_1-h_2)=0\). The other first moment then makes both defects zero if one is zero; if equal, a nonzero common value is impossible because \(b_1+b_2\) is the positive Gaussian mass. One active site is immediate. Consequently a Gaussian label with a nonzero active \(h\) costs at least three individually active clean sites; cleanliness follows from \(qG=0\), regardless of the individual weight signs.

#### Capacity and the literal terminal role

At a Gaussian terminal label with \(K_i\ne0\), its terminal \(h_i\ne0\) unless that label is a root of the nonzero affine \(\ell\), since its weight is active. There is at most one such exceptional label. Even the exceptional terminal label costs two **clean** Gaussian sites by its nonzero \(K\), the zero pooled \(K\) and \(KG=0\). Other Gaussian labels always cost at least one clean site by their positive output pools.

If all four terminal labels were Gaussian, at least three would require three clean active sites, the fourth would require at least two clean sites, and the fifth would provide another, totaling at least \(9+2+1=12\). This contradicts the at most eleven clean Gaussian sites. Hence one terminal row is \(\alpha\), the only outside label that can occur there. Then at least two of the three nonzero-\(K\) Gaussian terminal labels require three active clean sites each; the third requires two clean sites and the other two positive pools one each, totaling at least \(6+2+2=10\). If all three terminal Gaussian \(h\)-reads are nonzero there are at least eleven clean sites. In the equality case of ten there are precisely two nonzero active-\(h\) terminal Gaussian labels, and the clean physical group sizes are \(3,3,2,1,1\); this statement says nothing about the sign or activity of the extra partner at the zero-\(h\) terminal label.

The terminal outside row is not row 15 by the Gaussian endpoint theorem, and not 13 or 14 by the verified active reverse-triple exclusion. Thus it is row 12. In particular both physical copies of such a live pair cannot be early.

#### Genuine application to zero-kappa first three

If the actual first-three \(\kappa=0\), the audited all-Gaussian and one-outside first-three guards rule out having zero or one outsider there: the known Gaussian \(\gamma\), distinct first three, and actual STAR/AP relations put these frames in the same old nonzero-\(\kappa\) unit tests. Consequently the first three are \(1,y,z\), with the two outside labels both present in slots 2,3. Put \(u=y-1\); then \(u^2=2u+1\). The genuine first-three identity \((X-I)g=0\) gives \(g_2=g_3=0\), so \(h_2=u/2\ne0\) from the literal second tap.

In STAR the true third tap into the second site is zero and \(z=4-y\), giving \(h_3=(2-u)/2\ne0\). In AP its true third tap is \(N_{32}=3u/2-1\), and \(N_{31}=2u-N_{32}\), so \(h_3=(u+2)/4\ne0\). These are actual original forward reads, independent of weights and of later repeated sites. Both possible early \(\alpha\) placements therefore satisfy the conditional live-pair hypothesis above. If the pair is dead, this argument does not assert that its two \(h\)-reads agree or that its two \(K\)'s vanish; that case must be treated separately.

**Evidence.** This is proof-only, using the already verified `SDIRK10-FIVE-GAUSS-THREE-OUTSIDERS.md`, original width-fifteen early \(\kappa\) tests, and the actual zero-\(\kappa\) STAR/AP initial identities. No source change, new arithmetic, Lean claim, or exclusion of the remaining live row-12 case.

### Zero-kappa double-plus-singleton: no live doubled outside pair

**Result.** Consider a real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with five nonzero Gaussian pools and three physical outsiders on two numerical labels. In the actual \(\kappa=0\) first-three chart, the double outside clock \(\alpha\) cannot carry nonzero individual weights on its two copies. This proves the live-pair exclusion for either literal first-three STAR or AP. There is no claim for a dead pair, arbitrary outsider counts, width sixteen, or unrestricted real order-ten width.

The already verified live-\(h\) lemma has paid the following entry: the two distinct outside labels are literally in rows 2,3; their true \(h=Lg\) reads are nonzero; the live double \(\alpha\) has its mate at row 12; the first three reflected physical clocks form the centered Gaussian progression, and the fourth reflected clock is \(1-\alpha\). The actual last four are active with invertible reverse \(V\) and \(KG=0\); \(qG=0\) globally. There are at least ten clean Gaussian sites. The equal \(h\)-read on the live outside pair and the zero Gaussian pooled \(qh,qh^2,Kh\) are the true signed statements of that lemma. Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ M=XL-LX-L^2,\ Y=\gamma^{-1}I-X,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ K=qM,\ \mu=J-I\). Hats are reads on the literal trailing active rows only. The paid \(\kappa=0\) identity \((X-I)g=0\) puts every dirty site on Gaussian clock \(1\) in normalized units. There are \(n_d=1\) or \(2\) dirty sites, including original row one with \(g_1=h_1=1/2\). There are exactly \(12-n_d\) clean Gaussian sites.

#### A reverse degree-four test, allowing the actual live outsider at fourth

In this entry, \(E_5\) cannot be \(X\)-invariant. Suppose otherwise. Its annihilator is \(X\)-invariant, so the nonzero individual label restrictions of \(K\) belong to the annihilator by pure cardinal interpolation. There are four already paid different nonzero \(K\)-labels on the terminal four: the three genuine centered Gaussian reads, and the live \(\alpha\)-read, nonzero since \(q\operatorname{diag}h=K\ell(X)\) and the active \(h_\alpha\ne0\). The annihilator dimension is four, so these restrictions span it and \(K\) has no other nonzero label. Just as in the older Gaussian-only reverse-fifth gate, the genuine left primitive
\[
             e^\sharp=qY^3L-\tfrac14qY^4
\]
belongs to \(\operatorname{Ann}(E_5)\) by the true adjoint grade-nine pairing. It must therefore be \(K\) multiplied by a scalar function of its label. On a consecutive active reverse block this says \(\widehat e_i=b_i^{-1}e^\sharp_i\) is proportional by label to \(\widehat g_i=-K_i/(2b_i)\). Only the original fifth-last site is at issue now; its physical clock is Gaussian by the actual outsider inventory.

The first four reflected rows have the genuine invertible \(V=(1,\widehat x,\widehat x^2,\widehat g)\). Their first three normalized clocks are the old centered Gaussian progression, and the fourth has normalized \(\widehat v=\gamma^{-1}-\alpha/\gamma\), where \(\alpha/\gamma\) is one of \(2\pm\sqrt2,3\pm2\sqrt2\) from the true \(\kappa=0\) STAR/AP formulas. In the exact replay use both square roots \(707,-707\) at the split prime \(2617\); they exhaust the actual specializations in the Gaussian compositum. The actual fourth centered \(B\)-fit and three-tap solve at \(\widehat v\) are checked there with their true nonzero pivot \(\eta T/B\), \(V\) and clock separation. The actual reflected fifth primitive is affine in its defect \(a\), since the four strict moment targets are
\[
 (\xi-1,\ \xi^2/2-\xi+a,\ \xi^3/3-\xi^2+D_1(\xi)a,\ (H_1(\xi)-1)a).
\]
For an active fifth on an unused Gaussian label, \(K_i=0\) would give \(a=0\) and \(\widehat e_i=0\), contradicted by the 32 actual constant-term guards. On a repeated Gaussian label the label relation gives the same affine equation \(\widehat e_i-(\widehat e_j/\widehat g_j)a=0\) as in the old proof. Its slope is nonzero by the 48 exact guards, so its unique root is the earlier actual defect, a true padded strict reverse duplicate through \(V\).

At a dead fifth-last row, no weight division is made. The original raw functional \(\lambda\) on the four trailing active rows has \(\lambda(1)=0\), \(c=-K_i/2=\lambda(\widehat x)\), \(\lambda(\widehat x^2)=cD_1(\xi)\) and \(\lambda(\widehat g)=c(H_1(\xi)-1)\) from the true commutator and \(K(Y-I)=\widehat\kappa KN\). If \(c=0\), \(V\) kills all later taps and the row deletes. Otherwise it repeats a Gaussian label among the actual four, the raw \(e^\sharp_i=\lambda(\widehat x^3)\), and its required ratio is exactly the tested derivative of the same affine slope. It cannot hold. This is the old raw/nonraw proof with a different actual first-four clock input, not a reflection of ordinary order. It proves the required non-invariance.

#### First local result: binary \(g\), and equal \(h\) if two stages are dirty

The only case needing work is \(n_d=2\). There are exactly ten clean Gauss sites. The signed live-\(h\) count gives two \(h\)-nonzero Gaussian terminal triples (each entirely active), one zero-\(h\) terminal Gaussian pair, and two nonterminal clean singletons. The last two singleton \(K\)'s are zero by their pools, and both members of the zero-\(h\) pair have \(h=0\) by their opposite nonzero \(K\)'s and the zero \(Kh\)-pool. At \(\alpha\) the two \(h\)'s agree and the two \(K\)'s are opposite; the singleton outsider has \(K=0\). Thus the genuine \(K\operatorname{diag}(h^2)\in\operatorname{Ann}(E_1)\) has only two possibly nonzero numerical pools, on those two visible triples. Its two pure marks kill both pools. Since \(q\operatorname{diag}h=K\ell(X)\), the pooled cubic output read \(qh^3\) is also zero on each of those triples. This does not assume unmarked \(qh^3\) can be localized by an extra order mark: it follows from the degree-six product \(h^2 E_1\subset E_7\) and the two distinct support labels.

At each triple, the first **three** signed \(h\)-moments now vanish. For each distinct nonzero value of \(h\), the weight sum in its subpool is zero by Vandermonde on the nonzero values (factor one power of each such value). With just three active slots, a nonzero subpool needs two slots of opposite weight, and the positive pooled mass needs a zero-\(h\) slot. Hence the two nonzero \(h\)'s are equal, their two \(K\)'s are nonzero and opposite (the local affine \(\ell\ne0\)), and the smooth zero-\(h\) slot has \(K=0\). In particular the entire \(K\) support consists of four disjoint clean pairs with equal \(h\): one in each visible triple, the zero-\(h\) terminal pair, and the two live \(\alpha\) copies.

If \(\dim GE_3\ge2\), the clean restriction of \(F_5\) has dimension at most four. Its genuine \(h,Xh,X^2h,P_{\rm G}(X)\mathbf1\), with pure hull \(P_{\rm G}\), are independent by the old 50 signed exterior tests for the **actual STAR or AP exterior** at the two visible Gaussian labels and the two initial outsiders. Their proof uses only those two clean Gaussian \(h\)-reads and the literal early \(h_y,h_z\), not death of the outside rows. They agree at both sites of each of the four \(K\)-pairs, so every \(F_5\) column does too. The pure complement \(\mathcal P_4(x)\) also agrees on each pair. This puts \(E_5\), dimension eleven, in the eleven-dimensional pair-equality space, hence makes \(E_5\) \(X\)-invariant. This contradicts the preceding actual reverse test. Therefore \(\dim GE_3=1\) in the two-dirty case. Here \(E_3=\mathcal P_3(x)+\operatorname{span}(g,h)\), with the two genuine first rows detecting \(F_3\). Both dirty clocks are 1, and proportional dirty evaluation rows must have the same multiplier by their unit reads. Thus their \(g,h\) are both \(1/2,1/2\), matching row one. With a sole dirty site \(g\) was already binary. This establishes the binary and equal-\(h\) reduction independently of the final exclusions.

#### Common binary prefix and clean signed bank

Use the old literal binary prefix lemmas for the respective initial triple: \(j=N^2g\) in STAR, \(j=-M(g-U(X)\mathbf1)\) in AP. In both cases those proofs give \(F_4=\operatorname{span}(g,h,Xh,j)\) with full first-four \(V\) and prove the genuine binary fourth and fifth phase statements below. Their prefix uses only the two first-three outsiders and the fourth/fifth actual Gaussian clocks. This is valid because the live mate is only at row 12. In particular \(j\) is zero at both initial outside sites (literal STAR \(N_{32}=0\) for \(N^2 g\), or the first-three null for AP \(j\)). The active-label cardinals of degrees at most five pay even this grade-four \(qj\), so it has zero pooled reads. Thus the live repeat has the same \(j=0\) as the early \(\alpha\), and its pooled \(Kj\) is zero. At the singleton outsider it is zero independently.

There is at least one nonterminal Gaussian clean singleton, because there are three terminal Gaussian groups, two nonterminal groups, and at most one clean extra above the minimum \(3+3+2+1+1=10\). This singleton has \(K=0\). Consequently \(K\operatorname{diag}j\in\operatorname{Ann}(E_3)\) has at most four possibly nonzero numerical pools, all Gaussian, and its four pure marks kill them. At a minimum zero-\(h\) terminal pair the opposite nonzero \(K\)'s and then the positive \(q\)-pool force both \(j=0\). At a clean nonterminal singleton its positive weight likewise gives \(j=0\). At a visible terminal triple with all three active the rows \(q,K\) restricted to it are independent (positive total \(q\) and nonzero \(K\) with zero total). Both \(h,j\) solve their common two equations there, so \(j\) is proportional to \(h\) on that actual triple.

#### Final exclusion with two dirty reads

The two visible Gaussian groups are exactly the two active triples of the preceding signed count. Thus clean \(j\) is proportional to \(h\) at these two labels, zero on all other clean Gaussian labels and at the outside labels. The four independent clean columns in \(\mathcal B=\operatorname{span}(h,Xh,X^2h,P_{\rm G})\) have two independent actual exterior evaluation rows (look at \(h,Xh\) at the two distinct original outsiders). Their exterior-zero restriction is therefore precisely the two clean directions independently scaling \(h\) at the visible Gaussian labels. In particular the actual clean \(j\) can be subtracted by a fit in this same bank.

The two equal-clock, equal-\(g,h\) dirty \(j\)-reads nonetheless differ. This is the old genuine \(E_4\) separation argument: the six independent rows \(qY^i\) for \(0\le i\le3\) and \(K,KY\), multiplied on the right by the invertible \(M\), span \(\operatorname{Ann}(E_4)\). Independence of the first four modulo \(\operatorname{Ann}(E_6)\) is the paid positive Gauss scalar Gram, and the last two are independent on distinct nonzero terminal labels. The products have the actual word payments \(qY^i M E_4=0,\ KY^j M E_4=0\) for \(i\le3,j\le1\), by the zero-model grades and \(K E_7=0\). Every preimage row vanishes at dirty coordinates by \(qG=KG=0\). A nonzero annihilator supported on dirty coordinates would retain a nonzero coefficient at its last supported coordinate after multiplying by the invertible triangular \(M^{-1}\), impossible. So \(E_4\) separates the two dirty rows. Pure powers and \(g,h,Xh\) agree there; the separate \(j\)-read must differ.

Subtract the clean bank fit from \(j\) in the genuine \(F_5\). The resulting dirty-only column is independent of \(g\), because those bank reads agree at the two actual dirty rows whereas \(j\) differs. Hence the clean bank of dimension four and the dirty plane fill the six-dimensional \(F_5\); all its reads vanish at every other clean Gaussian label. Let \(Q=(X-y)(X-z)\) for the two true original outside ratios, let \(s,t\) be the two visible Gaussian labels, and set \(S=Q(X)(X-s)(X-t)\). The actual input \(S(X)\mathbf1-2S(1)g\in E_4\) vanishes on every dirty row and on all outside rows, including the live mate, and on the two visible Gaussian labels. At the first other clean Gaussian \(z_*\), its strict read is zero, and its genuine grade-five discrepancy is zero by the bank. This pays \(\mu S(z_*)=0\), contrary to the corresponding old 150 STAR or AP shifted Gaussian units. The two-dirty case is excluded.

#### Final exclusion with one dirty read

There are exactly eleven clean Gaussian sites. If three terminal Gaussian \(h\)-reads are nonzero, there are exactly three visible triples (entirely active) and two nonterminal clean singletons. The signed argument just given makes \(j\) proportional to \(h\) on each visible group and zero elsewhere. Otherwise the two nonzero terminal \(h\)-reads cost two active triples, the zero-\(h\) terminal pair costs two, and the two other Gaussian groups cost one each, leaving **one** extra clean site beyond this minimum of ten. Without that extra, the two active triples are proportional groups, the minimal zero-\(h\) pair and singleton groups are both \(h,j\)-zero. Thus any third \(h\)-visible Gaussian label, or any failure of proportional \(j\) on a visible group, or any \(j\)-only invisible group, must be at this single extra label.

If that extra gives a third visible Gaussian label, it is either an enlarged zero-\(h\) terminal pair or an enlarged nonterminal singleton. In the former, \(\ell=0\) at the actual terminal label, so all active \(h\) are zero. With one active site its \(j\)-read is zero by positive mass, and the remaining two \(K\)-coefficients are a nonzero common row constraint on the two dead \(h,j\) reads, making them proportional. With two active sites the sole nonzero dead \(h\) makes its \(K\)-read zero by \(Kh\); opposite active \(K\)'s and positive total \(q\) make the two active \(j\)'s zero. All three active is incompatible with visibility. At an enlarged nonterminal pair a nonzero \(h\) must be on a dead site (the signed \(qh,qh^2\) tests on at most two active), and its sole active \(j\) is zero. Thus with **three** visible labels \(j\) is proportional to \(h\) at all of them, and \(j\) is zero at other Gaussian and outside sites. These are actual group counts and read constraints; they do not transfer the old all-Gaussian terminal capacity unchanged.

For exactly **two** visible Gaussian labels the four independent clean directions \(\mathcal B\) equal the \(X\)-invariant \(h\mathcal P_3(x)\) on the four support labels (the two outsiders and two Gaussian labels). The same-clock outside extra has equal actual \(h\), so it adds no additional support direction. If there is any \(j\)-deviation from this bank, fit its ratios on the other labels to get a nonzero clean pulse supported at just the one exceptional numerical label. This adds the fifth clean direction; together they fill the clean \(F_5\) restriction (at most five because of \(g\)). That restriction is \(X\)-invariant. With just one dirty coordinate, any discrepancy in lifting a clean \(X\)-product is a multiple of the actual \(g\), so \(F_5\) is itself invariant. Since \(E_5=\mathcal P_4(x)+F_5\) and its degree-five pure node polynomial \(P_{\rm G}\in F_5\), \(E_5\) is invariant, contradicted by the reverse fifth test.

In the three-visible case the literal Gaussian fourth and fifth clocks \(v,w\) are distinct and \(h\)-visible. For AP that is its true binary fifth computation. For STAR the binary phase gives \(N_{54}(3v-2w-1)=0\); \(v=w\ne1\) would copy the fourth, and \(v=w=1\) would require \(N_{54}\ne0\) with the known nonproportional actual \((h_4,j_4),(h_5,j_5)\), impossible in a proportional visible group. For distinct \(v,w\) the old phase factor makes \(N_{54}=0\), giving the paid nonzero \(h_4,h_5\). The old three-visible cofactors (150 STAR or 300 AP) depend only on these true fourth/fifth \(j/h\) values, the third Gaussian visible label, and the early outside \(P_{\rm G}/h\) reads. They show that \(j,Xj\) cannot both fit the four-column bank. Thus one adds a fifth clean direction. All these clean reads lie in \(h\mathcal P_4(x)\) on the five support labels, since the ratios above are truly constant per visible label and the outside \(\alpha\) has equal \(h,j\) on its two active copies. They fill this invariant bank. The same single dirty lift again contradicts the new reverse non-invariance.

It remains at most two visible Gaussian labels with \(j\) proportional there and zero elsewhere. There are at least two. The same local fifth argument just cited gives distinct visible \(v,w\) in both branches. The old actual sixth-row proof now applies directly: physical six is genuinely Gaussian (the outsider mate is at 12) and clean. In STAR take the true grade-three \(N(g-U(X)\mathbf1)\), zero through fifth by the phase; its strict read at sixth is zero and its grade-four error is the nonzero tested \(\mu m(x_6)\), up to the fixed normalization. In AP take the true \(h-R_3(X)\mathbf1-2(h_1-R_3(1))g\), where \(R_3\) interpolates the true \(h\)-reads at \(y,z,v,w\); it vanishes through fifth and its grade-four error at sixth is the nonzero tested \(\mu R_3(x_6)\). The same old 25 STAR or 500 AP norms apply to these local actual first-five frames and Gaussian sixth label. As \(F_4=\operatorname{span}(g,h,Xh,j)\), the nonzero clean sixth error forces \(x_6=v\) or \(w\). At the earlier actual row its strict read is also zero and its model therefore gives the identical nonzero error. All clean \(F_4\) reads on that label scale with \(h\) (the ratio \(j/h\) is fixed), so both actual \(h,j\) reads match. The pure, \(g,h,Xh,j\) reads agree between the two rows. The true first-five \(E_3\) evaluation has rank five (pure cubics distinguish the four actual clean labels \(y,z,v,w\), and \(g\) separates row one). Equality of the true \(N E_3\) targets consequently forces equality of the padded strict tap rows, a forbidden physical duplicate. This excludes the last live case.

### Zero-kappa doubled outsider: no third outside site among the first five

**Result.** In real strict fifteen-stage SDIRK of ordinary rooted order at least ten with exactly five nonzero pooled Gaussian abscissae and three physical outsiders at a double clock \(\alpha\) and the singleton \(\beta\), suppose the actual first-three \(\kappa\) is zero. The extra physical copy of \(\alpha\) cannot be in row 4 or 5. Thus exactly one occurrence of each outside label lies in rows 2,3, and the mate is later. The local result holds for either individual-weight status of the double. The separate rank-at-least-three nonbinary transfers below concern **exactly two** early outsiders; no exclusion of the remaining dead-pair zero-kappa charts or change to the unrestricted 15–17 interval is asserted.

Use \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ h=Lg,\ G=\operatorname{diag}g\), and the true saturated rooted flags. The Gaussian endpoint and actual ingress pay Gaussian \(\gamma\), distinct first-three clocks, and either the literal STAR or AP relation. At \(\kappa=0\) the two outside clocks must both be in the first three: \(x_2=y=2\pm\sqrt2\), with \(x_3=z=2\mp\sqrt2\) in STAR or \(z=3\pm2\sqrt2\) in AP. They are not Gaussian normalized ratios by the established split \(211\) nonsquare guard. The genuine \((X-I)g=0\) makes \(g\) supported on clock 1. The paid \(d=Lx^2-x^3/3=2(g+h)/3\), the actual first-three \(h_y,h_z\), and the old interpolation \(U\) of \(g\) at \(1,y,z\) all apply. Thus \(U(1)=1/2,\ U(y)=U(z)=0\). Define \(f=g-U(X)\mathbf1,\ m=\mu U\), with \(\mu=J-I\) the strict scalar primitive. The true profile identity is
\[
 Nf=-m(X)\mathbf1+B_hh+B_gg,\quad
 B_h=1-\tfrac23 U_2,\quad B_g=-1-U_1-\tfrac23 U_2 .
\]
The exact existing unit guard gives \(B_h\ne0\) (it is \(4/3\) in STAR and the paid AP coefficient otherwise).

#### Repeat at fourth, and the common fifth payment

At any repeated outside in row 4, \(g=0\) and the true \(Nf\) vanishes there because \(f\) is zero on the first three. That same read was zero at its earlier copy. With the same clock and \(g\), the identity and nonzero \(B_h\) give equal actual \(h\), hence equal \(d\). The three pure strict moment targets on the three distinct predecessor clocks are those of the earlier padded row. This is a true duplicate, contrary to unconditional width fifteen. Thus a repeat at fifth has actual Gaussian fourth, and the old true first-four \(V=(1,x,x^2,g)\) gate applies: a repeat \(1\) with \(g_4=1/2\) would duplicate row one by the same \(Nf\) and \(h,d\) comparisons, and in every other case \(f_4\ne0\) so \(V\) is full.

Let \(w=x_5\) be the literal old outsider \(y\) or \(z\). Then \(g_5=U(w)=0,\ f_5=0\) and \(N^2 f_5=0\); use \(n=(Nf)_5\). In each case it suffices to show \(n=0\). The paid true \(h,d\) then equal their earlier actual values at \(w\), and \(g,x\) already agree there. The four strict targets \(N1,Nx,Nx^2,Ng\) therefore give the original padded row through the full first-four \(V\), an actual duplicate.

* **Nonbinary** (either STAR or AP). \(W=g^2-g/2\ne0\) belongs to \(F_4\) and vanishes at the first three. Thus the injective first-four \(ME_2\) evaluation gives \(W_4\ne0\), and \(v=x_4=1,\ c=g_4\ne0,1/2\). Both \(Mf\) and \(W\) lie in the true first-three kernel line of \(F_4\), so \(Mf=-W/c\) by their literal fourth reads. At fifth this gives \((Mf)_5=0\). Since only predecessor four with clock \(1\) can contribute to \(N f\), \(M=-I+[X,N]-2N-N^2\) gives \((Mf)_5=(w-3)n\). Neither STAR nor AP has an outside value \(w=3\), so \(n=0\).
* **Binary STAR**. The exact old first-four phase gives \(N^2 f=-2(X-I)Nf+3NT(X)\mathbf1/2\), \(T=(X-1)(X-y)(X-z)\), and the actual fifth tap identity \(L_{54}(3v-2w-1)=0\). Its derivation uses only the true first-four \(V\), not that the fifth is Gaussian. If the affine factor vanished, the outside \(w=2\pm\sqrt2\) would equal \((3v-1)/2\), a split-prime rational Gaussian expression. At \(211\) this would make a square root of \(2\) a prime-field element, impossible. Thus \(L_{54}=0\) and \(n=L_{54}f_4=0\).
* **Binary AP**. Use the genuine prior \(j=-Mf\) and affine fit \(N^2f+(\mu m)(X)\mathbf1=A g+B(X)h+C(v)j\), with \(B\) fixed by the two literal initial outside reads and \(C(v)\) fixed at the Gaussian fourth. At the fifth \(j_5=-(w-v-2)n\) since \(f_5=0\); at the earlier outside copy \(j=0\), \(Nf=0\), and both sites have \(g=0\). Their \(h\) difference is \(n/B_h\). Subtracting the two actual fits at the same clock therefore gives
\[
 \big[B(w)/B_h-C(v)(w-v-2)\big]\,n=0,\qquad
 C(v)=\frac{B(v)m(v)/B_h-(\mu m)(v)}{U(v)} .
\]
This uses \(U(v)\ne0\) at the Gaussian fourth but **never** \(U(w)\) or \(C(w)\) at the repeated outside. The 50 coefficient norms of this affine denominator (five Gaussian diagonals, five Gaussian fourth labels, two literal outside choices, with both real conjugates represented by each norm) are units in the archived split-prime quadratic algebra at \(211\). Hence \(n=0\) and the same genuine duplicate applies.

#### With only two early outsiders: local nonbinary transfer and the dead STAR gap

Once rows 4,5 are Gaussian, the *local* nonbinary AP analysis gives the same fourth \(1\)-read and actual fifth clean veto / dirty rank-three implication as before. That proof uses the literal first-five block only. Its rank-three contradiction extends without a new norm: regardless of the mate's weight or position, \(GE_3\subset F_5\) yields clean \(F_5\) rank at most three, the actual signed outside comparison at the original \(y,z\) rules out two visible Gaussian \(h\)-labels, and the first and shifted \(T,(X-s)T\) probes have zero earlier reads at **every** copy of either outside value because these true polynomials vanish there. The five positive Gaussian masses and \(qG=0\) still pay the needed clean sites. Thus nonbinary AP is impossible. The same reasoning transfers the old STAR rank-at-least-three obstruction after the first-four Gaussian detector. It leaves a possible nonbinary STAR rank-two prefix with fifth clean at \(1,\ h_5=-5/16\), at least two dirty Gaussian sites, and \(\dim GE_3=2\).

For the remaining **dead** doubled pair in this rank-two STAR case, if the \(\alpha\) pooled \(Kh\) vanishes, the known five Gaussian pure marks give all pooled \(Kh=0\), the true affine relation \(q\operatorname{diag}h=K\ell(X)\) transfers this to \(qh^2\), and the signed counts force \(q\operatorname{diag}h=0\). Indeed a nonzero \(\ell\) would make at least three of four Gaussian terminal nonzero-\(K\) labels cost three active clean sites each, in addition to one terminal pair and the fifth positive mass, against at most ten clean Gaussian rows. The minimum nine clean sites and the at-most-ten supply then give at most one visible Gaussian \(h\)-label. Row five forces it to be \(1\); the old first \(\mu T\) probe at the first non-\(1\) Gaussian label gives the contradiction, again regardless of repeated outside reads. Thus this residual nonbinary STAR case really needs **nonzero pooled \(Kh\) at the dead doubled label**. Then the five pure marks force all five Gaussian \(Kh\)-pools nonzero (the singleton \(K_\beta=0\)), so every Gaussian group needs two clean nonzero \(K\)-sites, yielding exactly ten clean Gauss and two dirty Gauss. This reduction is not an exclusion of that nonzero-pool case or of the dead binary charts with only two early outsiders.

### Exact reproduction

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-zero-kappa-live-alpha
python -B sdirk10-five-gauss-width15.py --double-single-outsider-zero-kappa-repeat-fifth
```

The first mode checks 48 repeat and 32 fresh reflected tests at split prime 2617, with products 662 and 2368. The second checks 50 quadratic norms at split prime 211, with products by diagonal (188,175,124,192,114), total 118. Both modes use shared scalar coefficient routines; all 35 predecessor modes retain stdout, stderr, and exit status. These are exact arithmetic checks for written case exclusions, not Lean or unrestricted bounds.

## Completing the reduction to a zero-weight late repeat

For the width-fifteen real strict order-ten case with five nonzero Gaussian weight pools and exactly three outside stages at two numerical abscissae, any candidate now has zero first-three parameter \(\kappa\), exactly two outside stages in the first five, and both individual weights at the repeated outside abscissa zero. Indeed, the earlier cases put at least two outside stages in the first five. With \(\kappa\ne0\), exactly two early stages have already been excluded. With three early stages both distinct outside abscissae occur by stage three; the STAR and AP proofs below now exclude this last nonzero-\(\kappa\) placement. The earlier zero-\(\kappa\) proof excludes three early stages and a nonzero-weight repeated pair. Two further binary subcases of the remaining case fail as shown below. The sections below close the remaining zero-weight outside cases. This does not change the unrestricted 15–17 interval.

### Three early outsiders with both labels in the first three: nonzero-kappa STAR

**Result.** In a real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with five nonzero Gaussian pools and three physical outsiders on two numerical labels, suppose both outside labels occur in the first three and the third physical outsider occurs by row five. The true STAR branch \(L_{32}=0,\ \kappa\ne0\) is impossible, for a repeat in row four or row five. This is not the AP branch, a new result at \(\kappa=0\), or an unrestricted stage-count exclusion.

Use the old normalized \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ \mu=J-I\) and the actual \(E_j,F_j\) flags. The proved endpoint/census puts \(\gamma\) at a Gaussian clock and both original outsiders at rows 2,3, so the normalized clocks are \(1,y,z\) with \(y+z=4\). All outsiders are early, so the literal last five are Gaussian, and the true distinct centered reverse first-three frame makes \(\gamma\ne1/2\). There are at least nine clean Gauss sites by the genuine terminal paired count and \(qG=KG=0\); the clean-pair grade-five split is available. Put \(k=\kappa\ne0,\ U=(-X^2+4X-2)/2\), \(T=(X-1)(X^2-4X+k+2)\), \(R=X^3-9X^2+18X-6\), \(m=\mu U=-R/6\), and
\[
 B=\frac{(k+4)X-(5k+4)}{3k},\qquad \eta=\frac2{3k},\qquad m-BU=\eta T .
\]
At either repeated outside label \(a_*\in\{y,z\}\), \(k=4a_*-2-a_*^2\) and \(U(a_*)=k/2\ne0\). All first-three defects are nonzero. The old irreducible cubic \(R\) has no root in the Gaussian splitting field, which has degree a power of two.

#### Local shared predecessor identity

Write \(v=x_4,\ w=x_5,\ c=g_4,\ a=g_5\). Use the old literal primitive errors \(e=Lx^3-x^4/4\) and \(f_{\rm d}=L(Xg)\), their \(g\)-factored first-three quadratic fits \(P_e,P_f\), and \(e_0=-\mu T,\ f_0=\mu(XU+T/2)\). Denote their usual residual coefficients by \(C_e,C_f\). The established exact STAR identities are
\[
 f_2 e_0-e_2 f_0=-\beta m,\qquad
 f_2 C_e-e_2 C_f=\beta B,\qquad
 e_2=(1-2k)/2,\quad f_2=k/2,\quad \beta(X)=(2+k-3kX)/4.
\]
They concern the first three actual taps, not an assumed rank at the fourth. At any actual full fourth pivot \(\Delta=c-U(v)\ne0\), the strict contribution to the \(g-U\) read at fifth is \(\lambda_4\Delta=\Lambda=B(w)a-m(w)\). The literal \(X^3\) interpolation remainder has fourth read \(T(v)\), and the literal \(Xg\) remainder has fourth read \(v\Delta+U_2T(v)\). Therefore, writing \(b=T(v)/\Delta\) (not presupposing \(B(v)/\eta\)), the fifth residuals of the two genuine errors are
\[
 A=e_0(w)+a C_e(w)+b\Lambda,\qquad
 C=f_0(w)+a C_f(w)+(v-b/2)\Lambda .
\]
This is paid by invertible actual \(V=(1,x,x^2,g)\) on the first four and the old \(h,d\) targets. In all the cases below \(b=B(v)/\eta\), but **in the repeated fourth case both numerators are zero while \(\Delta\ne0\)**.

#### Repeat the outside clock at fourth

If \(v=y\) or \(z\), then \(c\ne U(v)\) or its true three strict moment targets would copy the older row. Thus \(\Delta\ne0\) and \(V\) is full, and the true scalar fourth comparison \(B(v)c=m(v)=B(v)U(v)\) forces \(B(v)=m(v)=0\). In particular \(R(v)=0\), possible only outside the Gaussian splitting field. Do not use the regular formula \(\Delta=\eta T(v)/B(v)\) here.

At that repeated fourth, the actual two grade-four residual reads are \(\Delta C_e(v),\Delta C_f(v)\), since their earlier rows at the same \(v\) vanish after the \(g\)-fit. If \(c\ne0\), \(F_4=GE_2\) makes their coefficients on \(g(g-U)\) equal to \(C_e(v)/c,C_f(v)/c\). Hence the fifth must satisfy \(C_f(v)A-C_e(v)C=0\). If \(c=0\), both genuine residuals are on the one-dimensional \(F_4=ME_2\) kernel of the actual first-three evaluation. Crossing their fourth and fifth reads gives exactly the same condition, since \(\Delta\ne0\). This has made no division by a clean fourth defect.

The exact STAR formula \(C_f=X+(k+4)/2-D_1/2-P_f\), \(P_f=X+(X-1)/k\), gives \(6k C_f(v)=3k^2+10k+8-2(k+4)v\). From \(B(v)=0\) this is \(3k^2\), so \(C_f(v)=f_2\), and \(C_e(v)=e_2\) follows from the old \(\beta B\) identity and \(f_2\ne0\). The crossed condition now becomes
\[
 0=f_2 A-e_2 C=(\beta(w)-e_2 v)\Lambda
   =\tfrac{3k}{8}(3v-2w-1)\Lambda ,
\]
the last equality using \((k+4)v=5k+4\). Here \(w\) is Gaussian and \(v\) is cubic, so \(3v-2w-1\ne0\). Thus \(\Lambda=0\), giving \(B(w)a=m(w)\ne0\). If \(w=1\), then \(a=U(1)\), and the actual four strict targets would copy row one. Otherwise \(T(w)\ne0\). A clean fourth \(c=0\) would make \(\dim GE_2=3\) from the full \(V\) and the three earlier dirty reads, hence \(g^2=gU(X)\mathbf1\). At the fifth this gives \(a=U(w)\) as \(a\ne0\), contrary to \(m(w)-B(w)U(w)=\eta T(w)\ne0\). Therefore all first-five defects are nonzero. The four different clocks and the unequal actual \(g\)'s at \(v\) give rank five of the first-five \(E_3\) evaluation.

For the true first-five kernel take the two actual first-four nulls \(\Delta T\) and \((X-v)(g-U(X)\mathbf1)\) and cross their actual fifth reads. After a nonzero rescaling its true scalar model is
\[
 p=(w-v)(a-U(w))T+T(w)(X-v)U .
\]
The kernel column is nonzero, since the actual first-four nulls are independent and the fifth reads detect a line (here \(T(w)\ne0\)). Its model is nonzero too, as seen on the normalized initial clock \(1\), where it reads \(T(w)(1-v)U(1)\ne0\). Because \(\Lambda=0\), \(a-U(w)=\eta T(w)/B(w)\); since \(B(v)=0\), \(B(w)=B_1(w-v)\) with \(B_1=(k+4)/(3k)\ne0\). Thus \(p\) is a unit-scaled version of the common cubic model
\[
                     p_*=(k+4)(X-v)U+2T .
\]
The proved clean-pair first-\(\mu\) entrance applies: all five are dirty and \(V\) and evaluation rank five are actually paid, so the true kernel is zero at every dirty site and the first later clean Gaussian gives \(\mu p_*(s)=0\). The twenty Gaussian norms in the old cubic \(R(v)=0\) exclude this.

#### Repeat the outside clock at fifth

Now \(v\) is Gaussian whereas \(w=y\) or \(z\). Then \(m(v)\ne0\), and a fourth repeat \(v=1\) would give \(c=U(1)\) by the true fourth comparison and \(B(1)\ne0\), copying row one. Thus \(T(v)\ne0\), \(B(v)\ne0,\ c\ne0,\ \Delta=\eta T(v)/B(v)\ne0\) and \(F_4=GE_2\). Write \(\delta=a-U(w)\). It is nonzero, or the true fifth strict targets would copy the earlier actual row at \(w\). Since \(T(w)=0\), the old exact numerator identities at the first-three labels yield \(A=\delta E,\ C=\delta F\) with
\[
 E=C_e(w)+(B(v)/\eta)B(w),\qquad
 F=C_f(w)+(v-B(v)/(2\eta))B(w).
\]
The true \(F_4\) fits give \(cE=a e_2,\ cF=a f_2\), so crossing and the same exact STAR identities produce
\[
                   0=f_2E-e_2F=\tfrac{3k}{8}(3v-2w-1)B(w).
\]
If \(B(w)=0\), then \(R(w)=0\), and \(C_f(w)=f_2\) by the same local formula above. Thus \(a=c\ne0\). Otherwise the actual \(w=(3v-1)/2\) is fixed over the Gaussian field; a clean fifth would pay the true \(\mu m(w)=0\) by \(N^2(g-U(X)\mathbf1)\) zero through five and \(F_4=GE_2\). The sixteen fixed-clock tests exclude this. In either case rank five is again paid by the four distinct clocks and unequal defects at the literal repeat, and all first five sites are dirty.

Put \(b=B(v)/\eta\). The genuine first-five null
\[
             (w-v)T(X)\mathbf1+b(X-wI)(g-U(X)\mathbf1)
\]
is zero at all five literal reads, and its scalar model is \(p=(w-v)T-b(X-w)U\). It is nonzero on an older label other than \(w\) because \(b\ne0\) and its earlier defect is nonzero. The same first clean Gaussian payment gives \(\mu p(s)=0\). If \(B(w)=0\), use \(b=B_1(v-w)/\eta\) to see that \(p\) is the *same* cubic model \(p_*\) above with \(w\) in place of \(v\), so the twenty norms already contradict it. Otherwise this is the exact fixed-clock first probe
\[
              (w-v)\mu T(s)+b\big(w\mu U(s)-\mu(XU)(s)\big)=0
\]
with \(w=(3v-1)/2,\ k=4w-2-w^2\). The eighty fixed Gaussian role tests exclude it. This completes STAR in the stated three-early position without a new clock-root search.

### Three early outsiders with both labels in rows 2,3: nonzero-kappa AP

**Result.** In real strict fifteen-stage SDIRK of ordinary rooted order at least ten with five nonzero Gaussian pools and precisely three physical outsiders on two numerical labels, suppose the two labels occur in rows 2,3 and the remaining physical outsider is in row 4 or 5. The literal AP branch \(L_{32}\ne0,\ \kappa\ne0\) is impossible. The repeated fourth and repeated fifth are handled separately; the repeated fourth never uses an inverse of \(B(v)=0\). Together with the separate STAR and zero-\(\kappa\) transfers this fits the larger placement program, but makes neither a new claim on those branches nor an unrestricted width claim.

Use the ordinary rooted saturated flags \(E_j,F_j\) and the genuine normalized operators \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ \mu=J-I\). The Gaussian endpoint and actual terminal Gaussian triple give a noncentral Gaussian diagonal \(\gamma\). The first three original clocks are \(1,1+u,1+2u\), the latter two outsiders. Set
\[
 k=\kappa=1+2u-u^2,\ H=-2+u+4u^2-u^3,\ D_3=4u^3-12u^2+3u+2,
 W=(u-2)(u-1)^2,\ \varepsilon=-u^3W .
\]
The true third tap is \(2u(3u-2)/H\), with \(u,k,H\ne0\). The actual three-read quadratic \(U\) has first defects \(1/2,k/2,-kD_3/(2H)\). Continue the actual normal form \(m=\mu U,\ m-BU=\eta T,\ \eta=\varepsilon/(3kH^2)\), and \(T=(X-1)(X-1-u)(X-1-2u)\) from the old AP proof. At any stages the true \(h=Lg=H_1(X)g,d=Lx^2-x^3/3=D_1(X)g\), with \(H_1=1+(X-1)/k,\ D_1=2(X+H_1)/3\). A same-clock stage with the same \(g\) and a full pure three-tap or actual four-tap solve really copies the earlier padded row; contraction violates the unconditional fifteen-stage lower bound. These facts do not require repeats to be excluded beforehand.

All outsiders are physically early. The genuine all-Gaussian terminal five and \(qG=KG=0\) give at least nine clean Gaussian stages. Once the first four are dirty with invertible actual \(V=(1,x,x^2,g)\), and the first-five dirty \(E_3\) evaluation has rank five, the **first-clean Gaussian entrance** applies: \(F_4=GE_2\), the clean-pair split gives \(\dim GE_3=5\), and the actual first-five null \(f\) vanishes at every dirty site. At the first later clean Gaussian \(s\), the actual strict \(Nf\)-read is zero and its genuine scalar model \(p\) pays \(\mu p(s)=0\). No defect or tap at a guessed sixth or seventh label is used. Rank five is paid from the literal prefix below. In the regular model \(E_3=\mathcal P_3(x)+g\mathcal P_1(x)\); with four distinct labels and one unequal-\(g\) repeat, pure cubics and the repeat difference give rank five. With only three labels and two unequal-defect repeats at **different** labels, the two repeat differences detect the two affine coefficients of \(g\mathcal P_1\), again giving rank five.

#### Nonlost case, repeated fourth outside

Assume \(\eta\ne0\). Put \(v=x_4=1+l u,\ l=1\) or \(2\), and \(w=x_5\) Gaussian. With \(c=g_4,\ a=g_5\), \(\Delta=c-U(v)\ne0\); otherwise the actual three strict targets would copy the earlier row at \(v\). The genuine fourth comparison \(B(v)c=m(v)=B(v)U(v)\) forces \(B(v)=m(v)=0\), independently of whether \(c=0\). The full \(V\) is supplied by the actual unequal repeat, not by \(\eta T(v)/B(v)\).

Use polynomial representatives \(U_n=HU,\ m_n=Hm,\ B_n=3H k B\), exactly the old cleared \(u\)-frame. At \(v=1+lu\) the exact polynomial factorizations are
\[
 \begin{array}{ll}
  l=1:&B_n(v)=(u-1)\,[u^5-9u^4+14u^3+16u^2-6u-4],\\
  l=2:&B_n(v)=-H\,[2u^3-8u^2+u+2].
 \end{array}
\]
Thus the degree-five or degree-three bracket \(Q_l(u)\) is zero at the actual spacing; \(u-1\) is excluded by \(\eta\ne0\). The exact leading guard and the norms of \(H,k,D_3,\varepsilon\) modulo each \(Q_l\) are nonzero. In particular \(g_3\ne0\). The norm computations below mean multiplication determinants in this whole monic-normalized algebra; no root is selected.

Write \(e=Lx^3-x^4/4,\ f_{\rm d}=L(Xg)\), \(P_e,P_f\) the old first-three fits, \(e_0=-\mu T,\ f_0=\mu(XU-U_2T)\), and \(C_e,C_f\) their literal fourth comparison coefficients. Denote \(b_v=T(v)/\Delta\), which is now zero. At the fifth the last strict coefficient obeys \(\lambda_4\Delta=\Lambda=B(w)a-m(w)\). The actual remainders of \(X^3\) and \(Xg\) at fourth are \(T(v)=0\) and \(v\Delta\), respectively. Hence the real residuals at fifth are
\[
                   A=e_0(w)+a C_e(w),\qquad
                   C=f_0(w)+a C_f(w)+v\Lambda .
\]
Their earlier repeated fourth residuals are \(\Delta C_e(v),\Delta C_f(v)\), because \(e_0(v)+U(v)C_e(v)=f_0(v)+U(v)C_f(v)=0\) on the literal earlier copy. If \(c\ne0\), true \(F_4=GE_2\) gives coefficients \(C_e(v)/c,C_f(v)/c\) on \(g(g-U)\). If \(c=0\), the two residual columns lie on the one-dimensional first-three \(F_4=ME_2\) kernel by the actual triangular \(M\) block and distinct pure first-three reads. Both cases therefore pay the same crossing
\[
                         C_f(v)A-C_e(v)C=0.
\]
No inverse of \(c,a,B(v)\) or a stage-error coefficient enters that crossing. In the source it is the affine equation \(P_0+aP_1=0\) cleared by \(H(3kD_3)^2\). Explicitly \(C_{e,n}=3kD_3 C_e,\ C_{f,n}=3HkD_3 C_f\): with \(d_3=3kD_3\), set
\[
 \begin{split}
 A_0&=d_3 e_0(w),\quad A_1=C_{e,n}(w),\\
 F_0&=d_3\big(H f_0(w)-v m_n(w)\big),\quad
 F_1=C_{f,n}(w)+vD_3 B_n(w),\\
 P_i&=C_{f,n}(v)A_i-C_{e,n}(v)F_i,\qquad i=0,1 .
 \end{split}
\]

If \(c=0\), \(\dim GE_2=3\) by the three initially dirty distinct reads and the clean fourth of the full actual \(V\), so \(g(g-U(X))=0\) globally. Thus \(a=0\) or \(U(w)\). The latter with \(w=1\) would duplicate row one through \(V\); otherwise test \(H P_0+U_n(w)P_1\), and for \(a=0\) test \(P_0\). All their norms modulo \(Q_l\) are nonzero. If \(c\ne0,a=0\), \(F_4=GE_2\) and the genuine \(N^2(g-U(X)\mathbf1)\), zero through five, give \(\mu m(w)=0\) at fifth. The corresponding \(Q_l\) norm of \(\mu m_n(w)\) is nonzero. The surviving first five are all dirty.

For \(w=1\), the fifth \(a\) differs from \(U(1)\) by the actual duplicate rule; there are two unequal repeats at distinct labels \(v,1\), so rank five holds. If \(w\ne1\), the Gaussian \(w\) cannot be either old outside label, hence four distinct labels and the true unequal repeat give rank five. Cross the fifth reads of the actual first-four nulls \(\Delta T(X)\mathbf1\) and \((X-vI)(g-U(X)\mathbf1)\). Its scalar model, divided by \(\Delta\), is
\[
                p=(w-v)(a-U(w))T+T(w)(X-v)U .
\]
At \(w=1\) the genuine first-clean Gaussian probe therefore needs \(\mu T(s)=0\), already impossible in the \(Q_l\) norm. In the new-Gaussian fifth case the same \(\mu p(s)=0\), multiplied by \(H\), gives affine \(L_0+aL_1=0\) with
\[
 \begin{split}
 J_s&=(w-v)\mu T(s),\\
 L_1&=H J_s,\quad
 L_0=-J_s U_n(w)+T(w)\big(\mu(XU_n)(s)-v\mu U_n(s)\big).
 \end{split}
\]
Cross with \(P_0+aP_1=0\) to require \(P_0L_1-P_1L_0=0\), with no assumed affine slope. All eighty norms in each \(Q_l\) are nonzero. This closes the repeated fourth.

#### Nonlost case, repeated fifth outside

Now \(v=x_4\) is Gaussian and \(w=x_5=1+lu\). The separate **local clean-third and clean-fourth cubic fits** of the old drop packet are applied with this literal \(w\), not with a Gaussian fifth. Here is the scope check. If \(g_3=0\), use \(D_3(u)=0\). A fourth \(v=1\) would copy row one by the old \(B(1)\)-unit at this cubic. For \(v\ne1\) the cubic has the \(g_4\) and \(\Delta\)-units, giving full \(V\) with the third clean. If \(g_4=0\) and now \(g_3\ne0\), use the full cubic \(m_n(v)=0\) in \(u\) with its paid \(\Delta\)-unit. In either case there are three dirty first-four coordinates; their interpolation gives the same real \(g^2=g\widetilde U(X)\mathbf1\) and the old \(F_4\) line \(M(g-\widetilde U)\). At the repeated fifth, a defect equal to the actual older one would duplicate it. For a clean third, the only remaining fifth is \(a=0\) at old dirty \(y\) or \(a=\widetilde U(w)\) at old clean \(z\); for a clean fourth, both older outsider reads are dirty so only \(a=0\) remains. The existing literal fourth/fifth tap solver and actual \(e,f_{\rm d}\) fits apply on these very cubic reads. The source shares the same cubic worker, replacing only the retained fifth targets. Its common-unit-ideal checks lift by nonzero maximal minor, and leave no clean-third or clean-fourth branch (4/32/40 cuts). In particular no \(g_3\) or \(g_4\) division before these checks is used.

If \(v=1\) repeats row one, the nonduplicate \(\Delta\ne0\) forces \(B(1)=m(1)=0\). The exact \(6m_n(1)=(u-2)(4u^2+u-2)\) and \(\eta\ne0\) give the quadratic \(Q_2=4u^2+u-2=0\). The repeated-fourth residual formulas above apply literally at this old fourth, with \(v=1,\ T(w)=0\). Since \(w\) is an actual earlier outside label, \(\delta=a-U(w)\ne0\) by the full \(V\) duplicate rule. The cross, after canceling only this paid \(\delta\), is
\[
              C_f(1)C_e(w)-C_e(1)\big(C_f(w)+B(w)\big)=0 .
\]
Its two quadratic norms are nonzero. This is a local zero-pivot case, not a regular first-clean probe.

If \(v\ne1\), then \(T(v)\ne0\); now actual \(B(v)c=m(v)\) and \(\eta T(v)\ne0\) do give \(B(v)\ne0,\Delta=\eta T(v)/B(v)\ne0\). Since \(c\ne0\) and all first four are dirty, \(F_4=GE_2\). Put \(b=B(v)/\eta\), \(b'=v+U_2 b\). As in the actual shared repeated-fifth proof, the real residuals of \(e,f_{\rm d}\) are \(\delta E,\delta F\), with
\[
 E=C_e(w)+b B(w),\qquad F=C_f(w)+b'B(w).
\]
Indeed \(T(w)=0\) and \(m(w)=B(w)U(w)\) at the genuine old label. The true fits give \(cE=a e_2(v),\ cF=a f_2(v)\), so \(P=f_2(v)E-e_2(v)F=0\). If \(a=0\), this gives \(E=0\), and the actual clean fifth strict read of \(N^2(g-U(X)\mathbf1)\) gives \(\mu m(w)=0\). Sixteen \(E\) norms for each old-label choice in the full degree-seven \((\mu m_n)(1+lu)\) algebra exclude it, with that leading coefficient paid at the split place.

For the surviving all-dirty case, \(v\ne1\) is a fourth distinct label and \(w\) repeats an old one with \(\delta\ne0\), so the actual first-five rank is five. Its real null \((w-v)T(X)\mathbf1+b(X-wI)(g-U(X)\mathbf1)\) has true scalar model \(p=(w-v)T-b(X-w)U\), thus the first Gaussian strict probe is
\[
       (w-v)\Phi T+b(w\Phi U-\Phi(XU))=0,\qquad\Phi A=(\mu A)(s).
\]
No nonzero affine slope has been assumed.

For precision about reduction, scaled \(E,F\) are
\[
 E^\#=\varepsilon C_{e,n}(w)+D_3 B_n(v)B_n(w),\qquad
 F^\#=\varepsilon C_{f,n}(w)+D_3\big(\varepsilon v+U_{n,2}B_n(v)\big)B_n(w).
\]
Use the old numerator fits \(e_{2,n}=(3D_3\varepsilon/H)e_2,\ f_{2,n}=3D_3\varepsilon f_2\). The crossed numerator is \(P^\#=f_{2,n}(v)E^\#-e_{2,n}(v)F^\#\). The paid numerator is
\[
 J^\#=\varepsilon(w-v)\Phi T + B_n(v)\big(w\Phi U_n-\Phi(XU_n)\big).
\]
The exact factors divided from \(P^\#\) are \(\varepsilon k H D_3\) for \(l=1\) and \(\varepsilon k H^2D_3\) for \(l=2\), all genuinely nonzero. Divide \(J^\#\) by \(H\) for \(l=2\) only. The characteristic-zero degree caps on the two quotients are \((10,9)\) or \((7,6)\). The exact degree check is a rational coefficient identity: \(P^\#\) has degree at most three in formal \(v\), and \(J^\#\) is affine in \(v\), linear in the four coefficient reads of \(\Phi\). Four rational \(v\)'s and the four basis coefficient reads for either \(l\) certify exact divisibility and the caps by interpolation, not by residue leading disappearance. The reduced quotients at the one split place have both full degrees in every true role. The corresponding eighty coprimality norms per \(l\) are nonzero. This completes the nonlost AP branches.

#### Lost \(\eta=0\): literal summation repairs

The true coefficient \(\eta\) only allows \(u=1\) or \(2\). At \(u=2\), the old \(\eta=0\) proof's actual constant-prefix \(M\) rows and fifth primitive identities already suffice with one local clarification. While \(g=1/2\) through a trial \(x\)-row, the old true \(M(1,x,x^2)=-(1,x,x^2)\) and the three previous normalized sites \(1,3,5\) give the exact \(M\)-entry comparisons
\[
 (x-7)\lambda_3=0,\quad (x-5)\lambda_2-2\lambda_3=0,\quad
 (x-3)\lambda_1-2(\lambda_2+\lambda_3)=0 .
\]
If fourth repeats \(3\) or \(5\), then \(f=g-1/2\) still vanishes there by \(Nf=(X-I)f\) and its first-three null. At \(3\) those equations and the row sum \(x-1\) yield \((2,0,0)\); at \(5\) they yield \((2,2,0)\). They duplicate the older rows. If fifth instead repeats \(3\) or \(5\), the Gaussian fourth is the old first-changing \(v=1,\ c\ne1/2\) (no \(7\) Gaussian role). A constant fifth would have \(N_{54}=0\) by the actual \(Nf\) read; the same three-entry calculation again copies the right older row. Therefore \(f_5\ne0\). When \(c=0\), the old actual \(g(g-1/2)=0\) gives \(a=0\), and its two literal \(e_5\) formulas give the nonzero gap \(-\tfrac14(w-1)(w^3-15w^2+42w-10)\) at \(w=3,5\). When \(c\ne0\), the old actual \(j=g(g-1/2)/c\) and the same \(e_5\) comparison give
\[
 (w-1)\left[-(29w-95)f_5/2-(w-7)(w-5)(w-3)/4\right]=0,
\]
forcing \(f_5=0\) at \(3,5\) as \(29w-95\ne0\). The constant-row extension uses the literal taps, not a Gaussian-only test at the outside repeat.

At \(u=1\), \(U=X/2,\ B=(X-2)/2\), the actual first three summation rows are \(1,2,3\), and \(Nf=B(X)f\) for \(f=g-x/2\). A Gaussian fourth is impossible by the earlier proof-only Faulhaber gate (true \(f_4=0\) and the literal fourth sum polynomial); a repeated fourth at \(3\) also has \(f_4=0\) and copies row three. Only repeat-fourth \(v=2,\ c\ne1\) remains. Put \(j=-Mf\). It vanishes on the first three, \(j_4=f_4=c-1\ne0\), and \(F_4=\operatorname{span}(g,Xg,X^2g,j)\). At the first three the true \(e/g=X^2+X/2\). At fourth use the actual predecessor identity \(x^3=6x^2-11x+6\) and \(D_1=X+1/3\): the strict pure reads are \(N1=1,\ Nx=c,\ Nx^2=(7c-4)/3\), and \(e_4=3c+2\). Thus the actual global fit is \(e=(X^2+X/2)g-2j\). Likewise \(g f\in F_4\) vanishes on the first three and reads \(c f_4\) at fourth, so \(g f=cj\) globally.

At Gaussian fifth \(w\) the only earlier nonzero \(f\) is at \(2\), and \(N^2 f_5=0\). Hence the true \(j_5=J(w)f_5\), \(J(X)=-(X^2-6X+6)/2\), from \(N f_5=(w-2)f_5/2\) and the literal commutator. The same actual cubic interpolation on its four predecessor labels \(1,2,3,2\) gives \(e_5=-\mu T(w)+(6w-9)a\) with \(T=(X-1)(X-2)(X-3)\). Comparing with the just-paid \(e\)-fit:
* At \(a=0\), the required \((\mu T)(w)+w J(w)=0\) fails all twenty Gaussian checks.
* If \(f_5=0\), the constant Faulhaber residual is \(-\tfrac14(w-1)(w-2)(w-3)(w-4)\), so only \(w=1\) survives the outside and exact Gauss ratio guards, and gives a literal duplicate of row one through full \(V\).
* Consequently \(f_5\ne0\) and \(a\ne0\), so \(c\ne0\) by \(g f=cj\). The coefficient of \(f_5\) in the same \(e_5\) difference after \(a=w/2+f_5\) is \(-\tfrac12(w-2)(4w-15)\). Thus \(4w-15\ne0\) (if zero the Faulhaber residual is nonzero), and
\[
                  f_5=-\frac{(w-1)(w-3)(w-4)}{2(4w-15)} .
\]
All first-five sites are dirty and full \(V\) is paid by the unequal repeat at \(2\). The four actual clocks \(1,2,3,w\) with that repeat give rank five. Crossing the actual first-four nulls \(T(X)\mathbf1\) and \((X-2I)f\) yields a kernel with model proportional, by \(T(w)/[2(4w-15)]\ne0\), to
\[
                     P_w=(4w-15)X(X-2)-(w-4)T .
\]
The true first clean Gaussian probe is therefore \(\mu P_w(s)=0\). All eighty tests at the same split \(211\) exclude it. This is the only lost case needing new arithmetic; it makes no singleton assumption about the repeated \(2\)-label.

### Dead doubled outsider in binary zero-kappa AP: zero pooled Kh is impossible

**Result.** Let a real strict fifteen-stage SDIRK tableau have ordinary rooted order at least ten, exactly five nonzero pooled Gaussian abscissae, and exactly three physical outsiders at a double clock \(\alpha\) and singleton \(\beta\). Assume the actual first-three frame is AP with \(\kappa=0\), \(g\) is binary (\(g_i=0\) or \(1/2\)), and the two \(\alpha\) weights are both zero. If the pooled \(Kh\) at the numerical \(\alpha\) is zero, this chart is impossible. Both literal outsider values occur in rows 2,3 and the mate is later than five, using the separate repeated-fourth/fifth exclusion. This does not exclude nonzero pooled \(Kh\), STAR, or unrestricted width fifteen.

Use \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ h=Lg,\ K=qM\), and the true saturated rooted flags \(E_i,F_i\). The established \(2+1\) statements supply \(qG=0,\ KG=0\), Gaussian \(\gamma\), and four terminal active Gaussian rows with distinct nonzero \(K\)'s (all three physical outsiders are dead here). Write \(y,z\) for the two original normalized AP outsiders and \(\xi=\alpha/\gamma\in\{y,z\}\), \(Q=(X-y)(X-z)\), \(U=Q/(4u^2)\) for the true initial quadratic fit. The actual binary AP first-five lemmas give the genuine \(j=-M(g-U(X)\mathbf1)\) and \(F_4=\operatorname{span}(g,h,Xh,j)\) with full first-four \(V\). Physical rows 4,5 have distinct Gaussian clocks \(v,w\), are clean, and have nonzero \(h_4,h_5\); their true \(j/h\) values \(J(v),J(w)\) are those of the old exact AP fit. All these are local literal first-five claims. At each initial outsider \(j=0\) and \(h\ne0\).

#### Ordinary signed pooling pays exactly one dirty row

Pooled \(K=0\) on all seven numerical labels by the actual degree-six cardinals. The singleton has zero \(K\); the two physical \(K\)'s at \(\alpha\) are opposite. The row \(K\operatorname{diag}h\) annihilates \(E_4\) by the true grade-three product. With the prescribed zero \(\alpha\)-pool, its five pure marks therefore kill every Gaussian \(Kh\)-pool. Also \(q\operatorname{diag}h=K\ell(X)\) for an affine \(\ell\), because it annihilates \(E_6\) and \(K,KX\) are independent in that two-dimensional annihilator by distinct true terminal nonzero \(K\)'s. Thus every Gaussian \(qh^2\)-pool vanishes. The first \(qh\) pools vanish by the ordinary marks on the five individually weighted labels (all outsiders are dead).

Two or fewer active sites at a positive Gaussian pool then all have \(h=0\), by the signed first/second moment argument. If \(\ell\ne0\), at least three of the four distinct terminal Gaussian \(K\)-reads would have nonzero \(h\), and their Gaussian labels would cost three active clean sites each. Add a clean pair for the remaining terminal group and a clean site from the fifth positive Gaussian pool, giving at least twelve clean Gauss. This contradicts the dirty first Gaussian \(g_1=1/2\) among only twelve Gaussian physical stages. So \(q\operatorname{diag}h=0\), and every active \(h\) is zero.

Each minimal terminal clean pair then has both \(h=0\), by its active terminal zero-\(h\) read, opposite \(K\)'s and pooled \(Kh=0\). A clean singleton at the other Gaussian label has \(h=0\) by positive mass. Each \(h\)-visible Gaussian label costs an extra clean site above the baseline nine. There are at least two visible labels, exactly \(v,w\) if there are just two extras, by the already paid local fourth/fifth reads. As all dirty sites are at the Gaussian clock 1 and row one is dirty, there are at most eleven clean Gaussian sites, hence exactly two extras and exactly one dirty site. The only visible Gaussian labels are \(v,w\); all three physical outsiders are clean.

The clean restriction of \(F_5\) has dimension at most five (a nonzero dirty-only \(g\) belongs to \(F_5\)). Its actual bank
\[
 {\cal B}=\operatorname{span}_{\rm clean}\{h,Xh,X^2h,P_{\rm G}(X)\mathbf1\}
\]
has dimension four by the old 50 signed exterior norms, using the original two outside \(h\)-reads and the visible Gaussian \(v,w\). Here \(P_{\rm G}(X)\mathbf1\in F_5\) is the true Gaussian hull, by its five zero pooled pure marks. The extra mate does not invalidate independence on the original witnesses.

#### Terminal non-invariance still holds if fifth-last is the dead mate

In this dead-pair chart \(E_5\) cannot be \(X\)-invariant. If fifth-last is Gaussian, use the old terminal-five gate (it allows a dead fifth). Otherwise fifth-last is the dead \(\alpha\) mate, because the singleton is early. If \(E_5\) were invariant, its annihilator would contain every numerical restriction of \(K\) by polynomial label interpolation. The four disjoint nonzero Gaussian restrictions from the true terminal four already span its dimension four. Thus \(K\) at the dead outsider would be zero. The actual raw fifth comparison with that consecutive active suffix then forces \(\lambda(1)=\lambda(\widehat x)=\lambda(\widehat x^2)=\lambda(\widehat g)=0\) (the Gaussian reverse first-third calibration has \(\widehat\kappa\ne0\)). The genuine reverse \(V\) kills all later taps, so this weight-zero stage would delete, contrary to the unconditional fifteen-stage floor. No reverse ordinary order is assumed.

Whenever the actual clean image of \(F_5\) is shown to be \(X\)-invariant below, it lifts to \(F_5\) itself: for each \(F_5\) column choose a lift of its marked clean image, and their difference is supported at the sole dirty row, hence a multiple of \(g\in F_5\). The true decomposition \(E_5=\mathcal P_4(x)+F_5\) and degree-five hull \(P_{\rm G}\in F_5\) then imply the forbidden invariance of \(E_5\).

#### Equal h across the dead mate

If the two \(\alpha\) reads of \(h\) are equal, \({\cal B}\) is exactly \(h\mathcal P_3(x)\) on clean sites: only the four labels \(y,z,v,w\) support \(h\), and \(P_{\rm G}/h\) fits one scalar at each exterior label (zero on the visible Gaussian labels). Both support and dimension are four, so this bank is \(X\)-invariant. If clean \(j\) is outside it, \({\cal B}+\mathbb R j\) fills the actual clean \(F_5\) by the dimension bound. Since \(Xj\in F_5\), this clean image would be invariant, contradiction. Hence \(j\) is proportional to \(h\) on every such label, and zero elsewhere among clean sites.

If row six is the repeated outside \(\xi\), its \(g,h,j,x\) and therefore all \(E_4\) reads match its earlier actual row (here the earlier and later \(j\)'s both vanish by that proportionality). If row six is Gaussian, use the old literal AP input \(h-R_3(X)\mathbf1-2(h_1-R_3(1))g\), with \(R_3\) interpolating the genuine \(h\)-reads at \(y,z,v,w\). It has zero first-five reads, so its actual sixth strict read is zero. The existing nonzero fifth-to-sixth \(\mu R_3\) units force this clean Gaussian sixth to be \(v\) or \(w\), because \(F_4\) is zero on the other clean Gaussian labels. At its earlier copy the actual strict read and model give the same nonzero error. On that label \(F_4\) scales with \(h\), so the sixth \(h\)-read matches, and \(j\) matches also. In either case the true \(N E_3\) targets agree by the matching \(E_4\), and the actual first-five \(E_3\) evaluation has rank five (pure cubics separate the four clean labels \(y,z,v,w\), and \(g\) selects row one). This gives an actual padded strict duplicate at six.

#### Unequal h across the dead mate

Now the zero \(\alpha\) \(Kh\)-pool and opposite \(\alpha\) \(K\)'s force those \(K\)'s individually zero. The row \(K\operatorname{diag}j\in\operatorname{Ann}(E_3)\) has only Gaussian possibly nonzero pools. The nonterminal Gaussian label has zero \(Kj\)-pool: if it is a singleton its \(K\) is zero; if it is visible and has the one available extra site at that label, its nonzero \(h\) is at a dead site and \(Kh=0\) and pooled \(K=0\) kill both \(K\)'s. Thus the four pure marks kill every pooled \(Kj\). The genuine degree-four \(qj\) also has every Gaussian pool zero by cardinal marks.

At minimum groups, the opposite \(K\)'s (pair) and then positive \(q\)-pool force \(j=0\), or the singleton mass does this directly. At a visible terminal triple with one active site, its active \(j=0\) and a common nonzero \(K\)-row on two dead sites makes \(j\) proportional to \(h\). With two active sites, the sole dead nonzero \(h\) kills its \(K\); the opposite active \(K\)'s and positive \(q\)-pool zero the active \(j\)'s. Three active would not be visible because all active \(h\)'s are zero. A visible nonterminal pair has one active and one dead, and its active \(j=0\) by positive mass. Thus the actual clean Gaussian \(j\) is proportional to \(h\) at \(v,w\) and zero elsewhere.

The chosen clean space \(W=h\mathcal P_3(x)+\mathbb R P_{\rm G}\) now has dimension **five**, since equal \(P_{\rm G}\ne0\) at the two \(\alpha\) sites cannot be represented by their unequal \(h\)'s at one label. It is exactly the space with an \(h\)-line at each of the two visible Gaussian labels, zero at every other Gaussian label, and arbitrary values on the three clean outside sites (ambient dimension five). It is therefore \(X\)-invariant and contains the chosen bank \({\cal B}\) and the actual clean \(j,Xj\). If either \(j\) or \(Xj\) lies outside \({\cal B}\), then the actual clean image of \(F_5\) **equals \(W\)** by dimension, giving the forbidden invariance. No assertion of equality with \(W\) is made in the remaining case.

If both lie in \({\cal B}\), write \(j=hR_2+cP_{\rm G}\) and \(Xj=hS_2+dP_{\rm G}\) on clean sites, with scalar quadratics \(R_2,S_2\). Subtract the two same-clock \(\alpha\) reads using their unequal \(h\); since \(Xj=\xi j\) there this gives \(S_2(\xi)=\xi R_2(\xi)\). The original clean \(\alpha\)-read has \(j=Xj=0\) and \(P_{\rm G}(\xi)\ne0\), hence \(d=\xi c\). Let \(B_{\rm G}\) be the affine interpolation of \(P_{\rm G}/h\) at the original \(y,z\). The zero \(j,Xj\) reads at those two sites imply \(R_2=r Q-c B_{\rm G},\ S_2=s' Q-d B_{\rm G}\). The literal Gaussian fourth/fifth ratios \(J(v),J(w)\) then require
\[
 (v-\xi)J(v)=(s'-\xi r)Q(v),\qquad
 (w-\xi)J(w)=(s'-\xi r)Q(w).
\]
Consequently \((v-\xi)J(v)Q(w)-(w-\xi)J(w)Q(v)=0\). The 200 exact quadratic norms for all actual Gaussian roles (including both possible outside \(\xi\)'s) are nonzero, with no inverse of an exterior contrast. This closes the unequal-\(h\) branch.

### Dead binary double-plus-singleton with nonzero pooled Kh: two dirty sites

**Result.** Suppose a real strict fifteen-stage SDIRK tableau has ordinary rooted order at least ten, exactly five nonzero Gaussian pools, and three physical outsiders on a doubled numerical label \(\alpha\) and a singleton \(\beta\). Assume the actual first-three parameter \(\kappa=0\), both individual weights at \(\alpha\) are zero, \(g_i\in\{0,1/2\}\), pooled \(Kh\) at \(\alpha\) is nonzero, and there are two dirty sites. This is impossible in STAR and AP. The one-dirty branch, zero pooled \(Kh\) and the unrestricted interval are not covered by this proof.

Use \(L=A/\gamma,\ N=L-I,\ X=\operatorname{diag}(L\mathbf1),\ Y=\gamma^{-1}I-X,\ M=XL-LX-L^2,\ K=qM,\ g=Lx-x^2/2,\ h=Lg\). The existing \(2+1\) terminal and early-census results give \(qG=KG=0\), Gaussian \(\gamma\), dead exterior sites, the literal \(y,z\) outsiders in rows 2,3, and Gaussian fourth and fifth clocks \(v,w\) (all-three-early zero-\(\kappa\) is separately excluded). The physical mate at \(\alpha\) may still occur anywhere after fifth consistent with the prior terminal results. Write \(\xi=\alpha/\gamma\); the outside numeric labels are \(y,z\). The \(\kappa=0\) true support identity gives \(x_i=1\) at dirty sites. Use the existing literal binary \(F_4=\operatorname{span}(g,h,Xh,j)\) with \(j=N^2g\) in STAR and \(j=-M(g-U(X)\mathbf1)\) in AP. Both actual \(j\)'s vanish on the first three and have \(j_4\ne0\) at the clean fourth, a Gaussian. Both initial outside \(h\)'s are nonzero. The statements in this paragraph about \(F_4\) and rows 1–5 use the original binary local calculations, not their singleton-based signed counts.

#### The five signed pairs give one actual affine ratio

All seven pooled \(K\)'s vanish by the degree-six physical cardinals. In particular \(K_\beta=0\), and the two \(K\)'s at \(\alpha\) are opposite. Define \(\tau_i\) to be the pooled \(Kh\) at each of the five Gaussian normalized labels and at \(\xi\), six labels in all. The genuine grade-three product gives \(\tau\) five zero pure marks, because \(K\) annihilates \(E_7\). Nonzero \(\tau_\xi\) therefore makes every \(\tau_i\ne0\): any missing entry would leave at most five nonzero coordinates in a five-mark Vandermonde. At each Gaussian label this requires at least two clean sites with nonzero \(K\), since \(KG=0\) and the local \(K\)-pool is zero. The two dirty sites are Gaussian and leave exactly ten clean Gaussian sites, so there are five exact clean pairs, each \(h\)-visible. At the two copies of \(\alpha\), both \(K\)'s are nonzero. No sign of an individual output weight is asserted.

Let \(\sigma_i\) be the pooled \(Kj\) at the same six labels. The true grade-four product gives four zero pure marks. The two independent vectors \(\tau\) and \(x\tau\) (where \(x\) denotes the six ordered labels componentwise) form a basis of this six-label four-mark nullspace. Hence there is an affine \(A\) satisfying \(\sigma_i=A(x_i)\tau_i\). Set \(J=j-A(X)h\in F_4\). Its Gaussian \(q\)-pools vanish by the genuine grade-four product and the degree-four cardinals on **nonzero-weight labels**, since these are exactly the five Gaussians; the dirty sites have weight zero. Its \(K\)-pools vanish at every label by definition of \(A\). The two rows given by \(q,K\) on each Gaussian clean pair are independent: \(q\)'s sum is its positive pool, while the \(K\)'s are nonzero opposites. Thus \(J=0\) individually on all ten clean Gaussian rows. The two \(J\)-reads at \(\alpha\) agree because its two \(K\)'s are nonzero opposites. These are actual pair equations, including a possibly zero individual Gaussian weight.

#### The two dirty rows force the exterior scalar comparison

Write \(P_{\rm G}(X)=P(\gamma X)\) for the Gaussian hull. It is a true \(F_5\) column, by the five pure marks of the degree-five zero nodal polynomial. The clean bank \(h\mathcal P_2\) has dimension three by the five visible Gaussian labels and intersects the profiles supported on outsiders trivially. The three genuine \(F_5\) columns \(P_{\rm G},J,XJ\) are clean-exterior-only and constant on the doubled fibre. They span both clean exterior directions: \(J\) is nonzero on at least one of \(y,z\), since \(J(y)=J(z)=0\) at their original reads would give \(A(y)=A(z)=0\), and \(A=0\) contradicts \(j_4=A(v)h_4\ne0\). If \(J\) is not proportional to \(P_{\rm G}\) then they already give both directions. Otherwise \(J\) is a nonzero multiple and \(XJ\) separates the two distinct exterior labels. Thus the clean image of the six-dimensional \(F_5\) has rank five; its kernel is exactly \(\mathbb Rg\). In particular \(GE_3\subset F_5\) is dirty-supported and has rank one. Since \(gh\in GE_3\), the two dirty \(h\)'s agree and are \(1/2\).

The two dirty \(j\)-reads must differ. The old paid separator is the six-row basis \((q\mathcal P_3(Y)+\operatorname{span}(K,KY))M\) of \(\operatorname{Ann}(E_4)\): the four pure preimages are independent modulo \(\operatorname{Ann}(E_6)\) by the Gaussian scalar Gram; the last two are independent by the nonzero distinct \(K\)-labels; \(M\) is invertible and the six inclusions are precisely the true degree-at-most-nine word pairings. Every preimage is zero on both dirty sites by \(qG=KG=0\). No nonzero annihilator can be supported on the dirty sites: multiplying that row by the lower-triangular \(M^{-1}\) at its last nonzero index gives a nonzero preimage entry there. Thus \(E_4\) distinguishes the two sites; its pure reads and \(g,h,Xh\) agree, leaving different \(j\). This uses the genuine \(F_4\), not a comparison between numerical labels with no tap identity.

Choose affine \(r\) and scalar \(c\), not both zero, with \(rJ+cP_{\rm G}=0\) on \(y,z\). This vanishes on every clean row, including both \(\alpha\) copies, and belongs to \(F_5\). It is a multiple of \(g\). Subtract its two actual dirty reads: \(g,h,x\) agree and \(j\) differs, so \(r(1)=0\). Moreover \(r\ne0\) since \(P_{\rm G}\) is nonzero on the outsiders. Thus \(r\) is a nonzero multiple of \(X-1\); from \(J(y)=-A(y)h_y,\ J(z)=-A(z)h_z\) at the original outside reads,
\[
           P_{\rm G}(y) A(z) h_z(z-1)-P_{\rm G}(z) A(y)h_y(y-1)=0 .
\]
This cross uses no inverse of \(J\), even when one exterior read is zero.

#### Literal fifth fit and exact guards

AP has distinct clean Gaussian \(v,w\), both \(h\)'s nonzero, by the old literal binary fifth solve; use exactly its shared fifth \(j_5,h_5\) formula. STAR fifth is clean: if dirty, its \(x,g,h,d\) would match row one by the newly proved equality of the dirty \(h\)'s, and the actual \(V\) four-tap solve would copy a padded strict row. At Gaussian \(v\ne w\) the old true phase \(N_{54}(3v-2w-1)=0\) has nonzero second factor, including \(v=1\); the receipt also checks it. Therefore \(N_{54}=0\) and \(h_4,h_5=3m(v)/4,3m(w)/4\), \(j_4,j_5=-U(v)/2,-U(w)/2\) with the actual STAR \(U=(-X^2+4X-2)/2,\ m=\mu U\). For \(v=w\ne1\) the phase still earns \(N_{54}=0\), yielding a padded strict duplicate. For \(v=w=1\) the actual \(h,j\) rows have determinant \(5N_{54}/32\). If the tap is zero the rows are a duplicate; otherwise the determinant contradicts the Gaussian pair identity \(j=A(1)h\) on both sites. Thus \(v,w\) are distinct and the true affine polynomial \(A\) is the interpolation of \(j_4/h_4,j_5/h_5\) at \(v,w\). No presumed relation on other Gaussian reads is used to determine these two physical ratios.

At the split simple Gaussian place 211 both real conjugate AP or STAR orientations are represented by the existing unramified quadratic algebra \(s^2=2\). The actual roles use all five nonzero Gaussian diagonals and their ordered distinct \(v,w\), including \(1\). The monic Gaussian polynomial after unit-leading normalization has five distinct reductions, so each actual triple of Gauss roles reduces to a tested triple at one common place. The nonzero \(U\), fourth/fifth fit denominators and \(h\), clock differences, and STAR phase are units wherever inverted; the code checks inverses in that quadratic algebra, plus the explicit nonzero hull and phase. The displayed exterior scalar has 100 AP and 100 STAR nonzero multiplication norms. Thus it cannot vanish at an actual role without any integrality premise on an unknown stage weight, tap, or \(h\)-pool.

### Exact reproduction

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-both-early-star-repeat
python -B sdirk10-five-gauss-width15.py --double-single-outsider-both-early-ap-repeat
python -B sdirk10-five-gauss-width15.py --double-single-outsider-dead-binary-ap-zero-kh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-dead-binary-nonzero-kh-two-dirty
```

The nonzero-\(\kappa\) tests separate the two possible repeat positions and retain the actual local rank-drop branches. The dead-pair modes use the same AP coefficient provider. The first dead-pair mode checks 200 norms at split prime 211 with products 99/124/178/142/125. The second checks 100 AP and 100 STAR norms at the same prime, with products 38/107/105/27/36 and 103/154/96/201/113. All 37 earlier modes preserve stdout, stderr, and exit status; the three initially integrated new modes also preserve their outputs when the fourth is added. These are exact arithmetic tests supporting written proofs, not Lean certificates.

## Nonbinary zero-kappa STAR with a dead doubled outsider: nonzero Kh

**Result.** In real strict width fifteen, ordinary rooted order at least ten, with exactly five nonzero Gaussian pools and three physical outsiders at a doubled label \(\alpha\) and a singleton \(\beta\), the remaining nonbinary \(\kappa=0\) STAR chart with a dead doubled pair and nonzero pooled \(Kh\) at \(\alpha\) is impossible. This proof concerns the already reduced nonbinary rank-two shape, not binary one-dirty, an AP extrapolation, or an unrestricted stage bound.

Use \(L=A/\gamma,\ N=L-I,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ M=XL-LX-L^2=-I+[X,N]-2N-N^2\), \(K=qM,\ g=Lx-x^2/2,\ h=Lg,\ \mu=J-I\), with \(J\) integrating scalar polynomials from zero. The proved zero-\(\kappa\) census has literal rows 2,3 at \(y,z=2\pm\sqrt2\), the mate after row five, all three exterior weights individually zero, Gaussian \(\gamma\), and \(qG=KG=0\). The prior nonbinary rank-two STAR reduction gives row 1 at \(1\) with \(g_1=h_1=1/2\), row 4 at \(1\) with \(g_4=c\notin\{0,1/2\}\), \(h_4=2c-1/2\), and row 5 clean at \(1\) with \(h_5=-5/16\). The earlier exterior reads are \(h_y=(y-1)/2,\ h_z=(z-1)/2\).

Let \(W=g^2-g/2\). Its genuine \(F_4\) bank is \(g,W,h,Xh\), and \(g,W\) are independent on rows 1,4. The degree-six cardinals give zero pooled \(K\), including zero at the literal singleton. The five pure marks of \(K\operatorname{diag}h\in\operatorname{Ann}(E_4)\) imply, from its nonzero \(\alpha\)-pool, that all five Gaussian \(Kh\)-pools are nonzero. Each Gaussian label needs at least two clean sites with nonzero \(K\), by \(KG=0\) and its zero pooled \(K\). There are twelve Gaussian physical sites, with rows 1,4 already dirty, so these are the only dirty rows. Each Gaussian label has a clean nonzero \(h\)-read. The two \(K\)'s at \(\alpha\) are nonzero opposites and its two actual \(h\)'s are different. The genuine \(F_5=ME_3\) has dimension six and contains the independent dirty-supported \(g,W\). Its clean restriction therefore has dimension four and equals
\[
        h\mathcal P_2(x)+\mathbb R P_{\rm G}(X)\mathbf1,\qquad P_{\rm G}(X)=P(\gamma X).
\]
These four columns really are independent: three of the five \(h\)-visible Gaussian labels determine the degree-at-most-two coefficient of \(h\), and \(P_{\rm G}\) vanishes there but not at either outsider. The Gaussian hull is a true \(F_5\) column by its five zero pure marks, not a zero-order surrogate.

### The actual first six and the clean-row phase

Put \(U=(-X^2+4X-2)/2,\ T=(X-1)(X^2-4X+2),\ m=\mu U,\ f=g-U(X)\mathbf1,\ r=h-g-(X-1)\mathbf1/2\). Continue the true nonbinary \(Mf=-W/c,\ Nr=(W/c-f)/2\). From the actual \(Nf=-m(X)\mathbf1+4h/3-8g/3\) and \(Xg=g\) we have \(Nf=(X-5I)f/3+4r/3\) and \(Xf=f+T(X)\mathbf1/2\). Applying \(N\), then using the literal formula for \(Mf\), eliminates \(N^2 f\) and gives
\[
 NT(X)\mathbf1=(3X-5I)Nf/2-f/2+W/(2c).
\]
Indeed \(N^2f=NT/6-4Nf/3+2W/(3c)-2f/3\), whereas \(Mf=(X-3I)Nf-NT/2-f-N^2 f\). In particular on every clean row,
\[
                     (NT)_i=(\mu T)(x_i)+B_1(x_i)h_i,\qquad B_1(X)=2X-10/3 .
\]
The scalar identity used here is \(\mu T=U/2+(5-3X)m/2\). All pure polynomial inputs in operator equations denote their actual evaluated columns.

The first-five \(E_3=\mathcal P_3(x)+\operatorname{span}(g,h)\) evaluation has rank five: pure reads detect the three different labels \(1,y,z\), and the three actual reads of \((1,g,h)\) at clock \(1\) are independent because the two dirty \(g\)'s differ and the fifth clean point \((0,-5/16)\) is off the line \(h=2g-1/2\). The first five \(T\)-reads are zero, so the true strict \((NT)_6\) is zero. If row 6 were the outside mate, equality of the numerical \(x\) and nonzero \(B_1(y),B_1(z)\) would force its \(h\) to equal the original outside read, contrary to nonzero pooled \(Kh\). If it were at Gaussian \(1\), it would have the same clean \(h_5\) by that same formula at \(1\) (where \(B_1(1)=-4/3\)). Then the true \(F_4\) bank \(g,W,h,Xh\) and all pure \(E_4\) reads agree with row 5. The true \(N E_3\) targets agree, and the actual first-five rank-five solve gives a padded strict duplicate, forbidden by contraction against the unconditional width-fifteen floor. Thus \(t=x_6\) is Gaussian and different from \(1\). Its actual \(h_t=-(\mu T)(t)/B_1(t)\) is nonzero by the paid scale units. Since the genuine \(T\in E_3\) is zero on the first five and nonzero at \(t\), the literal first-six \(E_3\) evaluation is now invertible (dimension six).

### Two genuine fits at the seventh

Set \(S_t=(X-t)T\). Its actual reads are zero through six, so \(N S_t\) reads zero at row seven as well. The true \(F_5\) columns \(MT\) and \(NS_t-(\mu S_t)(X)\mathbf1\) have clean restrictions \(h\mathcal A_t+c_A P_{\rm G}\) and \(h\mathcal B_t+c_B P_{\rm G}\), respectively, with \(\mathcal A_t,\mathcal B_t\) quadratic or lower. Determine the actual fits at the four clean roles \(y,z,1,t\), using their true \(h\)'s. The \(MT\) values are \(0,0,0,-T(t)\), by the first nonzero \(T\)-read and the actual negative diagonal of \(M\). The values of the second column are \(-\mu S_t\) at the same four roles, by strictness. These determine both fits uniquely: interpolate the two exterior ratios and solve the remaining two Gaussian equations in the coefficient of \(Q=(X-y)(X-z)\) and that of \(P_{\rm G}\); the proved nonzero determinant is replayed on every \(t\). No assumption is made about the actual seventh defect or taps.

If row seven has label \(y,z,1,t\), compare \(N S_t=0\) there and at the earlier actual clean row at that label. It gives \(\mathcal B_t(x_7)(h_7-h_{\rm old})=0\). All 80 norms of these coefficients are nonzero. At an outside repeat this contradicts the \(\alpha\)-contrast. At either Gaussian repeat the clean \(F_4\) profile and the pure profiles agree, so the shared \(N E_3\) targets and the actual first-six rank-six solve give a forbidden padded strict duplicate.

Otherwise \(s=x_7\) is a fresh Gaussian label different from \(1,t\). The only possible strict predecessor read of \(T\) is at row six, and \(N^2T\) is zero through seven. Consequently the actual strict commutator gives
\[
          (MT)_7=(s-t-2)(NT)_7-T(s).
\]
The sign and \(-2\) are from \(XN-NX\) on the single actual predecessor \(t\) and the \(-2N\) in \(M\). With \(P_{\rm G}(s)=0\), the two fits require
\[
 \begin{split}
  h_7\big(\mathcal A_t(s)-(s-t-2)B_1(s)\big)&=(s-t-2)(\mu T)(s)-T(s),\\
  h_7\mathcal B_t(s)&=-(\mu S_t)(s).
 \end{split}
\]
Cross without dividing by either coefficient or \(h_7\). The required cross is nonzero in all 60 exact norms. This exhausts every actual seventh role, including a dead mate in row seven.

### Exact reproduction

Run `python -B sdirk10-five-gauss-width15.py --double-single-outsider-dead-nonbinary-star-nonzero-kh`. The shared runner checks 20 scale units, 20 fit units, 80 repeats, and 60 fresh seventh-stage comparisons at split prime 211. This removes only the nonbinary high-pool STAR branch stated above.

## Dead binary double-plus-singleton, one dirty site and nonzero pooled Kh

**Result.** In a real strict fifteen-stage SDIRK tableau of ordinary rooted order at least ten with five nonzero Gaussian pools and three physical outsiders on two labels (a doubled clock \(\alpha\) and singleton \(\beta\)), suppose the true \(\kappa=0\) opening has \(g\in\{0,1/2\}^{15}\), both \(\alpha\) weights zero, nonzero pooled \(Kh\) at \(\alpha\), and exactly one dirty site. This is impossible in AP and STAR. Only the established \(2+1\) chronology is used. The zero-\(Kh\) branch and unrestricted stage bound are not inferred.

Normalize \(L=A/\gamma,\ N=L-I,\ X=\operatorname{diag}(L\mathbf1),\ g=Lx-x^2/2,\ h=Lg,\ M=XL-LX-L^2,\ K=qM\), and \(\mu=J-I\) for the scalar primitive \(J\). Use the actual rooted flags. The old zero-\(\kappa\) census and dead-pair terminal result give \(qG=KG=0\), all exterior weights zero, literal outsiders \(y,z\) in rows 2,3 and their mate after row five, and the noncentral Gaussian \(\gamma\) by the genuine centered reflected terminal triple. The first row is the sole dirty row at \(1\), \(g_1=h_1=1/2\). Put \(P_{\rm G}(X)=P(\gamma X)\); its pure column lies in true \(F_5\). The actual local binary bank is \(F_4=\operatorname{span}(g,h,Xh,j)\), with STAR \(j=N^2g\) and AP \(j=-M(g-U(X)\mathbf1)\), \(U\) the literal initial quadratic. Both \(j\)'s vanish on the first three and have nonzero \(j_4,h_4\) at the clean Gaussian fourth. AP has distinct Gaussian fourth/fifth \(v,w\), clean both with nonzero \(h\), by the old actual fifth response. STAR here is also clean at fifth. Its phase \(N_{54}(3v-2w-1)=0\) gives the same old distinct-\(v,w\) response \(h_i=3(\mu U)(x_i)/4,\ j_i=-U(x_i)/2\) at \(i=4,5\); a same value other than \(1\) gives a padded duplicate. Keep \(v=w=1\) separately below. The initial \(h_y,h_z\) are the old literal nonzero values, not presumed equal.

### Signed common geometry

Pooled \(K=0\) at every label by seven degree-six cardinals, so \(K_\beta=0\) and the two \(\alpha\) coefficients are opposite and nonzero. The pooled row \(\tau=Kh\) on the five Gaussian labels and \(\xi=\alpha/\gamma\) has six nonzero entries: its five marks vanish, and a zero entry would leave a square or smaller Vandermonde. Thus each Gaussian label has two clean sites with nonzero \(K\); each label is \(h\)-visible. There are eleven clean Gaussian sites, so exactly one group has a triple, at a label \(\rho\), and the other four are pairs. The four paid pure marks of the pooled \(Kj\) on these six labels put it in \(\operatorname{span}(\tau,x\tau)\), since those two independent rows are a basis of the four-mark nullspace. Write \(A\) for the resulting affine coefficient and \(Z=j-A(X)h\in F_4\). Every \(KZ\)-pool is zero, and the Gaussian \(qZ\)-pools are zero by the paid pure marks (only five numerical labels have individual weights). On each Gaussian pair, independent signed rows \(q,K\) force both \(Z=0\); the first has positive sum and the second is nonzero with zero sum. The two physical \(Z\)-reads at \(\xi\) agree. Keep the following two cases distinct.

* If \(Z=0\) on all Gaussian cleans, the true clean \(F_5\) image is \(h\mathcal P_2\) plus both pure exterior label directions. Indeed \(Z\) is nonzero on at least one exterior label: its actual first \(y,z\) values are \(-A(y)h_y,-A(z)h_z\), and if they both vanish then \(A=0\), contrary to \(j_4=A(v)h_4\ne0\). Either \(P_{\rm G},Z\) span both exterior directions, or their nonzero common line and \(XZ\) do. Add \(h\mathcal P_2\), independent on the Gaussian sites. The resulting five-dimensional restriction is full since dirty-only \(g\in F_5\).
* If \(Z\ne0\) on the clean Gaussian triple \(\rho\), the same dimension argument makes the genuine clean \(F_5\) image exactly \(h\mathcal P_2+\mathbb R P_{\rm G}+\mathbb R Z\). Independence follows on the four Gaussian pairs with \(Z=0\) and \(h\)-visibility, then on the triple and the exterior. Since \(XZ\in F_5\), those four visible pairs force the quadratic coefficient of \(h\) in \(XZ\) to vanish after subtracting a multiple of \(Z\). A nonzero triple read fixes that multiple to \(\rho\), so \((X-\rho)Z=\chi P_{\rm G}\) on all cleans. Thus at \(y,z\) the affine \(A\) is a scalar multiple of the interpolation of \(P_{\rm G}(x)/((\rho-x)h_x)\).

In the second case \(q\operatorname{diag}Z=0\) **pointwise**. This row is a true annihilator of \(E_5\) (grade-four zero-model product) and is supported on the triple only. The three actual triple reads of \(1,h,Z\) are independent: apply \(q\) to eliminate the constant coefficient in a dependence, \(K\) to eliminate the \(h\)-coefficient using \(Kh\ne0,\ KZ=0\), then use \(Z\ne0\). The annihilator row on that triple must therefore vanish. Also \(q\operatorname{diag}h=K\ell(X)\) for an affine \(\ell\), since \(K,KX\) are the genuine two-dimensional \(\operatorname{Ann}(E_6)\) basis. At the dead \(\alpha\) copies with nonzero \(K\) we get \(\ell(\xi)=0\). If \(\ell\ne0\), it does not vanish at a Gaussian label, and every nonzero Gaussian \(K\) is therefore on an individually active site. The pairs are twice active and the triple has exactly two active, one dead site (the nonzero \(Z\) needs a dead site). If \(\ell=0\), active \(h,Z\) both vanish. The triple then has exactly one active site: with two active the only dead one would have \(Z\ne0\), then \(KZ=0\) would kill its \(K\) and hence its \(Kh\)-pool. On the two dead triple sites \(h,Z\) are independent because \(KZ=0\), \(Kh\ne0\), \(Z\ne0\). These are signed statements, not positivity of individual weights.

### Distinct Gaussian fourth and fifth: one repeated three-row test

Here \(v\ne w\) and both clean \(h\)'s are nonzero. In the triple-\(Z\) case \(\rho\notin\{v,w\}\) would give both true \(j/h\) ratios equal to \(A(v),A(w)\), incompatible by the exact exterior cross with the affine interpolation above. Thus \(\rho=v\) or \(w\). Write \(o\) for the other of these two clocks. The actual ratio \(j_o/h_o\ne0\) fixes the proportionality factor of \(A\); the replay checks its interpolation denominator and that the original \(\rho\)-read has \(Z\ne0\). Therefore that read is dead, and in the \(\ell\ne0\) case it is the only dead clean Gaussian site. In the all-Gaussian-\(Z\)-zero case, \(A\) is simply the affine interpolation of the two actual \(j/h\)'s.

Let \(R_3\) be the actual cubic interpolant of \(h\) at \(y,z,v,w\); set \(\phi=h-R_3(X)\mathbf1-2(h_1-R_3(1))g\), with model \(-R_3\). It is a true first-five null, and those five reads of \(E_3\) have rank five (pure cubics distinguish the four distinct clean labels and \(g\) distinguishes the initial dirty row). Write \(D=\mu R_3\). The true \(N\phi\) error in \(F_4\) gives, on clean sites,
\[
                     N\phi=-D+B_0(X)h+d_0 Z .
\]
Indeed fit it first as \(-D+C(X)h+d_0j\), where \(C(y)=D(y)/h_y,\ C(z)=D(z)/h_z\) from the two original zero strict reads, and \(d_0=(D(v)-C(v)h_v)/j_v\) from row four. Then \(B_0=C+d_0A\) is affine. This uses the true first-four \(j_v\ne0\). No guessed later tap is used.

At literal row six the strict \(N\phi=0\). At a mate the same \(Z\) and the paid \(B_0(\xi)\ne0\) force equality of \(h\), impossible by the nonzero \(\alpha\) \(Kh\)-pool. At a Gaussian previous label with \(Z=0\) for both rows, the nonzero \(B_0\) forces equality of \(h\), then the full \(E_4\) profiles match and the actual first-five rank-five solve of \(N E_3\) produces a padded strict duplicate. Therefore \(t=x_6\) is fresh or is the special triple \(\rho\); the original non-special clean labels are never repeated at sixth.

At \(t\) with \(Z=0\), \(h_t=D(t)/B_0(t)\), and \(\phi_6=h_t-R_3(t)\ne0\) by the exact known-coefficient tests. This covers every non-special \(t\), and a special \(t=\rho\) if \(\ell\ne0\) (the only dead clean Gaussian was the early \(\rho\)). The remaining \(t=\rho,\ell=0\) must be the second dead \(\rho\) site: active sites have \(h=Z=0\), whereas \(D(t)\ne0\) by the same known coefficient guard. Its \(h,Z\) reads are independent of those at the original \(\rho\). Subtract the two actual \(N\phi=0\) comparisons, with \(d_0\ne0\) checked, to get
\[
         (h_6-h_{\rm old},Z_6-Z_{\rm old})
               =(h_6-h_{\rm old})(1,-B_0(\rho)/d_0).
\]
The difference \(h_6-h_{\rm old}\) is nonzero by independence. Since \(R_3(\rho)=h_{\rm old}\), this is precisely the paid nonzero \(\phi_6\). In every retained case the literal first-six \(E_3\) evaluation is invertible; this is a true chronology addition at row six, not a formal evaluation at a ghost label.

Put \(S=(X-t)R_3\). At row seven the actual \(N((X-t)\phi)\) and \(N^2\phi\) vanish by the literal first-six zeros of their inputs. Fit the three true \(F_5\) columns
\[
    M\phi,\qquad N((X-t)\phi)+(\mu S)(X)\mathbf1,\qquad
    N^2\phi+(\mu^2 R_3)(X)\mathbf1
\]
on the genuine clean bank of the relevant case. For the first column the actual values at the first five are zero and the sixth is \(-\phi_6\); for the others the actual values through six are \(\mu S,\mu^2 R_3\), respectively. In the Gaussian-\(Z\)-zero case the Gaussian parts have the form \(h\) times a quadratic obtained at the three true different labels \(v,w,t\). In the triple-\(Z\) case use the five readings \(y,z,v,w,t\) of \(h\mathcal P_2,P_{\rm G},Z\). If \(t=\rho\) is the second dead, subtract its original \(\rho\) row and divide by the genuine difference above: the fitting row is \((1,\rho,\rho^2,0,-B_0(\rho)/d_0)\), with targets \(-1,0,0\) for these columns. Thus the coefficients do not require knowing that dead \(h_6\). The five-by-five rank is an exact unit in every indicated fitted role. Denote the three Gaussian quadratic coefficients by \(M_2,B_2,C_2\) and the coefficients of \(Z\) by \(M_Z,B_Z,C_Z\) where present. The exterior directions in the all-Gaussian-\(Z\)-zero case are equal on the two \(\alpha\)-copies; in the other case \(P_{\rm G},Z\) are equal there as well.

At seventh, for any clean Gaussian \(s\), causality gives \(M\phi=(s-t-2)N\phi-\phi\) (only actual predecessor \(t\) has a possibly nonzero \(\phi\), and \(N^2\phi=0\)). Thus with \(\beta_s=s-t-2\) the paid equations are
\[
 \begin{split}
 h_s(M_2(s)-\beta_s B_0(s)+1)+Z_s(M_Z-\beta_s d_0)
       &=R_3(s)-\beta_s D(s),\\
 h_s B_2(s)+Z_s B_Z&=(\mu S)(s),\\
 h_s C_2(s)+Z_s C_Z&=(\mu^2R_3)(s).
 \end{split}
\]
For an outside mate, compare the second true fit with the earlier mate (all constants on its label agree except \(h\)); the \(B_2(\xi)\)-unit contradicts the nonzero \(h\)-contrast. In any repeated Gaussian role with \(Z=0\) also at the earlier stage, the \(B_2(s)\)-unit gives equal \(h\), and matching \(E_4\) with first-six rank six duplicates the old row. If \(t=\rho,\ell=0\), the two dead clean \(\rho\) sites have already occurred, so \(s=\rho\) is the only active one, \(h_s=Z_s=0\); the unit \((\mu S)(\rho)\) excludes it. If \(t\ne\rho,\ s=\rho\) in the triple-\(Z\) bank, the earlier actual \((h,Z)\) is a **known solution** of the three equations (they also hold on the earlier \(\rho\) row, with \(N\phi=M\phi=\phi=0\)). The three coefficient rows have rank two by the exact slope-minor test. Thus the old \(h,Z\) are forced, giving the same true \(E_4\) and a padded strict duplicate rather than an inconsistent augmented system. In any fresh remaining Gaussian role \(Z=0\); the first two equations crossed in \(h_s\) give the nonzero-tested scalar. This handles all distinct \(v,w\), for both \(\ell\) branches.

### Repeated STAR \(v=w=1\): one real parameter, then a true \(Nj\) read

Write \(l=N_{54}\ne0\); the old literal phase/fifth formulas give
\[
          (h_4,j_4)=(-1/2,-1/4),\quad
          (h_5,j_5)=(-1/2-3l/8,-1/4-l/2),
\]
with determinant \(5l/32\). This forces the triple-\(Z\) case \(\rho=1\). Put \(a=A(1)\). The affine exterior formula determines \(A=aA_*\) with \(A_*(1)=1\) by its nonzero normalization. In particular at the two clean unit-clock rows
\[
                   Z=(4/3-a)h+5/12 .
\]
Let \(T=(X-1)(X^2-4X+2)\) and \(B_1=2X-10/3\). The old true binary STAR identity on clean sites is \(NT=\mu T+B_1 h+j=\mu T+(B_1+A)h+Z\). On every Gaussian with \(x\ne1\), \(Z=0\). Any further clean site at \(1\) is active and has \(Z=0\): if \(\ell\ne0\), the determinant at 4,5 forces one dead and one active of the two initial rows and the remaining site is active; if \(\ell=0\), active sites have \(h=Z=0\), and the offset \(5/12\) makes this impossible for either 4 or 5. In particular in the nonzero-\(\ell\) case \(a\ne4/3\), by the actual earlier active read. This also explains when that further site has \(h=0\).

The first-five \(E_3\) has rank five (three pure labels, dirty \(g\), distinct clean \(h_4,h_5\)). Its null is \(T\). If sixth is Gaussian \(1\), \(NT=0\) gives either contradiction to \(\mu T(1)\ne0\) at \(h=Z=0\), or the same \(h\) as the earlier active \(1\) with \(Z=0\); this would duplicate it by \(N E_3\). If sixth is the \(\alpha\) mate, its nonzero \(h\)-contrast and the same \(Z\) give \(a=-B_1(\xi)/A_*(\xi)\). The exact mate guards include \(a\ne4/3\). Here first-six \(E_4\) has rank six: on the two \(\alpha\) copies \(h\) differs and \(Z\) is equal, and on the two clean unit-clock rows \(Z\) differs by \((4/3-a)(h_5-h_4)\ne0\); add the three pure labels and the dirty \(g\). A seventh at \(1\) again either contradicts the strict scalar or has the same \(h,Z\) as the earlier active unit clock. This time the true \(F_5\) and pure reads match, and \(N E_4\) on the actual first-six rank-six bank duplicates it. Thus the first non-\(1\) Gaussian \(t\) is either physical sixth or seventh (the latter only after an exterior mate). Its true \(h_t=-\mu T(t)/(B_1(t)+aA_*(t))\ne0\) since \(NT=0\) and \(\mu T(t)\ne0\). In the first case \(T\) adds the sixth true \(E_3\) detection; in the second it adds the seventh true \(E_4\) detection.

Define \(S_t=(X-t)T\). Fit the true \(F_5\) columns \(MT,\ NS_t-\mu S_t,\ N^2T-\mu^2 T\) as \(h R_2+cP_{\rm G}+dZ\) using the original two outside reads, the two clean unit-clock reads and the true \(t\)-read. These are, respectively, \(0,0,0,0,-T(t)\); the negatives of \(\mu S_t\); and the negatives of \(\mu^2T\) at those roles. Indeed the respective strict parts of the last two are zero there, and still zero at the row immediately following \(t\). Each fit is exact and affine in \(a\): if the common actual value at the two unit-clock rows is \(u_1\), then \(d=u_1/(5/12)\), \(R_2(1)=d(a-4/3)\); at the original outsiders use \(Z=-A h\); at \(t\) divide by \(h_t\), whose inverse is affine in \(a\) with the paid nonzero \(\mu T(t)\). Solving the remaining rank-four fit uses the same two-outside/two-Gaussian determinant, independent of \(a\). Call the respective quadratic coefficients \(M_2,B_2,C_2\).

In the immediate row after \(t\), a repeated \(t\) or \(1\) either contradicts \(\mu S_t\ne0\) at a zero-\(h,Z\) active \(1\), or gives the same \(h,Z\) as the earlier Gaussian clean site by \(NS_t=0\). Indeed \(B_2(t)h_t=-\mu S_t(t)\ne0\), and at \(1\) use the affine coefficient \(d(a-4/3)\) and the actual earlier active unit-clock site. Use \(N E_3\) and rank six when \(t\) is sixth, or \(N E_4\) and rank seven when \(t\) is seventh, the latter using the full matching \(F_5\). At an outside mate immediately after \(t\), both \(B_2(\xi)\) and \(C_2(\xi)\) would vanish by comparing \(h\)-contrasts at equal \(Z,P_{\rm G}\). Their padded affine determinant is nonzero. This mate is possible only when \(t\) is sixth.

For a fresh Gaussian \(s\ne 1,t\) immediately after \(t\), the actual \(Z=P_{\rm G}=0\) and true \(MT=(s-t-2)NT-T(s)\) give the single affine condition in \(a\)
\[
 U_s B_2(s)+(\mu S_t)(s)V_s=0,\quad
 U_s=(s-t-2)(\mu T)(s)-T(s),\quad
 V_s=M_2(s)-(s-t-2)(B_1(s)+aA_*(s)).
\]
Combining the twice-strict comparison with the shifted comparison gives the same cross, not an independent second condition. After a sixth mate \(a\) is already fixed as above, and all 96 cuts of this cross are nonzero. Otherwise \(t,s\) are physical 6,7. Its leading coefficient in \(a\) is a unit in every tested role; hence it fixes \(a\). Then the shifted primitive and the first sixth formula determine the actual \(h_s,h_t\), including the explicitly checked nonzero denominators.

Use a separate genuine \(Nj\) comparison at seventh. With \(p_0=5U/6-2(X-1)/3\), the true grade-three
\[
             \Psi=p_0(X)\mathbf1+\tfrac43 h-\tfrac{13}6g
\]
agrees with \(j\) on the literal first five: at \(y,z\) and dirty \(1\) it is zero, and at the two clean unit-clock rows it is \(4h/3+5/12\). Set \(\theta=(j_t-\Psi_t)/T(t)\); then \(\Psi+\theta T\) agrees through the sixth. On any clean row \(N\Psi=\mu p_0+4j/3-10h/9\), from the actual \(Nh=h-g+j,\ Ng=h-g\), the pure quadratic primitive, and \(Lx^2-x^3/3=2(g+h)/3\). Thus the actual \(Nj\) at sixth is \(N\Psi\), and at seventh it is \(N\Psi+\theta NT\). In the competing genuine \(F_5\) fit of \(Nj\), the original outside values are zero, and the unit-clock values are \(0,-l/4\) at 4,5, hence the affine function \((2/3)h+1/3\) of their actual \(h\)'s. This fixes \(d=4/5\) and \(R_2(1)=2/3+(4/5)(a-4/3)\); the true \(t\)-read completes the same paid fit. The seventh comparison \(Nj=h_s R_2(s)\) now fails in all 48 roles. It is independent of the unneeded \(l\) and compares actual chronological columns. This closes the final repeated STAR branch without counting a duplicate scalar cross as a second equation.

**Exact replay.** In the shared runner, assertion-enabled `--double-single-outsider-dead-binary-nonzero-kh-one-dirty` exit zero, empty stderr, stdout SHA `c78dd1242eced1f5578125d05e9421ccef44cbf0d09677e8bcd2c8f9fd133ddd`. One common split simple place \(1579\) for distinct and \(211\) for repeated; both have nonsquare 2 and the checked simple, nonzero Gaussian roots, so each normalized actual role and both real outsider orientations are covered at one place per comparison. All inverses and matrix pivots are units there. Each distinct AP or STAR Gaussian diagonal checks 100/200/220/1060/40/120/600 norms (signed exterior, row-six repeat slopes, full sixth rank, seventh repeat slopes, active special repeat, known-solution rank two, fresh cross); exact fitting elimination also guards the true banks. Repeated STAR checks 2/8/8/24/12/12 per diagonal. No actual unknown clock is reduced. These exact checks establish written narrowly scoped exclusions, not a Lean theorem or a new global bound.

## Dead binary zero-kappa STAR with zero pooled Kh at the double clock

**Result.** In real strict width fifteen, ordinary rooted order at least ten, with five nonzero Gaussian pools and precisely three physical outsiders on two labels, the zero-\(\kappa\) binary STAR chart with a dead doubled clock \(\alpha\) and zero pooled \(Kh\) at \(\alpha\) is impossible. This only supplies the zero-pool STAR complement; the separate AP, nonbinary, live and high-pool results are not duplicated. No unrestricted width consequence is asserted.

Use the same true flags and normalization \(L=A/\gamma,\ N=L-I,\ X=\operatorname{diag}(L\mathbf1),\ M=XL-LX-L^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ h=Lg,\ K=qM,\ \mu=J-I\) and the verified \(2+1\) local and terminal census. Literal \(y,z=2\pm\sqrt2\) are the outsiders in rows 2,3; their actual \(h_x=(x-1)/2\) and \(j_x=0\), where \(j=N^2g\). The actual mate is later than five. All exterior weights are zero and \(qG=KG=0\). The only dirty clock is Gaussian \(1\). The true \(F_4=\operatorname{span}(g,h,Xh,j)\) with full first-four \(V\) is the old binary STAR bank. Put \(U=-(X^2-4X+2)/2,\ T=(X-1)(X^2-4X+2),\ m=\mu U,\ f=g-U(X)\mathbf1\) and \(P_{\rm G}(X)=P(\gamma X)\). The genuine pure hull is in \(F_5\). Row four is clean \(h_4=3m(v)/4\ne0,\ j_4=-U(v)/2\) at the literal Gaussian \(v=x_4\).

The **signed zero-pool count** of the dead binary AP proof is unchanged. Pooled \(K=0\) at all labels and zero \(Kh\) at the double and singleton give zero Gaussian \(Kh\) by five marks. The affine relation \(q\operatorname{diag}h=K\ell(X)\) transfers this to zero pooled \(qh^2\). A nonzero \(\ell\) would force nonzero \(h\) at three of four active terminal Gaussian sites, hence at least three active clean sites at each of those three labels, plus a fourth terminal pair and a site from the remaining positive Gaussian pool. This needs twelve clean Gaussian sites; row one is already dirty among only twelve Gaussian sites. Thus \(q\operatorname{diag}h=0\) pointwise. Four minimum terminal pairs and one minimum nonterminal singleton require nine clean Gaussian physical sites; each \(h\)-visible Gaussian label costs an extra. There are at most two extras, and at most two dirty stages since \(h_4\ne0\). On any group with one extra and nonzero \(h\), if its Gaussian \(Kj\)-pool is zero then actual clean \(j\) is proportional to \(h\) by the already paid pair/triple signed argument (zero \(qj\) pool, opposite \(K\)'s and zero \(Kh\)). In a minimum group with zero \(Kj\) the clean \(j\) is zero.

### Distinct Gaussian fourth and fifth: the same contrast

The true binary STAR phase \(N_{54}(3v-2w-1)=0\), \(w=x_5\), gives zero adjacent tap except when \(v=w=1\), by its old Gaussian guards. In the nonexceptional case a dirty fifth has \(w=1,\ h_5=1/2\) and duplicates row one through the actual \(V\); hence fifth is clean with \(h_5=3m(w)/4\ne0,\ j_5=-U(w)/2\). A same \(v=w\ne1\) then gives a padded strict duplicate. Thus the two distinct clean \(h\)-visible labels use both extras and there is exactly one dirty site.

If the two \(\alpha\) \(h\)-reads are equal, the clean bank \(\mathcal B=h\mathcal P_2+\mathbb RP_{\rm G}\) equals the invariant \(h\mathcal P_3\) on the four visible clean numerical labels \(y,z,v,w\). It has rank four by the existing fifty signed STAR exterior tests. If \(j\) is outside this clean bank, then \(\mathcal B+\mathbb Rj\) fills the five-dimensional clean \(F_5\) restriction and \(Xj\in F_5\) forces its invariance. With the sole dirty axis already spanned by \(g\), this invariance lifts to \(F_5\) and then to \(E_5\) using its pure complement and the true Gaussian hull. The terminal-five non-invariance gate still holds in this dead-double chart, exactly as in the verified AP zero-pool proof: if the fifth-last site is the dead mate and \(E_5\) were invariant, four disjoint nonzero terminal Gaussian \(K\)-restrictions fill \(\operatorname{Ann}(E_5)\), so its individual \(K\) is zero and the actual raw four-column suffix forces its deletion. Thus \(j\) lies in the clean bank and is proportional to \(h\) at each visible label, zero elsewhere, and agrees on the two \(\alpha\) sites. At an outside sixth mate these same \(x,g,h,j\) reads give the same actual \(E_4\) profile as the old copy. At a Gaussian sixth use the true first-five-null \((3/4)Nf=h-3m(X)\mathbf1/4-2g\) (zero adjacent tap). Its literal strict advance is zero at sixth; the paid nonzero \(3(\mu m)(x_6)/4\) makes the sixth label \(v\) or \(w\), and at the same earlier label the true error has exactly that nonzero value. Because \(F_4\) scales with \(h\) there, the \(h,j\) reads agree. In either case the actual first-five \(E_3\) rank is five from its four distinct clean labels and the first dirty read. Equal \(N E_3\) targets give a literal padded strict duplicate.

If the two \(\alpha\) \(h\)'s differ, opposite \(K\)'s and zero pooled \(Kh\) give zero \(K\) individually there. Thus \(Kj\) has only Gaussian pools. Its nonterminal pool is zero (minimum singleton, or a visible extra pair whose nonzero dead \(h\) kills the individual \(K\) by zero \(Kh\), then both \(K\)'s). The four pure marks kill all its pools. Signed pooling then makes the Gaussian clean \(j\) proportional to \(h\) at \(v,w\) and zero at the other Gaussian sites. The chosen invariant clean space \(h\mathcal P_3+\mathbb R P_{\rm G}\) has dimension five: it is the two Gaussian \(h\)-lines and arbitrary profiles on the three clean exterior sites, since the unequal \(\alpha\) \(h\)'s make the hull independent of \(h\mathcal P_3\). It contains \(j,Xj,\mathcal B\). If either \(j\) or \(Xj\) lies outside \(\mathcal B\) it is the whole clean \(F_5\) image and invariance again fails. Otherwise write \(j=hR_2+cP_{\rm G}\) and \(Xj=hS_2+dP_{\rm G}\) on clean sites. The two unequal \(h\)'s at \(\xi=\alpha/\gamma\) give \(S_2(\xi)=\xi R_2(\xi)\) and \(d=\xi c\). On the two initial outsiders \(j=0\), hence \(R_2=rQ-c B_{\rm G},\ S_2=sQ-d B_{\rm G}\), where \(Q=(X-y)(X-z)\) and \(B_{\rm G}\) interpolates the two exterior \(P_{\rm G}/h\) ratios. The actual Gaussian ratios \(J(x)=j/h=-2U(x)/(3m(x))\) at \(v,w\) therefore require
\[
                 (v-\xi)J(v)Q(w)-(w-\xi)J(w)Q(v)=0 .
\]
This is the verified AP zero-pool comparison with the exact STAR row ratios. All 200 STAR norms are nonzero. No exterior contrast is inverted.

### Repeated \(v=w=1\): the old clean comparisons, with the actual mate

Suppose first that there are two \(h\)-visible Gaussian labels. This uses both available extras, one at each, so there is only one dirty site and both unit-clock fourth/fifth are clean. Their true \(h,j\) determinant is \(5N_{54}/32\ne0\) (zero tap would duplicate row four); thus the \(Kj\)-pool at \(1\) is nonzero by the one-extra proportionality rule. The nonterminal Gaussian \(Kj\)-pool is zero, whether a minimum singleton or a visible extra pair, as in the preceding case. With at most the four terminal Gaussian labels and \(\alpha\) left, four pure marks force all five possible \(Kj\)-pools nonzero. In particular at least two distinct Gaussian labels with \(h=0\) on clean sites have nonzero clean \(j\)-reads. Then \(j,Xj\) are independent modulo the rank-four bank \(h\mathcal P_2+\mathbb RP_{\rm G}\) (use those two labels; rank four uses the same signed exterior tests). This violates clean \(F_5\) rank at most five. It follows that \(1\) is the only \(h\)-visible Gaussian label.

Let \(b\) be the first physical non-\(1\) Gaussian. This stage is clean and \(h_b=0\). All earlier \(T\)-reads vanish at \(1,y,z\), including an earlier outside mate. The true identity on clean sites
\[
                      NT=\mu T+j+(2X-10/3)h
\]
gives \(j_b=-(\mu T)(b)\ne0\). Now separate the behavior of the actual mate.

* **Unequal \(h\) at the two \(\alpha\) copies.** The clean \(h\mathcal P_2\) has rank three on \(1,y,z\); the actual unequal pair makes \(P_{\rm G}\) independent of it. If two non-\(1\) Gaussian labels have nonzero clean \(j\)-reads, \(j,Xj\) add two independent directions to this rank-four bank, impossible. With exactly one such label \(b\), the addition of \(j\) fills the clean rank-five space and all its reads are zero at any other non-\(1\) Gaussian. At the first such physical label \(s\), \((X-b)T\) has zero earlier reads (including every outside copy), so its true primitive gives \(\mu((X-b)T)(s)=0\), contrary to the existing sixty shifted STAR units.
* **Equal \(h\) at the two \(\alpha\) copies.** Then \(P_{\rm G}\) is in the clean \(h\mathcal P_2\) by interpolating the ratios at \(1,y,z\). If there are two dirty \(h\)-unequal sites, \(g,gh\) already give two dirty axes, hence clean \(F_5\) rank at most four. In this case at most one non-\(1\) Gaussian carries clean nonzero \(j\) (two would add \(j,Xj\) to the rank-three bank), and it fills clean rank four with \(h\mathcal P_2\). The same shifted \(T\) cut applies. In the remaining single-dirty or dirty-\(h\)-equal cases fifth cannot be dirty: it would match the actual first-row \(g,h,x\) and duplicate it by the true fourth \(V\). Thus the actual two clean unit-clock \(h,j\) rows are independent. If only \(b\) carries clean nonzero \(j\) among the non-\(1\) Gaussians, \((X-b)j\) adds a direction modulo \(h\mathcal P_2\) at clock \(1\), and \(j\) adds another at \(b\). This fills clean \(F_5\) with no read at any other non-\(1\) Gaussian, again contradicting the shifted \(T\) probe.

It remains in the equal-mate case that at least two non-\(1\) Gaussians have clean nonzero \(j\). Then the clean bank is exactly \(h\mathcal P_2+\operatorname{span}(j,Xj)\), by its two independent affine factors on \(h\)-zero sites. The previously checked **actual** signed two-read STAR test applies: let \(s\) be the first non-\(1,b\) Gaussian, and take the genuine grade-four inputs
\[
       u_1=(X-b)T,\qquad
       u_2=2T(b)(X-1)h-T(b)(x-\mathbf1)^2+(b-1)^2T .
\]
They have zero predecessors both at \(b\) and at \(s\). This uses \(h=(x-1)/2\) at **all** exterior sites, including its equal-\(h\) mate; at \(1\) both inputs vanish, and at earlier \(b\) the clean \(h=0\) cancels the two pure terms. Let \(p_i\) be their true scalar models (the \(h\)-term has zero model). On clean non-\(1\) Gaussians the true \(F_5\) errors have form \(\mathcal L_i(x)j\) with \(\mathcal L_i\) affine. At the actual fourth/fifth rows the error is \(-\mu p_i(1)\) on both; their independent \(h,j\), with \(j=(4/3)h+5/12\), give \(\mathcal L_i(1)=-12\mu p_i(1)/5\). At \(b\) the error and \(j_b\) give \(\mathcal L_i(b)=\mu p_i(b)/\mu T(b)\). At \(s\), strictness gives \(\mu p_i(s)+\mathcal L_i(s)j_s=0\) for both. This is precisely the old \(60\) nonzero determinant test with the true \(j,h\) profiles; it did not require the two original outsiders to be the only physical exterior sites once these literal predecessor zeros are verified. No replay beyond that old test is used for repeated \(1\).

**Exact shared replay.** In the shared runner, `--double-single-outsider-dead-binary-star-zero-kh` exits 0, empty stderr, stdout SHA `324777b68ab4e3715a8412fbd80db2b69b9690821eb5826202fd826de6cd57e6`, products \(11,37,46,43,144\) for all 200 distinct-\(v,w\) contrast norms at split prime 211. The common AP helper is parameterized only at its model/rate choice; all old CLI selectors and the AP default message are retained. The exact prime is split simple for the Gaussian nodes, the two real STAR orientations represented by the quadratic norm; no hypothetical stage is reduced. The first/shifted/equal-\(h\) repeated comparisons are the unchanged earlier STAR receipts. Scope remains precisely dead binary STAR, zero pooled \(Kh\), in this one \(2+1\) chart.

## Closing the doubled-plus-singleton case

**Theorem.** A real strict 15-stage SDIRK tableau of order at least ten with exactly five abscissae of nonzero pooled output weight cannot have exactly three physical stages outside those abscissae occupying just two numerical abscissae.

The [reduction to a late zero-weight repeat](#completing-the-reduction-to-a-zero-weight-late-repeat) leaves only the zero-\(\kappa\) case with two early outsiders and both weights at the doubled abscissa zero. The nonbinary AP case fails by the local transfer; the nonbinary STAR case fails for zero pooled \(Kh\) by the rank-two reduction and for nonzero pooled \(Kh\) by the later STAR argument. In the binary case, zero pooled \(Kh\) is excluded separately for AP and STAR. With nonzero pooled \(Kh\), the signed counts give at most two dirty stages and the first stage is dirty, leaving one or two. Both are excluded above.

This closes the (2+1) distribution only. With five nonzero weight pools and exactly three physical outsiders, the single outside abscissa was already excluded, so all three outsiders must now have distinct abscissae. Four or more physical outsiders and other numbers of nonzero pools are not covered.

From this directory, run the common verifier with assertions enabled:

```sh
python -B sdirk10-five-gauss-width15.py --double-single-outsider-dead-binary-nonzero-kh-one-dirty
python -B sdirk10-five-gauss-width15.py --double-single-outsider-dead-binary-star-zero-kh
```

Both new modes independently reproduce the stated receipts. Along with the separate three-distinct extension, all 43 predecessor modes preserve exit status, stdout and stderr. These are written proofs with exact arithmetic replays, not Lean theorems.
