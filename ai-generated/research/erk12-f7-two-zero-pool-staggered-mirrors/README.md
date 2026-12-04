# Two independent zero-pool rough directions in a fixed F7 attachment

This packet has two separate results.

- **Construction.** A strict rational 19-stage explicit tableau of ordinary order ten has two independent genuine size-five primitive errors, each on its own zero-pooled signed pair. No rough triple or same-clock honest carrier is used. Its two mirrors appear at different physical places and both transmitting paths are live. The standalone program verifies all 1,205 original rooted weights and separately blocks each transmitter.
- **Scoped exclusion.** No order-twelve tableau is possible in the fixed F7 layout with these two independent signed zero-pool rough pairs and either seven distinct interior honest clocks plus a final reflected-zero endpoint or eight distinct interior honest clocks. Mirror placement and honest transmission coefficients may vary, and the later mirror may additionally tap the earlier mirror's genuine signed difference. This does not include an honest repeated clock, another head, other low rough classes, or general 19-stage tableaux.

These are separate results, not a bound update or Lean formalization.

## 1. The original two directions

Use the rational seven-stage dense-four head with cubic decoder \(D\), first old abscissa \(0\), last old abscissa \(1\), only those old stages scored, and \(I_1D=(A_F)_{\mathrm{last},*}\). As before, \(T=1-X\), \(K=T(T-1)\), \(Q=K^2\); \(E\) evaluates at the base raw clocks. The two early rough base rows at \(a,b\) use zero raw rows, so the compensated primitive discrepancies at both are \(Q(a)p(a),Q(b)p(b)\) on \(h=(Qp)'\), \(p\in P_1\). They are independent because \(a,b\) are distinct and off \(0,1\). The original grade-five Butcher weights supply the whole \(H_5=(QP_1)'\); the original short profile spaces subsequently equal \(H_n=KP_{n-3}\). The old/nominal rank through size six is unchanged by restricting to short profiles. Thus if the pairs match at grade six, the two genuine group masks \(\mathbf R_a,\mathbf R_b\) are actual size-six profile combinations of zero old and nominal components. Their base restrictions are \(e_a,e_b\).

Each early rough base score is zero; its physical score \(+1\) is canceled by its own mirror with score \(-1\). The formulas also allow arbitrary opposite score magnitudes by weighting each mirror difference with that magnitude, multiplying its literal mirror correction by the same factor, and dividing any tap into that difference by the factor. The honest labels are all distinct as specified above and no honest row shares a rough clock. Each honest row satisfies the true local \(B EH_5=EJH_5\), \(Jh(T)=\int_T^1 h\). Let \(z(\mathbf x)=\mathbf x_{\rm base}-ED\mathbf x_F\); the base old attachment is \(I_XD-BED\).

The mirror differences are \(d_a(\mathbf x),d_b(\mathbf x)\). Their primitive row differences from the corresponding early rows are \(-\nu_a z(\mathbf x)\) and \(-\nu_b z(\mathbf x)+q\,d_a(\mathbf x)\), where \(a\)'s mirror is physically earlier if \(q\ne0\). Honest rows can add arbitrary causal taps \(s_{i,a},s_{i,b}\) into those differences. Put \(D_j=\lambda^\mathsf T T^j B-\lambda^\mathsf T T^{j+1}/(j+1)\) and \(\Omega_{j,p}=\sum_i\lambda_iT_i^j s_{i,p}\). Fubini and the directly weighted physical rows give
\[
 \begin{aligned}
 d_j^{\rm RK}\mathbf x
 ={}&(D_j+a^j\nu_a+b^j\nu_b)z(\mathbf x)\\
     &+(\Omega_{j,a}-b^j q+a^{j+1}/(j+1))d_a(\mathbf x)
       +(\Omega_{j,b}+b^{j+1}/(j+1))d_b(\mathbf x).
 \end{aligned}
\]
Only original orders \(|t|+j+1\le p\) are used for this adjoint at ordinary order \(p\). The specific construction below has \(q=0\).

## 2. The strict rational order-ten tableau

The physical raw chronology is
\[
 a^-,b^-,h_1,\ldots,h_6,\quad a^+,\ v,\ b^+,\ w,
 \qquad v=2a/3,\quad T_w=0 .
\]
The earlier mirror transmits into \(v,w\), with \(\Omega_{0,a}=-a,\ \Omega_{1,a}=-a^2/2\) (two literal receiving clocks); the later mirror transmits only into \(w\), \(\Omega_{0,b}=-b\). Thus \(\Omega_{2,a}+a^3/3=0\) by the chosen \(v\). This is a real cancellation of a physical mark, not an identification of two stage profiles.

On the base, prescribe the following global rows:
\[
 \begin{aligned}
 D_0&=-\nu_a-\nu_b,& D_1&=-a\nu_a-b\nu_b,\\
 D_2&=-a^2\nu_a-\tfrac23bv\,\nu_b .
 \end{aligned}
\]
The first adjoint can accordingly see only \(b^2d_b/2\), and the second only later-mirror terms. Require \(\nu_a\) to annihilate \(EH_6\) and both raw mask coordinates; require \(\nu_b\) to annihilate \(EH_7\) and both masks, and \(\nu_b B\) to annihilate \(V=EH_6+\operatorname{span}(e_a,e_b)\). Also impose \(D_3V=0\). These give genuine \(d_a=0\) through seven and \(d_b=0\) through eight: the size-seven discrepancy is built from short \(EH_7\), both masks, and \(B V\). The polynomial compensations are in \(EH_6\) and any transmitted input encountered before size seven has zero mirror difference. This proves the necessary \(d_1\) through eight, \(d_2\) through seven, and \(d_3\) through six. \(d_0\) is identically zero, and the fifth/smaller input grades use local honesty and scalar quadrature. Through ordinary order ten a root has at most one immediate child of size at least five, so these exact primitive identities pay every original root.

Let \(a=3/10,\ b=3/5,\ v=1/5\), and take \(h_1,\ldots,h_5=2/25,8/25,11/25,13/20,39/50\). Solve the scalar degree-nine nodal moment for \(h_6\) by integrating the degree-eight nodal polynomial of the other reflected labels. The result is the exact rational clock approximately \(0.9045778616827544\). The retained endpoint score is \(1/8\); the remaining scalar endpoint score is on the old final stage. This is a literal cardinal scalar rule with the extra needed nodal moment, not a fitted weight vector.

On the seven honest nonendpoint labels let \(L_i=1/(K(T_i)R'_7(T_i))\). Use a quadratic cofactor \((T-v)(x+yT)L\) for \(\nu_a\) and an affine cofactor \((\gamma+z(T-v))L\) for \(\nu_b\). The actual one-recipient column at \(v\) fixes \(\gamma\), and the two-recipient column at \(h_6\) fixes \(x\) in terms of the remaining controls. The exact row solve uses physical weighted entries \(W_{ij}=\lambda_iB_{ij}\). Once \(z\) is fixed, the four \(\nu_b B\) tests on \(V\) have three paid pivots; dividing the augmented minor for the last test by its real pivot gives exactly
\[
       \frac{14513939152965684621000000000\,z+22004973477929060715463}
            {116732699675725133227500000}.
\]
The replay factors this over the rationals, uses its exact zero with \(y=0\), and verifies every resulting weighted row, both mask reads and original honest \(H_5\) reads. The physical stage scores, literal gates and genuine error ranks are checked before the raw tree recursion.

The raw tableau passes all **1,205** rooted weights through ten. Its strict size-eleven bush defect is \(+6.36720536888619\cdot10^{-7}\). The two true differences first appear at original sizes eight and nine. Blocking only the earlier transmitter changes a literal size-nine unary weight by about \(-0.775545371563\); blocking only the later one changes a size-ten unary weight by about \(-0.0000654966817917\). The program reruns the two blocked raw recursions, rather than inferring these changes from normalized adjoints only.

## 3. Order twelve with a retained endpoint is impossible

Allow arbitrary mirror placement and transmission taps, including the single causal cross tap \(q\) in section 1. Suppose order twelve. The small unary size-six roots with zero and one marks force equal primitive errors within each signed rough pair; their distinct clocks and opposite nonzero scores give the two separate equalities, hence \(\mathbf R_a,\mathbf R_b\). The true products \(\mathbf b^\mathsf T(\mathbf R_i\odot A\mathbf R_j)=0\) imply \(\nu_i e_j=0\) separately. The cross tap makes no contribution here because the rough pairs agree on both masks. Every short profile has zero difference on both rough pairs: it uses only children of size at most four and their compensated discrepancies are zero.

The true \(d_1^{\rm RK}\) on short sources through ten therefore forces
\[
                    D_1=-a\nu_a-b\nu_b .
\]
Indeed those sources evaluate onto the seven nonendpoint honest labels; the two real masks supply the rough coordinates, and the terminal coordinate is zero by causality and \(T_w=0\). The analogous \(d_2^{\rm RK}\) on short \(EH_9\), which is still onto, gives \(D_2=-a^2\nu_a-b^2\nu_b\).

Let \(v\) be the last nonunit honest donor. The canonical \(D_1(v)=-\lambda_v v^2/2\) cannot be supplied if both mirrors precede \(v\). If only one mirror follows \(v\), it is the later mirror \(b\). In the \(d_1^{\rm RK}\) difference relation its coefficient is \(b^2/2\ne0\) because its only later honest receiving clock is zero. Applying that relation to extensions of short sources through nine gives
\[
        (\Omega_{1,a}-bq+a^2/2)\nu_a+(b^2/2)\nu_b=0
\]
pointwise. The short-source evaluation is onto, both rough coordinates have already been earned, and any \(q\, d_a\) in the primitive of the later mirror is zero on short inputs. Causality would make \(\nu_a(v)=0\), hence also \(\nu_b(v)=0\), a contradiction. Therefore both mirrors would have to follow \(v\).

Then \(\Omega_{1,a}=\Omega_{1,b}=0\) and the relation gives \(\nu_b=\ell\nu_a\) with \(\ell=(2bq-a^2)/b^2\), and \(d_b-\ell d_a=0\) through size ten. If \(q=0\) this would give \(D_2=0\), contradicting \(D_2(v)=-\lambda_v v^3/3\). If \(q\ne0\), the actual primitive identity \((d_b-\ell d_a)(A\mathbf x)=q\,d_a(\mathbf x)\) forces both mirror differences zero through size nine. Therefore \(\nu_a\) annihilates actual discrepancies through eight, and on the seven honest nonendpoint coordinates is a constant cofactor \(L_i\) times a scalar. The actual \(d_3^{\rm RK}\) on short inputs through eight makes \(D_3\) a cofactor in the same one-dimensional space; its rough and terminal coefficients vanish. Thus \(D_3\) is proportional to \(\nu_a\).

Write \(k_1=a+b\ell\), \(k_2=a^2+b^2\ell\). At \(v\) the canonical \(D_1,D_2\) force
\[
                k_1\ne0,\qquad k_2=\tfrac23 v k_1,\qquad
                D_3=-(k_1v^2/2)\nu_a .
\]
At the preceding nonterminal honest donor \(z\), the only nonzero reflected-clock receiver is \(v\). The exact relation \(Q_2(z)=v Q_1(z)\) fixes
\[
                 (\nu_a)_z/\lambda_z=\frac{z^2(3v-2z)}{2v k_1}.
\]
The literal \(D_3(z)\), using \(Q_3(z)=v^2Q_1(z)\), differs from the forced proportional value by the normalized residual \(-z^2(z-v)^2/4\), nonzero. Thus a cross tap does not escape the retained-endpoint veto.

## 4. Eight distinct nonendpoint honest clocks without that endpoint also fail

There are now eight distinct honest labels, scalar old endpoints only, and no zero-reflected raw endpoint. Short \(EH_{11},EH_{10}\) are already onto those eight labels, and the true masks give the rough coordinates, so \(D_0=-\nu_a-\nu_b\) and \(D_1=-a\nu_a-b\nu_b\). At least one mirror must follow the last honest donor \(v\), since \(D_0(v)=-\lambda_v v\ne0\).

The original \(d_0\) difference relation through eleven, applied to extensions of the onto short sources through ten, gives
\[
          (\Omega_{0,a}-q+a)\nu_a+(\Omega_{0,b}+b)\nu_b=0 .
\]
If only the later mirror follows \(v\), its honest-transmitting sum is zero and \(b\ne0\), so it cannot supply the nonzero \(v\) column. If both follow \(v\), both honest transmitting sums vanish. Thus \(\nu_b=\ell\nu_a\) with \(\ell=(q-a)/b\), and \(d_b-\ell d_a=0\) through eleven. If \(q=0\), \(D_1=0\), impossible at \(v\). Otherwise the primitive cross identity now forces mirror differences zero through ten, so \(\nu_a\) kills \(EH_9\). Over the eight honest labels this is again a one-dimensional cofactor space. \(D_2\) is in the same space, since the difference and \(\nu\) terms already vanish on the actual grade-nine sources. Thus \(D_2\) is proportional to \(\nu_a\). The last honest donor gives the usual exact corrected rows \((D_0,D_1,D_2)=(-\nu',-v\nu'/2,-v^2\nu'/3)\) with \(\nu'=(1+\ell)\nu_a\), necessarily nonzero. Its preceding distinct donor \(z\) has only the receiver \(v\), so the first two moments force the normalized second-degree residual \(-z(z-v)^2/3\ne0\). This completes the separate interior-only veto.
