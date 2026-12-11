# Uniform hull recovery and hidden-endpoint causal compression for independent fifth markers

**Scope.** Retain the real width-nineteen full ordinary-image, single-clock core, two-escape aligned \((f_5,f_6)=(5,7)\) independent fifth-head endpoint-marker chart. Use the full [endpoint pool census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-head-census/README.md), the actual [fresh/repeat first-seven inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md), and the [causal rank-three theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-causal-rank3-and-all-cross-fresh-exit/README.md). Write \(D=D_5\), \(m=D(c)+e_1-e_{19}\), \(v=Ad\) and \(v^2=vR_3(c)+mQ_1(c)\).

We establish two broader sets of exact necessary conditions.

* In the **uniform square \(Q_1=0\)** chart, the pure grade-six quotient pairing is nondegenerate, and both grade-five zero-inlet spaces restrict injectively to the five middle sites. Given the uniform cubic \(R_3\) and the two half scales, all early active labels are recovered up to finite alternatives, the entire inactive clock hull and its weighted residue constant are determined, and the remaining active clock hull has an affine family of dimension at most the number of repeated inlets. In particular the both-fresh uniform chart has a **unique** entire active hull after these data, including lower-degree \(R_3\) cases.
* The previous causal two-adjacent-pair necessity for nonsingular \(G_A\) transfers to **all** independent fifth-marker pool charts. In the both-fresh case a positive paid three-step pairing gives a further hidden-endpoint alternative even when \(G_A\) is singular. At a fresh hidden-zero first middle position, two actual weight-vector equations force a single explicit cubic in its clock; its dependence on the sole derivative inlet parameter is nonzero and linear. Thus that clock and the half scale determine both new harmonic clocks up to order.

These are structural reductions and necessary gates, not a complete exclusion of these remaining charts. The global real ERK12 interval remains **19--20**. Written proof with exact symbolic replay, no native Lean.

## 1. Uniform cubic: two Cauchy transforms and the entire inactive hull

Use \(R=R_3\) in the uniform square \(v^2=vR(c)\). By the exact uniform census, the ten active \(v\)-sites have distinct numerical clocks; the five nondirty nonendpoint inactive sites have distinct clocks with \(R(c_i)D(c_i)\ne0\). Let \(H_{10},H_5\) denote their respective monic hulls. Every active site has \(v_i=R(c_i)\ne0\). The only other sites are the two literal endpoints and the equal-clock quadratic pair, whose opposite ordinary weights cancel in all scalar clock pools.

Each of the ten active \(Bv\)-weights is nonzero, and the paid scalar moments through degree eight vanish. Consequently their Cauchy transform is
\[
\mathcal G(X)=\sum_{\rm active}\frac{b_iv_i}{X-c_i}
=\frac{\tau}{H_{10}(X)},\qquad \tau\ne0 .
\]
By the earlier weighted inactive identity, the difference of \(R\)-weighted ordinary quadrature on the five inactive sites from the \(R\)-weighted fixed interior Lobatto rule has transform
\[
\mathcal J(X)=\frac{\sigma}{D(X)H_5(X)},\qquad\sigma\ne0 .
\]
Here \(D\) has leading coefficient 132; the constant has absorbed that factor from the monic-\(D\) convention. The fixed residues prove \(R\) is coprime to \(D\). It is also coprime to both \(H_5,H_{10}\), by the actual nonzero \(R\)-reads on all fifteen respective sites.

Let \(\mathcal B\) be the ordinary Cauchy difference from the entire fixed seven-node Lobatto rule. Exact multiplication by \(R\) gives
\[
\boxed{\displaystyle R\mathcal B=\mathcal G+\mathcal J
=\frac{\tau D H_5+\sigma H_{10}}{D H_5 H_{10}}.}          \tag{1}
\]
Indeed polynomial quotient terms from multiplying each atom by \(R(X)\) instead of \(R(c_i)\) cancel by the paid lower scalar moments. The literal endpoint weights equal the fixed weights, and the quadratic equal-clock pair cancels. On every active site the weighted read is \(b_i v_i\); on the five remaining sites it is the inactive weighted read defining \(\mathcal J\). This proof allows common roots of \(H_5,H_{10}\), and active occupation of a fixed interior node; the apparent repeated denominator factors in (1) are simply canceled where appropriate.

Write \(\omega_\xi\) for the fixed weight at an interior root \(\xi\) of \(D\), so \(\omega_\xi=(42\xi^2(1-\xi)^2 D'(\xi)^2)^{-1}\). The fixed residues of \(\mathcal J\) give
\[
H_5(\xi)=-\frac{\sigma}{\omega_\xi R(\xi)D'(\xi)}.
\]
Let \(Z\in P_4\) be the unique remainder
\[
 Z\equiv42X^2(1-X)^2D'R^{-1}\pmod D .
\]
The inverse is legitimate since \(R,D\) are coprime. Since \(H_5\) is monic of degree five,
\[
\boxed{H_5=D/132-\sigma Z.}                              \tag{2}
\]
The first forward paired clock \(p=2t\) is one of the inactive labels, and \(D(p)\ne0\) by the true independent marker at the second peer. Thus \(Z(p)\ne0\) and
\[
\sigma=\frac{D(p)}{132Z(p)} .
\]
This determines the entire inactive hull from \(R,p\) alone. The reflected paired clock \(q=1-2u\) gives the independent compatibility
\(D(p)Z(q)-D(q)Z(p)=0\). Every actual repeated seventh clock must also be a root of \(H_5\). The reconstructed polynomial is required to have five distinct real nonfixed roots, all avoiding \(R=0\).

## 2. Active hull recovery: at most one parameter per repeated inlet

The polynomial \(R\) cannot be constant: at the distinct forward half and pair clocks \(t,p=2t\), it has the nonzero reads with \(R(p)=-4R(t)\). Write \(r=\deg R\in\{1,2,3\}\). Since the denominator on the right of (1) is coprime to \(R\), that equation gives the true divisibility, including all multiplicities,
\[
R\mid \tau D H_5+\sigma H_{10}.                          \tag{3}
\]
Moreover \(\mathcal B=O(X^{-13})\) at infinity, by the paid order-twelve scalar moments. With the denominator of the displayed rational expression in (1) of degree twenty, this implies the numerator degree cap
\[
\deg(\tau D H_5+\sigma H_{10})\le r+7.                   \tag{4}
\]
No cancellation of a denominator factor affects this upper bound.

Given \(R\) and the half scales, each end's additional early active harmonic labels are a finite choice. At the forward end the actual harmonic cubic is
\[
F(X)=\frac{R(t)}{t^3} X^2(p-X).
\]
Every new harmonic label in that end is a root of \(R-F\), which already has root \(t\). This is not the zero polynomial because \(F(p)=0\) but \(R(p)\ne0\). Thus for a fresh end the two other labels are exactly the two remaining roots of this degree-three polynomial; for a repeat there are at most two choices for the single new harmonic label. The same statement holds after reflection. The actual active first-peer clocks \(p,q\) are also known. Every early active physical site is at a distinct label by the uniform census; in particular the two first-half clocks cannot be shared active labels.

Let \(H_A\) be the monic hull of these early active labels for one such finite choice. There are respectively 8,7,6 early active labels with zero, one, two repeated inlets. If \(k\) is the number of remaining active labels, then \(k=2,3,4\) respectively, and \(H_{10}=H_A H_M\) with \(H_M\) monic of degree \(k\). Divide (3) by \(\sigma\ne0\) and use \(H_A^{-1}\) modulo \(R\), which exists. Writing \(\lambda=\tau/\sigma\ne0\), we obtain
\[
H_M\equiv-\lambda D H_5 H_A^{-1}\pmod R.                 \tag{5}
\]
Together (4) and (5) determine an affine family of dimension at most \(k-2\) for the coefficients of \(H_M\) and \(\lambda\), as follows.

* If \(r=3\), choose the unique remainder \(T\) of \(D H_5 H_A^{-1}\) modulo \(R\). For \(k=2\), monicity of \(H_M=-\lambda T\) requires \(T\) of exact degree two and fixes \(\lambda\) and \(H_M\) uniquely. For \(k=3,4\), the identity \(H_M+\lambda T=R\,Q\) gives a quotient of degree \(k-3\) whose leading coefficient is fixed, leaving \(k-3\) quotient coefficients and the one \(\lambda\). This is at most \(k-2\) parameters.
* If \(r=2\), the coefficient of degree ten in (4) must vanish, so \(132\lambda+1=0\). With \(\lambda\) fixed, (5) gives a specified residue modulo the degree-two \(R\); the monic degree-\(k\) lift has at most \(k-2\) parameters.
* If \(r=1\), the coefficients of degrees ten and nine must both vanish. Again \(\lambda=-1/132\). The degree-nine equation fixes the coefficient of degree nine of \(H_{10}\) since \(D H_5\) is known. This fixes the coefficient of degree \(k-1\) of \(H_M\), as \(H_A\) is known and monic. The residue constraint modulo \(R\) fixes one further independent coefficient (for instance the constant after the others are chosen). Thus at most \(k-2\) parameters again.

In every case the actual \(\lambda\) remains nonzero, and \(H_M\) must have simple real roots distinct from the early active labels and avoiding \(R=0\). The statement is a guarded recovery, not sufficiency for the order conditions. In particular the both-fresh uniform clock hull is fully determined if the initial cubic and half clocks are specified, with no generic-degree qualification.

The individual ordinary weights at the recovered active and inactive sites are also uniquely determined:
\[
b_i=
\begin{cases}
\tau/[R(x)H_{10}'(x)],&x\text{ active},\\
\sigma/[R(x)D(x)H_5'(x)],&x\text{ inactive}.
\end{cases}
\]
For the inactive formula use its nonfixed label. These two individual formulas remain valid at an active/inactive common clock, since they are read from the separated transforms rather than the ordinary pooled one. All these divisors are nonzero under the original census. The quadratic pair is separate and has opposite weights; its weight scale is not determined here.

## 3. Uniform pure quotient and actual middle ranks

Let \(\beta\) be the coefficient of \(X^{-13}\) in \(\mathcal B\), i.e. the first possibly nonzero ordinary degree-twelve moment difference. Let \(r_3\) be the degree-three coefficient of \(R\) (zero if its degree is lower). Comparing \(X^{-10}\) coefficients in (1) gives
\[
r_3\beta=\tau+\sigma/132.                                \tag{6}
\]
This identity also holds when \(r_3=0\).

The pure grade-six quotient \(F_6/F_5\) has representatives \(v c^3,\ mc\). As usual \(F_5\) annihilates \(F_6\) by the paid order-twelve products. Use the ordinary pairing \(u^{\mathsf T}B w\). The uniform square and the \(Bv\) moments through degree eight give the first Gram entry \(r_3\tau\). The mixed entry is \(132\tau\): on active sites its clock multiplier is \(D(c)c^4\) of degree nine and leading coefficient 132. The last entry is \(132^2\beta\). Indeed the ordinary moment difference evaluated on \(D^2 X^2\) equals precisely the \(m^2c^2\) sum: literal endpoint terms cancel the fixed endpoint terms, the fixed interior terms vanish, and the quadratic pair cancels. Its lower-degree moments through eleven vanish, leaving only the degree-twelve coefficient.

Therefore the actual pure quotient Gram determinant is
\[
\det\begin{pmatrix}r_3\tau&132\tau\\132\tau&132^2\beta\end{pmatrix}
=132\tau\sigma\ne0,
\]
using (6), with no division by \(r_3\). This extends the earlier nonuniform pure-pairing result to the entire uniform chart.

Both actual grade-five zero-inlet spaces have middle restriction of rank four also in the uniform chart. To see this, suppose a forward prefix-zero grade-five column were zero on the whole middle as well. Away from the quadratic pair and literal endpoints its reads have the form
\[
\Pi(c)+vL_2(c),\quad \Pi=\pi+\gamma D,\quad \deg\pi\le5,\ \deg L_2\le2,
\quad \pi(0)=0.
\]
The final seven stages contain four active and one inactive nondirty positions if fresh, or three active and two inactive if repeat. Thus the prefix together with the middle contains at least six of the ten distinct active labels and at least three of the five distinct inactive labels. On the former the polynomial \(\Pi+R L_2\) vanishes and has degree at most five, so it is identically zero. On the latter \(\Pi=-R L_2\) vanishes; their \(R\)-reads are nonzero, yielding at least three distinct zeros of \(L_2\). Hence \(L_2=\Pi=0\). The scalar origin condition \(\pi(0)=0\), together with \(D(0)=-1\), gives \(\gamma=0\), and then \(\pi=0\). The quadratic peer kills the remaining pure \(d\)-coefficient. The reflected argument gives injectivity for that end too.

The pure hidden grade-six prefix-zero and suffix-zero columns from the earlier hidden-pairing theorem remain valid in the uniform chart. Their construction uses only the true inlet reads, not the affine square. Their nonzero middle restrictions have the same direct support proof: if a pure column of this kind had no middle read, it would be supported on at most the five nondirty nonendpoint opposite-end sites, since the quadratic peers and endpoints also vanish. Its zero weighted scalar moments through degree five eliminate each of its numerical clock pools. The only possible remaining nonzero reads occur in double peers. There are at most two such distinct labels on five sites; the additionally paid weighted \(v\)-moments through degree two eliminate their \(v\)-pools. Two unequal \(v\)-reads at a double label then force both individual reads zero. This contradicts the nonzero pure quotient class of the constructed column. Consequently the two nonzero hidden lines give precisely the middle annihilators as before. If desired their middle pairing singularity is tested by the uniform Gram above, not by assuming \(r_3\ne0\).

## 4. Transfer of the two-middle-pair obstruction to every pool chart

The causal rank-four theorem from the previous packet does not actually need the zero-pool count until its last step. For any independent fifth-marker chart, nonsingularity of \(G_A\) already supplies rank four of both actual middle restrictions; the preceding paragraph (and the prior nonuniform hidden-line construction) supplies the nonzero pure hidden line at each end. The grade-four seeds and their two independent marks come from the actual fresh/repeat inlet theorem and are unchanged. Thus the causal commutator proof applies verbatim, forcing two disjoint consecutive equal-clock pairs wholly inside the five middle sites. The local nondirty numerical-label rank bound of two peers applies in all pool charts. No assumption that the unadvanced middle pairing is nonsingular is used.

In the nonuniform nonzero-pool branch, write \(d=15-L\) for the number of nondirty double labels; \(10\le L\le13\) by the earlier census. There are already two completed first-pair labels in the inlets, plus one further completed label for each repeated inlet. If there are \(e\) repeated inlets, these are \(2+e\) distinct double labels outside the middle. Nonsingularity of \(G_A\) would require \(d\ge4+e\). Hence it is impossible with both repeats, and requires \(L=10\) with one repeat or \(L\le11\) with both fresh. In all other mixed nonzero-pool cases \(G_A\) has rank exactly three, by the same anchored hyperplane pairing argument from the previous packet.

In the uniform branch each double label has exactly one active and one inactive site, because active labels are individually distinct and inactive labels are individually distinct. There are only five inactive sites, so at most five double labels. Thus nonsingular \(G_A\) is impossible with both repeat inlets (it would require six). With one repeat, all five inactive sites must take part in the five completed pairs: the three early completed pairs and two middle pairs. With both fresh there must be at least four double labels. These are real necessary chronological restrictions, not assertions that the remaining alternatives exist.

## 5. A positive three-step pairing and an endpoint alternative even at rank three

Suppose both inlets are fresh and both actual grade-five middle restrictions have rank four. This holds unconditionally in the uniform and zero-pool cases, and is the explicit extra hypothesis if applied to a mixed nonzero-pool case whose \(G_A\) is singular.

Use the genuine forward and reflected grade-four zero-inlet seeds \(u_f,u_r\) with scalar models
\[
f(X)=X^2(X-p)^2,\qquad g(X)=(1-X)^2(X-q)^2 .
\]
These polynomials are nonnegative on the real interval \([0,1]\), and neither is identically zero. The paid three-step pairing gives
\[
u_r^{\mathsf T}B_M A_M^3 u_f=\int_0^1 g(X)\,J^3 f(X)\,dX>0.  \tag{7}
\]
Here the actual columns in the left side are their middle restrictions. The mixed product has total grade \(4+3+4=11\), so it is paid at order twelve. Strictness and the original prefix/suffix zeros remove all outside-middle contributions. Repeated integration makes \(J^3 f\) positive for \(0<X\le1\), proving the strict inequality for any real \(p,q\).

Let \(j\) be the first nonzero middle index of \(u_f\) and \(k\) the last nonzero middle index of \(u_r\). Equation (7) requires an actual three-step path with four distinct increasing physical indices from a nonzero input read to a nonzero output read. Hence \(k-j\ge3\); in particular \(j\le2,\ k\ge4\).

Suppose the pure hidden forward line is nonzero at the first middle site and the pure hidden reflected line is nonzero at the last. The earlier commutator argument then works without assuming \(G_A\) invertible: the actual grade-six commutator is in the one-dimensional hidden annihilator, but it is zero at the first middle site by strictness. In either orientation this forces the commutator to vanish on the middle. Read the forward identity at \(j+1\) and its reflection at \(k-1\). If both adjacent clock differences \(c_j-c_{j+1}\) and \(c_{k-1}-c_k\) are nonzero, the respective taps \(a_{j+1,j},a_{k,k-1}\) are zero. But every increasing four-index path in the interval of at most five indices from \(j\) to \(k\) must use at least one of these two taps. This last assertion can be read off from the only possible endpoints \((j,k)=(1,4),(1,5),(2,5)\); the replay also enumerates all seven paths. It contradicts (7).

In particular if all five middle clocks are distinct, at least one pure hidden extremal read must vanish. More generally if both extremal hidden reads are nonzero, there must be an adjacent equal-clock pair at one of the two indicated ends of the seed supports. This is a causal necessity even with a singular \(G_A\) and arbitrary rank of the actual strict middle matrix.

## 6. A hidden-zero first read determines the fresh harmonic pair

Work in a fresh forward inlet. Normalize \(v\) by its nonzero forward amplitude so its genuine harmonic reads are \(F(X)=X^2(p-X)\), \(p=2t\ne0\). Let \(t,a,b\) be the three early harmonic labels. They are distinct and avoid \(0,p\). Set \(H_3=(X-t)(X-a)(X-b)\) and denote the actual fresh derivative parameter by
\[
\rho=\frac{(p-a)(p-b)}{ab}.
\]
Let \(x\) be the first middle clock. Suppose the pure hidden forward column has zero read there. Then
\[
D(x)=v_x\,T(x),                                         \tag{8}
\]
where \(T\) is the quadratic interpolant of \(D/F\) on \(t,a,b\): the hidden column is \((C-pI)(m-vT(c))\) with the quadratic-peer correction, which is zero off that peer. The first middle clock cannot equal \(p\), because that label already has its two physical inlet peers.

For the following conclusion we also need \(x\) distinct from \(t,a,b\). This is automatic in the zero-pool chart: if it were one of those labels it would be the second unequal peer at a nonfixed active label, and (8) would give the same \(v\)-value as the early harmonic peer. It is likewise automatic in the uniform or nonuniform mixed charts: a double label cannot be a fixed interior root (a uniform double includes a nonfixed inactive peer, and the nonuniform mixed discriminant theorem excludes fixed doubles). Thus the same unequal-peer argument applies. Here numerical endpoint copies are allowed; we have not yet assumed \(x\ne0\).

Let \(u\) be the genuine grade-four seed with scalar model \(f=X^2(X-p)^2\), and put \(T_J\) for the quadratic interpolant of \(Jf/F\) at \(t,a,b\). On nondirty nonendpoint sites its actual advance has the form
\[
(Au)_i=Jf(c_i)+\gamma D(c_i)+v_iL_2(c_i)
\]
for a quadratic \(L_2\). At the two \(p\)-peers the advance is zero, so subtraction gives \(L_2(p)=0\), and then
\(\gamma=-Jf(p)/D(p)\). At the three early harmonic labels the zero advance reads force \(L_2=-T_J-\gamma T\). In particular
\[
T_J(p)+\gamma T(p)=0.                                  \tag{9}
\]
At the first middle site the genuine strict advance \(Au\) is also zero, since \(u\) vanishes on all preceding seven sites. Using (8) in its advance formula gives \(Jf(x)=v_x T_J(x)\). Therefore
\[
D(x)T_J(x)-Jf(x)T(x)=0.                                 \tag{10}
\]
This argument does not divide by \(D(x)\), \(v_x\), or either interpolant, so it includes fixed singleton and zero-read cases.

There is an explicit cubic form of (10) depending only on \(p,\rho\). Write
\[
Jf=X^3 q_2(X),\qquad q_2(X)=X^2/5-pX/2+p^2/3.
\]
Because the two interpolants have their defining three roots,
\[
D-FT=H_3 U_2,\qquad Jf-FT_J=H_3 \lambda X^2
\]
for a quadratic \(U_2\) and a scalar \(\lambda\); the second quotient is divisible by \(X^2\) because \(Jf,F\) are and \(H_3(0)\ne0\). At \(p\), \(Jf(p)=p^5/30\), so \(\lambda=p^3/(30H_3(p))\ne0\). Set \(\widehat U=H_3(p) U_2\). Evaluating the first identity at zero and \(p\) gives respectively \(\widehat U(0)=\rho,\ \widehat U(p)=D(p)\), since \(p-t=t\). Differentiating both identities at \(p\) and using (9), together with \(F'(p)=-p^2\) and \((Jf)'(p)=0\), gives
\[
\widehat U'(p)=D'(p)+2D(p)/p.
\]
These three constraints determine \(\widehat U\) as a quadratic uniquely.

The exact polynomial
\[
\boxed{\displaystyle
W_{p,\rho}(X)=\frac{\widehat U(X)Xq_2(X)-p^3D(X)/30}{(X-p)^2}}
                                                               \tag{11}
\]
has degree at most three. The numerator and its derivative vanish at \(p\): use the last two constraints and \((Xq_2)(p)=p^3/30,\ (Xq_2)'(p)=-p^2/15\). Direct multiplication of the two interpolant identities shows
\[
D T_J-Jf T
=-\frac{H_3(X)}{H_3(p)}(X-p)W_{p,\rho}(X).
\]
Consequently (10), at \(x\) distinct from the four known inlet labels, is exactly the necessary equation \(W_{p,\rho}(x)=0\).

This is a **linear recovery of the fresh derivative parameter from one new clock**: the quadratic \(\widehat U\) changes under varying \(\rho\) by \((X-p)^2/p^2\) per unit change, and hence
\[
W_{p,\rho}(0)=p/30\ne0,\qquad
\partial_\rho W_{p,\rho}(X)=Xq_2(X)/p^2.
\]
The quadratic \(q_2\) has discriminant \(-p^2/60<0\) and positive leading coefficient. Thus the actual \(x\) cannot be zero, and at its nonzero real value the displayed coefficient of \(\rho\) is nonzero. Equation (11) determines \(\rho\) uniquely from \(p,x\). The earlier independent fresh-marker equation \(tD'(p)=\rho(20t-2-h)\), \(h=1/(a/t)+1/(b/t)\), then recovers the two reciprocal harmonic roots uniquely as an unordered pair. This uses \(\rho\ne0\), which follows from the true distinct early labels avoiding \(0,p\).

In particular in the still-open both-fresh zero-pool chart with exactly one overlap there are no new complete middle pairs and all five middle labels are distinct. By §5 either the forward first hidden read or the reflected last hidden read is zero. By reflection choose the former. It cannot be at the silent label (there \(v=0,D\ne0\)), nor at any partner of a forward harmonic early singleton (unequal nonfixed peer). Thus it is at one of the two unmatched opposite early singleton partners. Given this one opposite clock and the forward half scale, the whole forward harmonic pair is now fixed by (11) and the true marker calibration. This is a further finite recovery rather than a closure claim about the remaining opposite half scale.

## Replay

The exact symbolic replay checks the cubic division and nonzero slope formula, the Gram determinant identity without division by cubic leader, and the finite path enumeration. The Cauchy, rank and hull deductions are algebraic proofs above.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
