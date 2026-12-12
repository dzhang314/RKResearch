# A fourth-stage obstruction in the rank-four mask chart

Work in the [normalized seven-pair real width-twenty DIRK14 chart](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md), with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). Suppose the actual mask \(K\) has rank four. There are two cases considered here:

* **Eight weights:** the literal first class is unweighted. The eight ordinary weighted clocks are [distinct](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-distinct-clock/README.md).
* **Nine distinct weights:** the literal first class is weighted, and the nine ordinary weighted clocks are distinct. The distinctness is a hypothesis in this case.

Then there is a nonzero explicit necessary polynomial on each ordinary hull family, obtained solely from the first four proper class debuts. The ordinary Gauss-eight grid is impossible in the eight-weight case. In the nine-distinct-weight case a formal Gauss-eight degeneration certifies a proper necessary hypersurface, not an actual nine-weight grid. No claim is made about nine repeated weights or an unrestricted stage bound.

## 1. The two projected grade spaces

Use the true physical full class projection \(Q_K\) onto the four unweighted class indicators, taking the earliest raw as the coefficient on each masked class. Let \(\pi\) retain all other coordinates after subtracting these indicators. Thus \(\pi\mathbf1\) is one on unmasked raws and zero at a later raw of a masked pair. Literal first class means its actual pair or exterior singleton, not a pool of all other raws at the same numerical clock.

The parent flag gives \(F_6^0=K,\ \dim F_5=3,\ F_5\subset K\), where the superscript denotes zero actual \(q\)-profile. Choose a true sixth head with nonzero difference on every dirty pair and subtract its \(Q_K\)-part so that it is zero at all omitted earliest raws. Continue to denote this actual head by \(\mathbf h\), or by its values at retained rows. Then
\[
                    \pi F_6=\mathbb R\mathbf h,\qquad
             \pi F_7\subset \mathbf h\mathcal P_1(C)+\mathbb R\mathbf v.
\tag{1}
\]
Here is the second inclusion. The two true \(q\)-profiles of \(\mathbf h,C\mathbf h\) span the grade-seven profile space. Subtracting them from a vector in \(F_7\) leaves a vector agreeing on the two physical raws of each dirty class. It projects to zero on every masked class, and it vanishes on the literal origin class since a pure vector vanishes at the literal first zero raw. Its ordinary weighted values annihilate \(\mathcal P_6\) by the true order-fourteen pairing. In the eight-weight case there are eight distinct weighted clocks, giving a one-dimensional residual. In the nine-distinct-weight case the literal first raw is actually weighted: if its later peer alone carried the weight, both peers would be zero on \(F_6\), contradicting the nonzero head difference. Thus the remainder vanishes at this weighted origin, and again there are eight distinct other weighted clocks and a one-dimensional residual. This proves (1) by the weighted Vandermonde annihilator. On a masked later raw the new vector \(\mathbf v\) is zero; on both raws of an unmasked pair it has their common class value.

Let \(S\) be the eight weighted clocks in the first case, and the eight nonzero weighted clocks in the second. Set \(\mathcal J p(x)=\int_0^x p(u)\,du\). Interpolatory quadrature at the actual distinct weighted nodes gives the following normalization for the residual on \(S\):
\[
 Q_r(x)\coloneqq \prod_{\rho\in S\setminus\{r\}}(x-\rho),
 \qquad
 v_r\coloneqq
 \begin{cases}
  1/\mathcal J Q_r(1), &\text{eight weights},\\
  r/\mathcal J(xQ_r)(1), &\text{nine distinct weights}.
 \end{cases}
\tag{2}
\]
Indeed its weighted profile is the barycentric line on \(S\). The output weights are the integrals of their cardinals, so dividing that barycentric profile by an ordinary weight gives (2). The denominators are nonzero by the hypotheses. In particular \(v_0\ne0\) if a separate weighted class at numerical zero occurs in the eight-weight case. There is no division by a literal origin weight.

## 2. The third diagonal is fixed, with an earned denominator

Let \(a,t,d,e\) be the first four distinct nonzero clocks of retained base-live classes, ordered by their first **physical** occurrences. These exist in either case. The first two need not be numerically sorted. For \(p\in x(x-a)(x-t)\mathcal P_2\) impose the single genuine condition \(Q_Kp(\mathbf c)\in F_5\). The scalar after full class clearing has zero actual input on the prefix through the \(t\)-debut. Hence the projected discrepancy from \(\mathcal Jp(\mathbf c)\) is in \(\pi F_6=\mathbb R\mathbf h\), with values \(-\mathcal Jp\) at \(a,t\).

The two primitive evaluations have rank two: a kernel primitive of degree at most six is a multiple of \(P=x^2(x-a)^2(x-t)^2\), since it has double zeros at \(0,a,t\). The scalar input space has dimension three and this is its exact one-dimensional kernel. After the one mask cut the image has rank at least one. Thus \((h_a,h_t)\ne(0,0)\), and the mask cut on this space is exactly the condition \((\mathcal Jp(a),\mathcal Jp(t))\in\mathbb R(h_a,h_t)\) by codimension one.

In particular \(P'\) passes the full cut and has zero projected discrepancy. The actual strict prefix into the \(d\)-debut is zero on this input after mask compensation: prior retained scalar clocks are in \(0,a,t\), including possible numerical repetitions, and all physical masked entries are cleared. Consequently
\[
                 \delta_d P'(d)=P(d),\qquad \delta_d\coloneqq A_{dd}
\tag{3}
\]
with the index understood as that actual row. Since \(d\notin\{0,a,t\}\), \(P(d)\ne0\) and \(P'(d)\ne0\) are earned. No positivity or clock interval is used.

Let \(\phi_2\) be the degree-at-most-four Hermite scalar input vanishing at \(0,a,t\), with \(\mathcal J\phi_2(a)=h_a,\ \mathcal J\phi_2(t)=h_t\). Construct it by differentiating the degree-at-most-five Hermite interpolant for its primitive on \(0,a,t\). It passes the same cut and its projected discrepancy is \(-\mathbf h\). Thus \(\delta_d\phi_2(d)=\mathcal J\phi_2(d)-h_d\). From now on use the common scaling \(\widehat{\mathbf h}=P'(d)\mathbf h\). Writing \((X,Y)=(h_a,h_t)\), the first three scaled heads are the linear forms
\[
 \widehat h_a=P'(d)X,\qquad
 \widehat h_t=P'(d)Y,\qquad
 \widehat h_d=P'(d)\mathcal J\phi_2(d)-P(d)\phi_2(d).
\tag{4}
\]
This representation contains no division by \(P'(d)\), including on later reduction.

## 3. The three-coordinate trace before the fourth debut

Take all \(p\in x(x-a)(x-t)(x-d)\mathcal P_2\), of degree at most six. The full mask now lies in \(F_6\), so no extra cut is imposed. The three primitive values at \(a,t,d\) are independent: a kernel primitive of degree at most seven has four distinct double zeros \(0,a,t,d\) and must vanish. This is valid for any real role clocks, not just clocks in \([0,1]\) or positive clocks.

The compensated scalar input is zero throughout the actual strict prefix into the \(e\)-debut; every prior unmasked clock is among \(0,a,t,d\), and every masked class is cleared as a whole. The discrepancy after \(A\) has grade seven. By (1) its projected trace there consists of \(\widehat{\mathbf h}\) times an affine polynomial, plus a multiple of \(\mathbf v\). Since the three primitive values are arbitrary, the three-column matrix \([\widehat{\mathbf h},C\widehat{\mathbf h},\mathbf v]\) restricted to \(a,t,d\) is invertible, and the three multiplier coefficients vary independently.

This forbids any physical dirty pair completing strictly before \(e\). At an unmasked completed pair the two primitive values and the two \(\mathbf v\) values agree; their head difference is nonzero, forcing every affine multiplier to vanish at that class clock. At a masked later raw the primitive projection and \(\mathbf v\) are both zero, but its head is nonzero, imposing the same restriction. Each would contradict independent coefficients. An extra separate weighted class at numerical zero in the eight-weight case also cannot debut before \(e\): its primitive is zero there, but the independently variable coefficient of \(\mathbf v\) has \(v_0\ne0\). These deductions use membership of true grade-seven discrepancies on the original prefix, without lower triangularity of a pooled array.

## 4. Four actual equations at the fourth proper debut

On the node set \(0,a,t,d\) let \(\lambda_i\) be the three cardinals for \(r_i=a,t,d\). Define the degree-at-most-six Hermite scalar inputs
\[
 f_i(x)\coloneqq
   \big[(1-2\lambda_i'(r_i)(x-r_i))\lambda_i(x)^2\big]',
 \qquad
 m_i(x)\coloneqq \big[-(x-r_i)\lambda_i(x)^2\big]' .
\tag{5}
\]
Their primitives have zero constant term. The \(f_i\) vanish at all four nodes and have unit primitive evaluation at \(r_i\), zero at the other nodes; \(m_i\) has value \(-1\) at \(r_i\), zero at the other nodes, and its primitive is zero at all four. Put
\[
 \phi\coloneqq\sum_i\widehat h_{r_i} f_i,\quad
 \psi\coloneqq\sum_i r_i\widehat h_{r_i} f_i,\quad
 \omega\coloneqq\sum_i v_{r_i} f_i,\quad
 p_0\coloneqq\sum_i\widehat h_{r_i}m_i .
\tag{6}
\]
With full scalar masking, the first three inputs have projected grade-seven discrepancies \(-\widehat{\mathbf h},-C\widehat{\mathbf h},-\mathbf v\), since these are their three-coordinate evaluations and the trace on those coordinates is invertible.

For the marked input \(p_0(\mathbf c)-Q_Kp_0(\mathbf c)+\widehat{\mathbf h}\), the actual strict prefix before \(e\) is also zero. The prior actual unmasked inputs vanish at \(a,t,d\) by calibration and at the literal origin because its pure head vanishes there. No pair completes, no extra weighted zero class debuts, and the omitted earliest raws of masked classes have cleared scalar and zero head. Thus the projected discrepancy after subtracting \(\mathcal Jp_0\) is zero on \(a,t,d\), hence zero on all retained coordinates in the grade-seven trace. At the literal fourth proper debut, with diagonal \(\delta_e\), all four genuine row equations follow:
\[
 \begin{aligned}
  \delta_e\phi(e)&=\mathcal J\phi(e)-\widehat h_e,&
  \delta_e\psi(e)&=\mathcal J\psi(e)-e\widehat h_e,\\
  \delta_e\omega(e)&=\mathcal J\omega(e)-v_e,&
  \delta_e[p_0(e)+\widehat h_e]&=\mathcal Jp_0(e).
 \end{aligned}
\tag{7}
\]
The \(\omega\) equation is independent of the initial heads.

In the following expressions every scalar is evaluated at \(e\). Put \(W=\omega(e),\ N=\mathcal J\omega(e)-v_e\). Eliminating the two actual unknowns in (7) by multiplication gives two homogeneous linear forms in \((X,Y)\) from (4):
\[
 \begin{aligned}
  U(X,Y)&\coloneqq N(\psi-e\phi)-W(\mathcal J\psi-e\mathcal J\phi),\\
  V(X,Y)&\coloneqq N[W(p_0+\mathcal J\phi)-N\phi]-W^2\mathcal Jp_0 .
 \end{aligned}
\tag{8}
\]
Their coefficient determinant \(D_4\) must vanish, since \((X,Y)\ne(0,0)\). The derivation never divides by \(W\) and remains valid if \(W=0\).

## 5. Explicit necessary hull polynomials and the Gauss checks

Let \(G_4=a t d e\prod_{i<j}(r_i-r_j)\), now with the ordered four roles \(r_i=a,t,d,e\). Let \(Q_v\) be the product of the four fixed denominators from (2) at these roles. Explicit clearing of (8) gives the polynomial \(G_4^{21}Q_v^3D_4\) in the eight weighted nodes of \(S\). Indeed the cardinal denominators in the calibrations divide \(G_4\), so \(f_i\) use at most \(G_4^3\), and \(m_i\) use at most \(G_4^2\). The three heads in (4) use at most \(G_4^3\), hence \(\phi,\psi,p_0\) use at most \(G_4^6\); \(W,N\) use at most \(G_4^3Q_v\). Consequently \(U\) uses \(G_4^9Q_v\) and \(V\) uses \(G_4^{12}Q_v^2\). Multiply the cleared determinant over all ordered four-root roles. This gives a symmetric polynomial in \(S\), hence a polynomial in the coefficients of its monic hull. A true tableau makes its factor from the first four proper debuts zero.

For the eight-weight case the hull is proportional to
\[
                       L_8+\lambda L_7+\mu L_6
\tag{9}
\]
by orthogonality against degree at most five for ordinary \(dx\). For the nine-distinct-weight case the full hull is \(x\) times a polynomial proportional to
\[
                       J_8+\lambda J_7+\mu J_6+\nu J_5
\tag{10}
\]
by orthogonality against degree at most four for \(x\,dx\). In each case use the actual degree-thirteen ordinary exactness on the full hull times the indicated test. Both families thus admit the specialization of \(S\) to the eight roots of \(L_8\): at \((\lambda,\mu)=(0,0)\) in (9), and at \((8/9,0,0)\) in (10), since \(J_8+(8/9)J_7=(17/9)L_8\) by the Legendre recurrence. In (10) this formal full grid has zero ordinary weight at the origin. It reduces no actual grade spaces and never inverts that weight. If \(r\) is a nonzero Gaussian node, \(\mathcal J(xQ_r)(1)=r\,\mathcal J Q_r(1)\) because their difference is the integral of the monic Gaussian hull. Thus both \(v\)-normalizations specialize to exactly the same vector.

The new exact replay checks at \(2141\) and \(3371\) that the Gauss-eight hull splits simply, all denominators in (2) are units and the normalizations agree, and all \(1680\) four-role determinants are nonzero. Hence the symmetric products are nonzero in both coefficient families. For the eight-weight Gauss-eight grid itself this proves impossibility, not just algebraicity. More generally a place at either checked prime where the hull coefficients are integral and specialize to that Gaussian hull cannot support the actual chart: the monic roots are integral with distinct reductions, all clearing factors are units, and the characteristic-zero determinant zero would reduce to a checked nonzero determinant. The remaining parameter loci in (9) and (10) have not been classified.

The standard replay evaluates (8) with cleared diagonals and logarithmic derivatives of cardinals. The direct replay builds Hermite coefficient polynomials and evaluates (7) on the two basis head choices, dividing only by \(P'(d),W\) after verifying they are units at those finite roles. Both agree on a normalized determinant product, not just on a finite-field point search. The characteristic-zero proof of (8) does not assume either residue unit. This is written fourth-stage progress with exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
