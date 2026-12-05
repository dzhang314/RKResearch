# Exact minimizers of the unscaled grade-five residual norms for ERK4(4)

Consider all real strictly lower-triangular four-stage RK tableaux of order four. For each order-five rooted tree \(t\), use the unscaled relative residual
\[
 r_t\coloneqq t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1.\tag{1}
\]
We prove three global optima, each with a unique Tableau: the minimum of the lexicographically decreasing list of absolute residuals (successive minimax), the minimum of \(\|\mathbf r\|_1\), and the minimum of \(\|\mathbf r\|_2\). This does not assert uniqueness for the ordinary infinity norm: its minimum is one and is attained by many methods. The proofs include exceptional/degenerate clock configurations.

The exact results are:

| Objective | \(c_2\) | \(c_3\) | Optimum |
|--|--:|--:|--|
| Successive minimax | .3586867818022830 | .6345598564255150 | third remaining absolute residual .1032830454942924 |
| \(L_1\) | .3995229147526347 | .6000000000000000 | 1.5530233376832816 |
| \(L_2\) | .3769265557839361 | .5911475664616956 | 1.0439412596990007 |

The first and second unavoidable residual magnitudes are \(1,1/4\) in the lexicographic optimization. The complete residuals, tableau coefficients, and comparative norms appear in Section 6. Exact algebraic definitions, not rounded tableaux, specify the optimizers.

## 1. Reduce all four-stage tableaux to two clocks where needed

Write \(u=c_2,v=c_3,w=c_4\), \(d=(A\mathbf c)_3\), \(d_4=(A\mathbf c)_4\), and \(z=a_{43}\). The order-four chain condition gives
\[
 b_4 z d=\frac1{24},\qquad d=a_{32}u .\tag{2}
\]
In particular \(b_4,z,d,u\) are nonzero. Since
\(A\mathbf c^{\odot2}=uA\mathbf c+zv(v-u)\mathbf e_4\),
the order conditions for \(\mathbf b^{\mathsf T}\!A\mathbf c\) and \(\mathbf b^{\mathsf T}\!A\mathbf c^{\odot 2}\) imply
\[
 (2-4u)d=v(v-u).\tag{3}
\]
The vector \(\mathbf c^{\odot2}-u\mathbf c-(2-4u)A\mathbf c\) is supported at stage four. Its pairing with \(\mathbf b^{\mathsf T}\) is \(1/3-u/2-(2-4u)/6=u/6\ne0\). Therefore this vector spans \(\mathbb R\mathbf e_4\). Also \(\mathbf c\) is nonzero at stage two, \(A\mathbf c\) starts at stage three and is nonzero there, and \(\mathbf1\) is nonzero at stage one. It follows that \(\mathbf1,\mathbf c,\mathbf c^{\odot2},A\mathbf c\) form a basis.

The order conditions of order at most four say that the row \(\mathbf b^{\mathsf T}\!A-\mathbf b^{\mathsf T}(I-C)\), \(C=\operatorname{diag}(\mathbf c)\), annihilates that basis. Hence
\[
 \mathbf b^{\mathsf T}\!A=\mathbf b^{\mathsf T}(I-C).
 \tag{4}
\]
Its last component implies \(w=1\) by (2). Its third component and (2) give \(b_3(1-v)d=1/24\), so \(v\ne1\) and \(b_3\ne0\). In particular,
\[
 b_3d=\frac1{24(1-v)},\qquad
 b_4d_4=\frac{3-4v}{24(1-v)} .\tag{5}
\]
These statements hold for every real four-stage order-four explicit tableau, without nondegenerate-clock assumptions.

Define the residual coordinates
\[
 U\coloneqq\frac{5u-2}{2},\qquad
 V\coloneqq\frac{5v-3}{3},\qquad
 W\coloneqq-\frac{12UV+2U-3V+2}{15},\qquad
 Q\coloneqq20\,\mathbf b^{\mathsf T}(A\mathbf c)^{\odot2}-1.
 \tag{6}
\]
All nine grade-five residuals are determined by these four:

| Butcher weight vector | Tree factorial | Residual |
|--|--:|--:|
| \(A^3\mathbf c\) | 120 | \(-1\) |
| \(CA^2\mathbf c\) | 30 | \(1/4\) |
| \(A^2\mathbf c^{\odot2}\) | 60 | \(U\) |
| \(CA\mathbf c^{\odot2}\) | 15 | \(-U/4\) |
| \(AC A\mathbf c\) | 40 | \(V\) |
| \(C^2 A\mathbf c\) | 10 | \(-V/4\) |
| \(A\mathbf c^{\odot3}\) | 20 | \(W\) |
| \(\mathbf c^{\odot4}\) | 5 | \(-W/4\) |
| \((A\mathbf c)^{\odot2}\) | 20 | \(Q\) |

For the first two rows use strict triangularity, (2), and \(c_4=1\). The third follows since \(A^2\mathbf c^{\odot2}\) has only last component \(zdu\); the fourth follows from \(A\mathbf c^{\odot2}=uA\mathbf c+zv(v-u)\mathbf e_4\). Equation (5) gives \(\mathbf b^{\mathsf T} C^2A\mathbf c=(3-v)/24\), so the sixth row follows and (4) gives the fifth. The componentwise identity \(\mathbf c\odot(\mathbf c-u\mathbf1)\odot(\mathbf c-v\mathbf1)\odot(\mathbf c-\mathbf1)=0\) and the quadrature moments give \(\mathbf b^{\mathsf T}\mathbf c^{\odot4}=[3-(u+v)+2uv]/12\), yielding the eighth row and, by (4), the seventh. Thus the residual profile is unconditional up to this point.

For the optimization regions below, we will always have \(0<u<1/2<v<1\), \(u<v\), and \(D_1=3-4(u+v)+6uv>0\). On those regions the four clock nodes are distinct. The quadrature conditions through cubic degree uniquely determine the weights:
\[
 \begin{split}
 b_4&=\frac{D_1}{12(1-u)(1-v)},\\
 b_3&=\frac{2u-1}{12v(v-u)(v-1)},\\
 b_2&=\frac{2v-1}{12u(u-v)(u-1)},\\
 b_1&=1-b_2-b_3-b_4 .
 \end{split}\tag{7}
\]
Equations (2), (3), (5) then determine \(A\) uniquely:
\[
 \begin{split}
 d&=\frac{v(v-u)}{2-4u},&
 d_4&=\frac{(3-4v)(1-u)}{2D_1},\\
 a_{21}&=u,&
 a_{32}&=d/u,& a_{31}&=v-a_{32},\\
 a_{43}&=\frac1{24b_4d},&
 a_{42}&=(d_4-a_{43}v)/u,&
 a_{41}&=1-a_{42}-a_{43}.
 \end{split}\tag{8}
\]
Conversely these formulas satisfy all eight order conditions: the quadrature conditions hold by (7); the chain condition by the definition of \(a_{43}\); the two conditions pairing \(A\mathbf c\) and \(CA\mathbf c\) follow from (5); and (3) gives the condition pairing \(A\mathbf c^{\odot2}\). In particular every point in our bounded regions is feasible. The companion script verifies all eight identities and all nine residual expressions as exact rational identities in \(u,v\).

Using (5) and (8), write \(Q\) solely in terms of \(U,V\):
\[
 Q=\frac5{6(1-v)}
 \left[\frac{v(v-u)}{2-4u}
 +\frac{(3-4v)^2(1-u)}{2D_1}\right]-1=\frac{N}{D},
 \tag{9}
\]
where
\[
 \begin{split}
 D&\coloneqq4(1-4U)(36UV-4U-24V+11),\\
 N&\coloneqq56U^2V+16U^2-180UV^2+172UV+22U
             +120V^2+41V+6 .
 \end{split}\tag{10}
\]
All later localization boxes have \(D>0\). We do not apply (7)--(10) to any exceptional clock configuration until the residual bounds have excluded it.

## 2. Successive minimax: a unique optimizer

The fixed chain residual is one in magnitude, and the fixed \(CA^2\mathbf c\) residual is \(1/4\). A tableau given by (7)--(8) at \(U=-13/125,V=7/125\) has \(W=-24283/234375,\ Q=3677261/36367364\) and
\(\max(|U|,|V|,|W|,|Q|)=13/125<1/4\).
Thus the first two lexicographic minima are indeed one and \(1/4\). Minimizing the third entry is exactly the minimization of
\[
 m=\max(|U|,|V|,|W|,|Q|).
\]
We may restrict to \(|U|,|V|\le R=13/125\), which forces \(224/625\le u\le276/625\), \(336/625\le v\le414/625\). In particular all exceptional clocks are excluded. This restriction follows from unconditional residual identities, even for a degenerate tableau.

**Monotonicity.** On the box just stated, \(W\) is strictly decreasing in \(U\) and strictly increasing in \(V\). Also \(Q\) is strictly increasing in both coordinates, as follows. Differentiating (9) with respect to \(u\), its sign is the sign of
\[
 (2v-1)\left[\frac{2v}{(2-4u)^2}
             -\frac{(3-4v)^2}{2D_1^2}\right].
\]
Since \(u>1/3,\ 1/2<v<3/4\),
\(D_1=(1-2u)(3-4v)+2u(1-v)\ge2(1-2u)(3-4v)\);
the displayed expression is positive. To see the other derivative, set \(a=1-2u,\ x=1-v\), so \(D_1=(1+3a)x-a\). Partial fractions in (9) give
\[
 Q=\frac{-7a^2+6a-15}{24a(3a+1)}
       +\frac{5x}{12a}
       +\frac{5(a-1)^2(a+1)}{24a(3a+1)D_1}.
\]
Hence \(Q_v>0\) exactly when \(D_1^2<4u^2(1-u)\). On this box \(D_1\) decreases in both coordinates and \(4u^2(1-u)\) increases in \(u\). At the lower corner their difference \(4u^2(1-u)-D_1^2=367515319/152587890625>0\), proving the second monotonicity.

**Locate the first feasible maximum.** If the four residual magnitudes are all at most \(m\), then \(U\ge-m\) and \(W(-m,V)\ge W(U,V)\ge-m\). Thus
\[
 V\ge V_*(m)\coloneqq\frac{2-17m}{3+12m}.\tag{11}
\]
Since \(V\le m\), necessarily \(m\ge(\sqrt{31}-5)/6\). Within this interval up to \(R\), \(V_*(m)>0\) and decreases strictly. The strict monotonicity of \(Q\) shows that feasibility requires \(Q(-m,V_*(m))\le m\). The difference \(Q(-m,V_*(m))-m\) strictly decreases, and equals
\[
 -\frac{P(m)}{12(4m+1)^2(44m^2+32m-1)},\quad
 P(m)\coloneqq8448m^5+10976m^4-2164m^3-944m^2+611m-52.
 \tag{12}
\]
The denominator is positive on the feasible interval. The signs at \(103/1000,13/125\) are opposite (the polynomial is negative then positive). There is exactly one root \(m_*\) in this bracket. At \(U=-m_*,V=V_*(m_*)\), we have \(W=-m_*,Q=m_*\), and \(0<V_*(m_*)<m_*\), giving feasibility. Any other point with residual maximum at most \(m_*\) has \(U\ge-m_*,V\ge V_*(m_*)\); strict monotonicity forces equality in both. Thus there is a unique tableau already at the third lexicographic level. The complete decreasing list is
\[
 (1,\;1/4,\;m_*,\;m_*,\;m_*,\;V_*(m_*),\;m_*/4,\;m_*/4,\;V_*(m_*)/4).
 \tag{13}
\]
The quintic root has \(m_*=.103283045494292446271911653158\ldots\); \(V_*(m_*)=.0575997607091916185481495686\ldots\). Exact sign tests isolate it within a rational interval of width \(10^{-25}\). No multivariate numerical optimization is needed for this result.

## 3. Global \(L_1\) optimum

From the unconditional residual profile, define the variable part
\[
 F_1\coloneqq\|\mathbf r\|_1-\frac54
   =\frac54(|U|+|V|+|W|)+|Q|.\tag{14}
\]
At \(U=V=0\), \(W=-2/15,Q=3/22\), so the minimum is at most \(10/33\). Put \(t=|U|+|V|\). Any potentially improving point has \(t\le8/33\). Then \(2+2U-3V+12UV\ge2-3t-3t^2>0\), so \(W<0\), and
\[
 F_1\ge\frac16+t-\frac{t^2}4.
\]
This last lower bound increases over \(0\le t\le8/33\) and at \(t=3/20\) is larger than \(10/33\). Hence all minimizers have \(|U|,|V|<3/20\). The clock inequalities needed for (7)--(10) hold on this square; in particular \(u\in[.34,.46]\), \(v\in[.51,.69]\). All degenerate tableaux have therefore been excluded without using any generic formulas at them.

**Exact global localization.** We use a small finite polynomial positivity certificate to exclude the exterior of the central square \(|U|,|V|<1/100\). Partition each coordinate at
\(-3/20,-1/100,0,1/100,3/20\). There are twelve rectangles outside the central square. On each such rectangle the signs \(\sigma_U,\sigma_V\in\{-1,1\}\) of the coordinates are fixed, \(W<0\), \(D>0\), and
\[
 D(F_1-10/33)\ \ge\
 D\left[\frac54(\sigma_U U+\sigma_V V-W)-\frac{10}{33}\right]+N .
 \tag{15}
\]
The polynomial on the right has strictly positive Bernstein coefficients on each of the twelve rectangles (all checked exactly, with no subdivision). Thus \(F_1>10/33\) there.

For clarity, the certificate uses only the following elementary fact. On a rational rectangle, transform a polynomial into the monomial basis \(x^iy^j\) on \([0,1]^2\). If its bidegree is \((m,n)\) and its power coefficients are \(p_{ij}\), the corresponding Bernstein coefficients are
\[
 B_{kl}=\sum_{i\le k,j\le l}p_{ij}
 \frac{\binom{k}{i}}{\binom{m}{i}}
 \frac{\binom{l}{j}}{\binom{n}{j}}.
\]
The Bernstein basis is nonnegative and sums to one. Thus strict positivity of every rational \(B_{kl}\) proves strict positivity of the polynomial on the whole rectangle. The implementation performs these integer/rational calculations directly; if needed it can bisect the rectangle by exact de Casteljau midpoint subdivision. Neither sampling nor floating-point interval endpoints are used for any exclusion.

**One-dimensional minimization.** On the remaining central square, \(N>0\) and
\[
 \left|\partial_V\left(-\frac54 W+Q\right)\right|<\frac54
 \tag{16}
\]
by exact Bernstein positivity of \(N\) and of the numerators of \(5/4\pm\partial_V(-5W/4+Q)\) after multiplication by \(D^2\). Therefore \(F_1\), for fixed \(U\), decreases strictly up to \(V=0\) and increases strictly thereafter. The minimizer must have \(V=0\). Put
\[
 q(U)\coloneqq Q(U,0)=\frac{(U+1)(8U+3)}{2(4U-11)(4U-1)} .
\]
It is positive and strictly convex on \([-1/100,1/100]\):
\[
 q''(U)=\frac{40(224U^3-48U^2-318U+329)}
                 {(4U-11)^3(4U-1)^3}>0 .
\]
Also \(q'>0\) throughout this interval (check the lower endpoint and use convexity). Thus for \(U\ge0\) the objective increases strictly. For \(U<0\), its derivative is \(q'(U)-13/12\). Clearing its positive denominator gives the unique stationary point in this interval as the root of
\[
 3328U^4-19968U^3+37888U^2-14208U-17=0 .
 \tag{17}
\]
The signs of this polynomial at \(-.001193,-.001192\) are respectively positive and negative. Strict convexity and the feasible compact localization prove that this is the unique global minimizer. Denote the root by \(U_1\); it is
\(-.00119271311841333534488410431\ldots\).
The exact minimum is \(5(1-U_1-W(U_1,0))/4+Q(U_1,0)\), about \(1.55302333768328161751\).

## 4. Global \(L_2\) optimum

The variable part of the squared norm is
\[
 F_2\coloneqq\|\mathbf r\|_2^2-\frac{17}{16}
 =\frac{17}{16}(U^2+V^2+W^2)+Q^2 .
 \tag{18}
\]
At the feasible rational point \(U=-29/500,V=-3/200\), it is \(31007402373082929753997/1135228451841000000000000<27314/10^6\). Therefore every minimizer has \(|U|,|V|<1/6\), since \(F_2\ge17(U^2+V^2)/16\). That square again lies entirely in the generic-clock region used in (7)--(10) (allowing \(v=1/2\) at the irrelevant boundary), and every point is feasible. This excludes all degenerate tableaux globally.

Let \(B=[-.07,-.045]\times[-.025,-.004]\). Partition the square \([-1/6,1/6]^2\) at the four coordinate boundaries of \(B\). On the eight exterior rectangles, the polynomial
\[
 \left[\frac{17}{16}(U^2+V^2+W^2)-\frac{27314}{10^6}\right]D^2+N^2
 \tag{19}
\]
is strictly positive by the exact Bernstein certificate; all rectangles certify immediately except one which needs one midpoint bisection. Thus \(F_2\) exceeds our feasible upper bound outside the interior of \(B\).

On \(B\), the Hessian \(H=\nabla^2 F_2\) satisfies \(H-I\succ0\). To verify this claim, set \(L=17(U^2+V^2+W^2)/16\), \(x_1=U,x_2=V\), and \(g_i=2NN_iD-2N^2D_i\), where subscripts denote partial derivatives. Then
\[
 D^4 H_{ij}=D^4 L_{ij}+D\partial_jg_i-3g_iD_j.
 \tag{20}
\]
Both the first principal minor and the determinant of \(D^4(H-I)\) have strictly positive Bernstein coefficients over \(B\), using the same rational computation (no subdivision). This proves strong convexity on \(B\).

Existence of a minimum follows from compactness on the original square, since the objective is continuous there and all points reconstruct valid tableaux. Global localization puts every minimum strictly inside \(B\). Strong convexity yields exactly one stationary point there, hence the unique global minimizer. Its exact algebraic definition is the common zero in \(B\) of the two degree-twelve polynomials
\[
 D^3L_i+2NN_iD-2N^2D_i=0,\qquad i=1,2 .
 \tag{21}
\]
This implicit algebraic specification avoids a potentially much longer univariate resultant; uniqueness of the common zero within the rational box has already been established.

For numerical display, the minimizer is
\[
 \begin{split}
 U_2&=-.05768361054015986153099314059147\ldots,\\
 V_2&=-.01475405589717396413276012891956\ldots .
 \end{split}
\]
The stated values are independently certified in a rational ball of radius \(10^{-23}\). Indeed at the fixed rational center
\[
 \left(-\frac{2884180527007993076549657}{50000000000000000000000000},
       -\frac{1475405589717396413276013}{100000000000000000000000000}\right),
\]
the exact squared gradient norm is less than \(10^{-46}\). Since \(H\succeq I\) on the segment to the unique stationary point, the distance to that point is at most the gradient norm. Strong convexity also bounds the objective gap by half the squared gradient norm. The squared minimum including the constant \(17/16\) is \(1.089813353701936335699486010137333529870\ldots\), with the exact evaluation at this rational center differing by less than \(5\cdot10^{-47}\). Its square root is about \(1.0439412596990006581\).

## 5. Scope of degeneracy exclusion

For all methods, \(u\ne0,\ v\ne1\) by (2), (4). If \(u=1/2\), (3) forces \(v=0\) or \(v=u\). If \(u\ne1/2\), equation (3) and \(d\ne0\) force \(v\ne0,u\). If \(u=1\), the quadrature identity \(b_4(1-u)(1-v)=D_1/12\) forces \(v=1/2\). These are the exceptional clock cases in the reconstruction. We have not silently divided by any of their vanishing expressions: each minimization first confines all potentially optimal tableaux using unconditional residuals (6). In particular \(|U|=1/4\) for \(u=1/2\) and \(|U|=3/2\) for \(u=1\), both incompatible with every derived optimality region. Every other exceptional configuration is similarly ruled out by the clock ranges. Thus all three uniqueness conclusions are over the entire real ERK4(4) variety, not merely a chosen generic family.

## 6. Comparative numerical tableaux

Exact coefficients for the new methods are recovered via (7)--(8) from their unique roots. The following are rounded display values only. List the six potentially nonzero entries of \(A\) in row order, then the four weights.

| Method | \(a_{21}\) | \(a_{31}\) | \(a_{32}\) | \(a_{41}\) | \(a_{42}\) | \(a_{43}\) |
|--|--:|--:|--:|--:|--:|--:|
| Lex minimax | .358686781802 | -.228863432608 | .863423289034 | .689836598825 | -.653438193226 | .963601594401 |
| \(L_1\) optimum | .399522914753 | -.149112901968 | .749112901968 | .433106124891 | -.344689652877 | .911583527986 |
| \(L_2\) optimum | .376926555784 | -.091311940586 | .682459507048 | .475349206443 | -.541074866262 | 1.065725659820 |

| Method | \(b_1\) | \(b_2\) | \(b_3\) | \(b_4\) |
|--|--:|--:|--:|--:|
| Lex minimax | .138818982774 | .353402311453 | .368157264369 | .139621441403 |
| \(L_1\) optimum | .152694851571 | .346534020841 | .348048524139 | .152722603449 |
| \(L_2\) optimum | .149884982800 | .301950522749 | .396176350490 | .151988143961 |

All five compared methods share the unavoidable leading two residual magnitudes (one and \(1/4\)). The other seven determine their third lexicographic entry.

| Method | Third lexicographic magnitude | \(L_1\) | \(L_2\) |
|--|--:|--:|--:|
| Classical RK4 | .250000000000 | 2.229166666667 | 1.118228075027 |
| 3/8 rule | .166666666667 | 1.800925925926 | 1.059861668252 |
| Lex minimax | **.103283045494** | 1.683490360117 | 1.048504018403 |
| \(L_1\) optimum | .135064565138 | **1.553023337683** | 1.048612323950 |
| \(L_2\) optimum | .129273850212 | 1.578234689181 | **1.043941259699** |

Classical RK4 has exact \(L_1=107/48,L_2^2=2881/2304\); the 3/8 rule has \(L_1=389/216,L_2^2=52409/46656\). These are direct evaluations, including the degenerate classical clock case. The norms do not choose one common optimum.

## 7. Replay

Requires Python and SymPy. All certificate arithmetic uses rational numbers, apart from explicitly identified numerical display. The scripts are independent of the main repository build and require no Lean compilation.

    python exact_lex.py > exact-lex.txt
    python exact_norms.py > exact-norms.txt
    python tables_report.py > tableaux.txt

The certificate checks every identity in the generic reconstruction and residual table, the quintic relation and strict monotonicity bounds, every Bernstein positivity assertion including the Hessian certificate, and the rational root/gradient isolations. No Lean proof is asserted yet. The optimization discovery scripts are not required for replay.
