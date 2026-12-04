# Five-stage dense-three head with fourteen raw stages

This is a genuinely different head and allocation from the F7 mirror families. It uses the classical four-stage RK4 matrix followed by its actual output-value stage, a quadratic dense-three derivative decoder, and a \(5+14\) physical layout. There are separate **strict rational order-nine and order-ten witnesses**. The order-ten replay verifies all 1,205 original rooted weights, and an actual size-five by size-five mixed root fails at order eleven. Both exact scalar rules reach degree twelve. Their tableaus have large coefficients; these are feasibility witnesses, not recommended integrators or unrestricted bound updates.

## 1. Actual dense-three head and stage budget

Let \(A_F\) be the classical RK4 stage matrix with the standard weights appended as its fifth lower-triangular row. The derivative decoder is
\[
 D(X)=(1,X,X^2)
 \begin{pmatrix}
 1&0&0&0&0\\
 -3&2&2&1&-2\\
 2&-2&-2&-1&3
 \end{pmatrix}.
\]
It selects the old origin and output stage at \(0,1\), and \(\int_0^1D\) is exactly the fifth row of \(A_F\). On each actual normalized weight vector \(\mathbf F_t\) through size three, \(D(X)\mathbf F_{t,F}=X^{|t|-1}\); the fifth old stage is truthful through size five. These are rational assertions in the head replay.

Write \(T=1-X,\ K=T(T-1),\ Q=K^2\). For short trees (all immediate children have size at most three), the actual compensated scalar sources through four form \(H_4=(QP_0)'\) (the actual size-four discrepancy in forward coordinates is \(X^3-3X^2/2+X/2\)); through size \(n\ge5\) they span \(H_n=KP_{n-3}\). The pair (old profile, nominal polynomial) has rank eight both for all profiles through size five and for the short ones. At size six the full rank is ten and the short rank nine: an extra original old-profile direction genuinely appears at six. The claims through size five, which generate the low rough mask, are not extrapolated to size six.

Use a raw early rough row \(r\) at \(a=1/4\), eleven distinct nonendpoint honest raw clocks
\[
     (7/100,17/100,29/100,37/100,44/100,53/100,61/100,
       69/100,78/100,86/100,23/25),
\]
the mirror at \(a\), and the retained honest endpoint \(w\) at reflected clock zero. The mirror is physically just before \(w\); all earlier honest rows precede it. The rough weights are \(+1,-1\), with zero pool. The thirteen scalar labels are the eleven genuine nonendpoint clocks and both old endpoints, so cardinal integration gives exact degree twelve; a fraction \(1/8\) at reflected zero is retained at \(w\). The early base rough row is zero, the fourteen physical raw rows use thirteen base coordinates plus the separate mirror, and the total stage count is nineteen.

Every honest row pays \(B E Q'=-E Q\) at its clock. In particular its first such row at \(b=7/100\) uses a single nonzero tap \(-Q(b)/Q'(a)\). Unlike a dense-four head, this does not constrain \(b\) to the F7 special contact: there is only one genuine primitive source to pay. With matching old and mirror size-five discrepancies, the rational rank gives the genuine grade-five mask \(\mathbf R=e_r+e_m\). Its original extension \(A\mathbf R\) has nonzero first honest entry.

## 2. Exact row equations and grade budgets

Write \(z(\mathbf v)=\mathbf v_{\rm base}-ED\mathbf v_F\), \(\delta(\mathbf v)=\mathbf v_m-\mathbf v_r\), and let the mirror row be \(A_r\mathbf v-\nu z(\mathbf v)\). Terminal \(w\) adds \(s\delta(\mathbf v)\), \(\lambda_w s=-a\). With \(Q_j=\lambda^\mathsf T T^j B\), \(D_j=Q_j-\lambda^\mathsf T T^{j+1}/(j+1)\), the actual rooted adjoint is
\[
 d_j^{\rm RK}\mathbf v=(D_j+a^j\nu)z(\mathbf v)
             +\left(\lambda_w T_w^js+\frac{a^{j+1}}{j+1}\right)\delta(\mathbf v).
\]
Use \(D_0=-\nu,D_1=-a\nu,D_2=-\tfrac23av\,\nu\) with \(v=23/25\). Thus \(d_0^{\rm RK}\) is identically zero, \(d_1^{\rm RK}\) only sees the actual mirror difference, and \(d_2^{\rm RK}\) uses \(\nu\) and that difference. No high word condition is substituted for an original mixed root.

For order nine, the exact rational rank-forty-eight solve pays \(\nu EH_6,\ \nu e_r,\ N(EH_5+\mathbb Re_r),\ D_3(EH_5+\mathbb Re_r)\) equal to zero, where \(N=\nu B\). Together with \(H_4\) honesty these make \(\nu\) kill the actual size-six discrepancies and the mirror agree through size seven. This pays every one-large-child condition through nine. The actual two size-four child case at grade nine is a mixed root, but its two primitive errors are localized to the matched, oppositely scored rough pair, and cancel. The literal replay confirms all 486 weights through nine, and a non-scalar order-ten defect \(\approx0.67882532\). The mirror first differs at grade eight; blocking its terminal transmission changes a definite order-nine unary weight.

For order ten put \(V=EH_5+\mathbb Re_r\). The paid rows are
\[
 \begin{array}{c|c}
 \nu&EH_7+\mathbb Re_r\\
 N,\ D_3&EH_6+\mathbb Re_r\\
 \nu TB,\ NB,\ D_3 B,\ D_4&V .
 \end{array}
\]
These suffice because up to the relevant size-seven input no profile has two children of size at least four. Extending a profile adds \(Bz(\mathbf v)\), an endpoint-vanishing cubic compensator from the old head, and a terminal-only mirror difference. The latter has already vanished at every earlier grade where it could enter the tests (and is killed by the zero last coordinate of \(\nu\)). The actual size-six discrepancy is generated by \(EH_6,e_r,BV\); the size-seven discrepancy additionally uses \(B EH_6,TBV,B^2 V\). A mark of the pure rough mask remains proportional to that mask. Thus the displayed rows pay the actual \(d_1,d_2,d_3,d_4\) through the required grades, not just their short parts. The smaller grades use local \(H_4\) honesty and exact scalar moments.

Through order ten, the two-large-child roots now include \(4+5\) as well as \(4+4\) and its single leaf mark. A size-four input's primitive error occurs only at the rough pair; a size-five input's primitive values agree at those two copies, since \(\nu\) kills actual size-five discrepancies. Hence the true two-error term cancels, and the single errors are the already paid marked roots. No honest \(H_5\) primitive claim is needed for this grade. The first mixed root with both child sizes five is one grade later.

## 3. How the further exact solve is paid

Use the barycentric cofactor \(L_i=1/(K(T_i)R'_{11}(T_i))\) at the eleven nonendpoint honest clocks. The fixed last two literal columns pin the values of the quadratic cofactor for \(\nu\). In the order-ten packet its remaining coefficient is
\[
          -284293699539885250157/5645774062500000000000000 .
\]
It is fixed by the actual third-last column and \(N=\eta(T-v)\nu\), where \(\eta=v/(3v-2T_{\mathrm{penult}})=23/26\). The one- and two-/three-receiver linear systems supply that \(N\) condition before any interior solve. The fourth-last literal donor has four available receivers; its pure \(Q_0,Q_1,Q_2\) and \(N\) determinant is nonzero. Those four last literal columns then determine \(D_3\)'s cubic cofactor. The raw linear system pays \(D_3 B\) and \(\nu T B\) on \(V\); \(NB\) follows from \(N=\eta(T-v)\nu\), so it is not a separate hidden nonlinear equality. The exact rational replay checks all 69 equations at rank 66 and verifies the resulting literal \(N\) and \(D_3\) covectors before inspecting original trees.

All 1,205 original rooted weights are exactly correct through ten. The first mirror separation is at size nine; blocking the terminal tap changes a size-ten unary condition. The scalar moments remain exactly correct through degree twelve, while an explicit actual size-five by size-five two-child root has nonzero residual at order eleven. This pinpoints the new obstruction, with no claim of numerical usefulness for the large coefficients in this sample.

## 4. What the next mixed gate requires

For this single-zero-pool-mirror dense-three layout, increasing the ordinary order to eleven requires a genuinely signed mixed Gram equality. Independently of any pointwise ansatz, the original size-nine and size-ten order conditions match the rough size-four primitive error on the signed pair and force \(\nu\) to kill the actual size-five source space. Indeed use respectively the order-five unary conditions, and the true mixed size-four by size-five roots and the original product \(\mathbf R\odot A\mathbf R\) at grade ten. Thus \(\nu_r=0\) at such a tableau.

The actual grade-six vector \(L_{\rm rough}=A\mathbf R\) is nonzero at the first honest contact and has zero old and nominal components. Independently, choose a linear combination of actual short sources through size five with compensated polynomial \(h=K\). Its primitive error vector \(U\) has nonzero old endpoint coordinate \(-\int_0^1h\), while \(L_{\rm rough}\) is zero there. If the old endpoint has nonzero output weight, then on the honest rows plus that scored endpoint these give two independent real vectors. The size-eleven mixed roots, including the actual \(L_{\rm rough}^2\) and \(L_{\rm rough}U\) combinations after subtracting the exactly marked scalar terms, require all three weighted inner products of these two vectors to be zero. Both old origin and signed rough contributions disappear in this Gram; the rough primitive errors match at the two copies. Thus at least two positive and two negative honest/old-endpoint scores on the nonzero defect support are necessary. This holds even if the first honest clock is moved to \(a+Q(a)/Q'(a)\). At ordinary order twelve the same mixed condition with one additional leaf is also required.

Choosing that special first clock and making all honest rows exact on the zero-integral part \((QP_1)'\subset H_5\) may shrink the higher mixed error space to the two actual directions just identified. It cannot remove them. The resulting signed Gram problem is a distinct next target, not a further mirror-cofactor search in the already exhausted F7 head.


## 5. Exact signed Gram subscope and its independent marked obstruction

The skinny-honest route was tested without assuming that neutralizing its error squares pays a whole mixed root. Set \(a=6/25\), use its true one-donor contact \(b=27/65\), and take the remaining chronological honest clocks
\[
 (59/100,93/100,51/100,67/100,17/20,19/25,1/20,3/20,7/20,1/4).
\]
The compensated honest rows are exact on both derivatives \(Q',(TQ)'\). The \(F5\) rank-two \(N\) linear core is feasible at rank 69 with nine free coordinates, and its two full order-five error directions on honest rows plus old endpoint are precisely \(L=B e_r\) and
\[
                U=B E K-JK .
\]
At the old scored endpoint \(L=0,\ U=1/6\); both old-origin errors are zero. For genuine size-five sources the two-mode reduction uses the actual old/nominal rank and the narrow cofactor solve, not an assumption that every size-five profile is short.

Three independent affine controls move the two defects. At the fixed scalar mesh with retained endpoint score \(1/8\), a certified real zero of the three equations
\[
 \sum_{\rm hon}\lambda_iL_i^2=0,\qquad
 \sum_{\rm hon}\lambda_iL_iU_i=0,\qquad
 \sum_{\rm hon}\lambda_iU_i^2+\lambda_{F,\mathrm{end}}/36=0
\]
exists. It is isolated by a rational-centered, fixed-derivative quadratic contraction. The companion `thin-signed-gram-partial.py` also replays all 1,205 original orders through ten, but detects an actual size-eleven mixed residual near \(-0.0000326124894\). There is no order-eleven claim: the two exactly marked **single-error** terms of a \(5+5\) root must land too. They are \(D_5\) on \(EH_5\)'s integral-bearing part and on the real grade-five rough mask. The zero-integral part is already paid by skinny honesty.

Adding precisely those two linear \(D_5\) rows leaves a one-dimensional effective defect line at this fixed mesh (rank 71 before the Gram). The three exact quadratics at endpoint score \(1/8\) have gcd one. The obstruction also survives a free split of the fixed total scalar score at the old and retained endpoint. Write \(\rho_w=1/\lambda_w\) and let \(x=W_{w,r}\), \(y=W_w EK\) be literal weighted terminal reads. The two terminal contributions change the mixed Gram by exactly \(\rho_w(x,y)^\mathsf T(x,y)\) plus a split-independent matrix; the linear \(\lambda_w(1/6)^2\) term cancels against the old endpoint. For \(x\ne0\), eliminating \(\rho_w\) with the first diagonal leaves polynomials of degrees two and three with exact gcd one in the remaining affine control. For \(x=0\), the first diagonal and \(x\) have gcd one as well. The separate `thin-order11-mixed-fixed-mesh-veto.py` does both exact eliminations. This veto is limited to the given rational clock mesh and the stated rank-two/cubic/skinny linear core; it neither closes moving F5 nodes nor assigns the obstruction to all dense-three methods.
