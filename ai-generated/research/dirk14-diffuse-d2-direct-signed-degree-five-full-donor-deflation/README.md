# Full donor-hull deflation of the degree-five ninth

For the [exterior degree-five pair](../dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight/README.md), divide both genuine ninth debts by the **full** earlier-six donor hull, not just the factor at the fifth. The divided action formulas have no pole at an earlier donor unless an independent pivot vanishes. They are equivalent to the original physical ninth comparisons only at separated live receivers. At the verified oriented eight, varying the actual sixth and seventh clocks gives a live local two-control map for these normalized debts on each of the three scalar receiver branches. There is no new common high zero here.

## Divide before solving the literal ninth

Keep the actual signed scalar rule and all eight low rows in this frame. Write $X=\eta Y$, $F_6=\prod_{j=0}^5(Y-y_j)$, and $H_7=\prod_{j=1}^7(X-x_j)$, where $y_0=0$ and $x_j=\eta y_j$. Put $B_3=(X-1)(X-a)(X-b)$, $R=KT/((X-a)(X-b))$ and $\Omega=XB_3 H_7 R$. For the true divided integral $\mathcal I$ write $\mathcal I_Y(Y)=\mathcal I(\eta Y)$. At a proper paid site the height and cardinal base are exactly
$$
 g=\frac{K\eta Y\lambda(Y)}{\mathcal I_Y(Y)},\qquad h=\frac{K\eta Y}{\mathcal I_Y(Y)}.
$$
At the origin both are zero, and all cardinal integrals are live. Let $r_j$ be the degree-five interpolation of the original marked input $gY^j$ on the first six, $J$ the primitive from zero, and $U_j=Q_{j,\mathrm{num}}-P_{\mathrm{num}}(r_j)$ the continued numerator of the actual zero-extra-tap mark. The true current mark column and right-hand side, multiplied by $\mathcal I_Y$, are
$$
 D_j^*=K\eta Y^{j+1}\lambda-\mathcal I_Y r_j,\qquad
 A_j^*=K\eta YU_j-\mathcal I_Y Jr_j,\quad j=0,1,2.
$$
Both polynomials vanish at each of the six original donor sites: the first by original interpolation, the second because each of those first six literal rows already pays the original scalar and marked actions. They also vanish at the zero donor where $r_j(0)=Jr_j(0)=0$. Thus $F_6$ divides both, without a numerical knot limit.

At a separated receiver $z=x/\eta$, keep the first two marked columns $\Delta(y_6),\Delta(y_7)$ in chronological order. Use $(D_j^*/F_6)(z)$ as the third column and $(A_j^*/F_6)(z)$ as the right-hand side. This solves for the first two extra taps scaled by $\mathcal I_Y(z)/F_6(z)$ and for the literal self unchanged. Hence a live divided square is equivalent to a live original square there. No statement at $F_6(z)=0$ promotes a divided solution to a physical row.

## Divide the higher debts on the same hull

For $f=h,Y^6$ let $r_f$ be its actual first-six interpolant and let $J_f=0,Y^7/7$ respectively. Let $B_f$ be the degree-five baseline obtained from the actual normalized outputs minus $J_f$ through the first seven rows divided, at their six proper sites, by the cardinal base $h$. For the high row before the new taps, its numerator relative to this baseline is
$$
 \mathcal B_f^*=\mathcal I_Y(Jr_f-J_f)+K\eta Y\{P_{\mathrm{num}}(r_f)-B_f\}.
$$
It vanishes at all six donors because the baseline is anchored to the actual earlier values, including the zero origin. The self-column numerator for $h$ is $K\eta Y-\mathcal I_Yr_h$, also divisible by $F_6$; for scalar-six it is exactly $\mathcal I_Y F_6$. Consequently the two donor-output differences can be computed in divided form using only quotients and the unchanged seventh/eighth differences.

The original three-site projection needs no separate division by any old donor gap. Let $L:P_2\to\mathbb R$ lift a remainder modulo $R$ to $\langle B_3',XB_3',B_3\rangle$ through the live remainder square and evaluate the lift at the physical eighth $x_7$. At a live root $x$ of $R$, put $Q_x(t)=(R(t)-R(x))/(t-x)$. The [receiver-cardinal formula](../dirk14-diffuse-d2-direct-signed-ninth-residue/README.md) for the actual-minus-target comparison gives the correction factor $B_3(x_7)xH_7(x)L(Q_x)/\mathcal I(x)$. After multiplying by $\mathcal I(x)/F_6(x/\eta)$ this is exactly
$$
 C^*(x)=\eta^6 B_3(x_7)(x-x_6)(x-x_7)L(Q_x).
$$
Here $xH_7(x)/F_6(x/\eta)=\eta^6(x-x_6)(x-x_7)$ as a polynomial identity. The sign displayed is for the residual **actual minus required**, since the allocation moves the required target by the opposite sign. Multiply $C^*$ by the true eighth weighted departure for that same input. Adding the divided baseline residual and the new taps gives the true normalized outputs $\widetilde\Delta_f=\mathcal I(x)\Delta_f/F_6(x/\eta)$. This proves that their common zero is sufficient for these two high comparisons under the stated lower/evaluation/pivot conditions, and necessary at a separated live receiver. It does not provide any tenth or later comparison.

## A genuinely two-dimensional local map

Keep the original exact first five, and move the sixth normalized clock $t_6$ using its original marked height quadratic with the same positive-derivative root. Move the literal seventh normalized clock $\tau$ independently. The other coordinates are the seventh self $d_7$, eighth normalized clock $y$, scale $\eta$ and proposed physical ninth $x$. Use the actual seventh cofactor and scalar inversion for $g_8$ as in the pinned exterior-eight proof. The four equations held fixed are the original eighth mark determinant and $KT(a)=KT(b)=KT(x)=0$.

At each of the three fixed receivers the actual inward four-coordinate Jacobian in $(d_7,y,\eta,x)$ is nonsingular. The replay differentiates the two exact divided debts, preserving all guards and compensating these four equations by their implicit-derivative solve. The resulting $2\times2$ determinant in $(t_6,\tau)$ is respectively in
$$
 (1.06,1.07)10^{-14},\qquad (3.05,3.06)10^{-14},\qquad (4.90,4.92)10^{-12}.
$$
The same replay compares the divided output to the independent original $h$ and scalar-six computations at all three live sites. All earlier nonzero weight, orientation and physical gap guards are strict and persist locally. This is local freedom for the **normalized** residuals, not an existence argument for zero or a rank assertion for an unnormalized residual at a nonzero base. At a common zero the two normalizations have identical rank implications. The [direct fixed test](../dirk14-diffuse-d2-direct-signed-degree-five-exterior-fixed-ninth/README.md) still strictly fails at the base.

## Replay

With SymPy and Python FLINT 0.9.0:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
