# The seventh-self scalar constraint has bidegree at most four by two

A genuinely quadratic cofactor in the degree-five paired topology admits a smaller exact parameterization than the rational one obtained by dividing through the old seventh cofactor pivot. At fixed actual first six and seventh clock $\tau$, the scale equation is a **quadratic in the literal seventh self** $d$ and has degree at most four in physical scale $\eta$. This also describes the regular original linear system when the former auxiliary denominator is zero. No additional physical stage is claimed in this packet.

## An undivided linear system

Use the actual $r_j,e,\rho,p=Je,U_e$ and $u_2=[Y^2]U_e$ from the [quadratic seventh](../dirk14-diffuse-d2-direct-signed-quadratic-seventh/README.md). Evaluate $e,p,U_e$ at the distinct proper $\tau$ in the formulas below. Write
$$
 Z=p-de,\quad L=U_e-d(\tau-\rho),\quad
 A=(\tau-\rho)p-eU_e,\quad V=u_2L_5(\tau).
$$
Here $Z,L$ are affine in $d$, and $Z,L$ and the mixed coefficient $c=U_e(\rho)$ are live on the guarded physical case. The first actual mixed read sets $g_\tau=Z/L$, and then $\Delta_e=A/L$. Use $\lambda=1+sY+qY^2$ and the true continued ratio numerators $U_j^\lambda$ of the three marks, as in the same predecessor. These numerators depend linearly on the coefficients of $\lambda$. Define $C_j$ as the value of
$$
 U_2^\lambda-\rho U_1^\lambda-\tau\lambda U_e
$$
at $\tau$ when the cofactor input is the basis polynomial $\lambda=Y^j$, for $j=0,1,2$. Define $M=Jp(\tau)$ and $f_j=Z C_j+L\tau^jM$. The remaining original mixed condition $B=\tau E_{\rm mark}$, with the notation of the earlier seventh, is precisely $f_0+f_1s+f_2q=0$ after multiplication by the live $L\lambda(\tau)$. In particular the primitive difference is $Yp-J(Ye)=Jp$, with the displayed sign. The extra degree-five identity $d^2\Delta_e\lambda=-g_\tau q V$ gives the second equation:
$$
 f_1s+f_2q=-f_0,\qquad
 A\tau d^2s+(ZV+A\tau^2d^2)q=-Ad^2 .
$$
Together with the first paid mixed read and the live $c$, these are sufficient for all three original seventh marks by the undivided identity of the quadratic-seventh proof. The remaining six taps use the true chronological scalar square. The physical $\lambda$ values must be live, including the value at $\tau$.

## Actual degree cancellation

Do not divide by $ZV+A\tau^2d^2$. Since $f_1-\tau f_0=Z(C_1-\tau C_0)$ and $f_2-\tau f_1=Z(C_2-\tau C_1)$, the full determinant and both Cramer numerators share exactly the known removable factor $Z$ as far as this reduction needs. Divide this factor at the guarded live height and set
$$
 \begin{aligned}
 \Delta&=V f_1+A\tau d^2(\tau C_1-C_2),\\
 S_N&=-V f_0+Ad^2(C_2-\tau^2 C_0),\\
 Q_N&=Ad^2(\tau C_0-C_1).
 \end{aligned}
$$
All have degree at most two in $d$. At live $\Delta$ the physical solution is $(s,q)=(S_N,Q_N)/\Delta$. This includes $ZV+A\tau^2d^2=0$ whenever the original determinant remains live. In that case $1+s\tau=0$ at live $Ad$, but the actual $\lambda(\tau)=q\tau^2$ need not vanish. This is a regular physical possibility, not a permission to treat either a zero mass or a zero marked pivot as live.

Crucially,
$$
 \Delta+S_N\tau+Q_N\tau^2=ZV(C_1-\tau C_0),\qquad
 \Delta\,\lambda(\tau)/g_\tau=L V(C_1-\tau C_0),
$$
where $s_N$ denotes the same numerator $S_N$. Thus the last ratio has only a degree-one numerator in $d$.

Let $G_Y=(Y-\tau)L_5$ be the six proper paid hull and $Q_4$ the [scale-first Jacobi test](../dirk14-diffuse-d2-direct-signed-degree-five-scale-first/README.md). Its original scale equation is equivalent, at the stated live divisors, to the polynomial
$$
 \sum_{i=1}^5\frac{y_iQ_4(\eta y_i)}{g_iG_Y'(y_i)}
           (\Delta+S_Ny_i+Q_Ny_i^2)
 +\frac{\tau Q_4(\eta\tau)}{G_Y'(\tau)}L V(C_1-\tau C_0)=0 .
$$
This is $\Delta$ times the original conditional $\Psi$. It has degree at most four in $\eta$ and at most two in $d$. It does not itself ensure real distinct downstream scalar roots, individually live weights, or any eighth marked comparison. Those are the same original checks in the scale-first reduction.

The source checks the full symbolic cancellation and the exact reconstruction on the established exterior eight, including a live quadratic leading coefficient and original self derivative in the fixed-scale equation. Canonical frozen predecessor bytes are unchanged.

Use SymPy and Python FLINT 0.9.0:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
