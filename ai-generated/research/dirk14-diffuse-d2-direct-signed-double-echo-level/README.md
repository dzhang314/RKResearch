# Two zero-self echoes and the original next marked rank

In the direct signed six-donor geometry, the separated zero-self echo clocks lie on a **quadratic**, not a cubic level. For two prior echo clocks on a nonzero level, a separated ninth with all original low reads cannot use that same zero-mixed mark. Its original marked square is therefore live. This describes the specified causal chart only; it neither excludes regular ninths nor gives an ordinary-order result.

## Hypotheses from the actual lower rows

The first six clocks are distinct, including the first physical origin. The original height is zero at that origin and nonzero at the five proper donors. The true scalar reads through $Y^5$ have the form $Jp+gP(p)$, with $Jp(Y)=\int_0^Y p$ and $P$ the original ratio prescription on these six rows. The true $g,Yg,Y^2g$ reads are $gH,gS,gQ_2$ with $\deg H\le1,\deg S\le2,\deg Q_2\le4$. On scalar inputs of degree through four, $P$ has ratio degree at most three; the fifth scalar ratio has degree at most four. Let $F_6$ be the monic six-clock hull and $L_5=F_6/Y$.

Take $r_j\in P_5$ to be the actual interpolants of $Y^jg$ on all six clocks, $j=0,1,2$. Let $a_5=[Y^5]r_0\ne0$, $\rho=[Y^5]r_1/a_5$, and $e=r_1-\rho r_0$. Interpolation gives
$$
Yr_0-r_1=a_5F_6,\qquad r_2-\rho r_1=Ye.
$$
As in the literal continuation, put $\lambda=1+sY$ at live clock values, and continue $P(Y^5)$ and $Q_2$ by subtracting $sL_5/\lambda$ times their respective quartic leading coefficients. Each new numerator has degree at most four and preserves the same first-six values. Denote the continued scalar operator by $P_s$ and marked ratios by $Q_{j,s}$, with $Q_{0,s}=H,Q_{1,s}=S$.

Put $U_j=Q_{j,s}-P_s(r_j)$ and $U_e=S-\rho H-P(e)$. Then $U_e=U_1-\rho U_0$ is independent of $s$ and has degree at most two. Require $c=U_e(\rho)\ne0$ and define $\ell=(U_e-c)/(Y-\rho)$, $\kappa=1+\ell'$. Let $p=Je$. The true first two marked reads at the old six give $p=\ell e+c r_0$: both sides have degree at most five and agree at the six clocks. Consequently
$$
cJr_0=\kappa Jp-\ell p,\qquad
\kappa J(Ye)=(Y-\ell(0))p-cJr_0 .
$$
At the five proper donors the latter relation transfers to $U_j$ by the original nonzero heights. Multiplication by $\lambda$ leaves both sides of degree at most four, so this transfer is a polynomial identity. For the actual candidate residuals $A_j=zU_j-Jr_j$ at height $z$, $E=A_1-\rho A_0=zU_e-p$, and $B=A_2-\rho A_1$, the undivided result is
$$
\kappa B=(Y-\ell(0))E-cA_0 .
$$

## The quadratic level and why it is nonzero

At a separated candidate with $E=0$, necessarily $U_e(Y)\ne0$: the true donor differences $\Delta_j=zY^j-r_j$, $\Delta_e=\Delta_1-\rho\Delta_0$ satisfy
$$
U_e\Delta_e-(Y-\rho)E=c a_5 F_6(Y).
$$
Thus $z=p/U_e$ there, with $\Delta_e$ live, including when testing a potential zero candidate height. Put $U_2^0=Q_2-P(r_2)$ and $q_*=[Y^4]Q_2-[Y^5]r_2[Y^4]P(Y^5)$. The numerator $pU_2^0-U_e Jr_2$ vanishes at all six donors by the original marks. Moreover $p$ and $Jr_2$ vanish to order at least two at the first physical origin, since their integrands vanish there. Hence
$$
C=\frac{pU_2^0-U_e Jr_2}{YF_6}\in P_2,\qquad
D=q_*p/Y^2-YC\in P_2.
$$
For the second degree bound, the sole possible degree-three contribution cancels: the degree-nine numerator coefficient for $C$ is $q_*[Y^5]p$, while $U_e Jr_2$ has degree at most eight. At live separated positions the continued third residual satisfies the undivided formula
$$
\lambda U_e A_2=YF_6(C-sD)
\qquad\text{when }E=0.
$$
In particular an echo with all three zero-self marked residuals zero has $C(Y)-sD(Y)=0$. Conversely, at a separated root with the above live factors and $c-\kappa\rho^2\ne0$, set $z=p/U_e$. The level pays $A_2=0$, and the mixed identity with $E=0$ pays both $A_0,A_1$.

Here is an open sufficient guard that no level polynomial is identically zero: $p/Y^2$ is a squarefree cubic nonzero at zero, $\gcd(p,U_e)=1$, and $c-\kappa\rho^2\ne0$. If $C-sD=0$ identically, the undivided numerator relation yields $p\mid\lambda U_e Jr_2$, so $p\mid\lambda Jr_2$. But the original interpolation and primitive identities give
$$
Jr_2=(Y+\rho-\rho^2\ell/c)p+(\rho^2\kappa/c-1)Jp.
$$
Thus $p\mid\lambda Jp$. Work over its complex splitting field. At zero, $Jp$ has a zero of order three. At least two of the three simple nonzero roots of $p$ are not a root of $\lambda$, so $Jp$ vanishes at each and its derivative $p$ also vanishes there. That would give $\deg Jp\ge 3+2+2=7$, contrary to $\deg p=5$. The replay also verifies directly at the reference that $C,D$ are coprime quadratics. Outside the stated guards an identically zero level is not discarded by this argument.

## Literal chronology, not a free singular tap

For extra chronological donors beyond the original six, eliminate the first-six scalar square. The true three marked column entries are $\Delta=(\Delta_0,\Delta_1,\Delta_2)^\top$ and the receiver target is $(A_0,A_1,A_2)^\top$. Apply the same row transform to every donor and target: use $\Delta_e$, $\Delta_2-\rho\Delta_1$, $c\Delta_0+\ell(0)\Delta_e+\ell'(\Delta_2-\rho\Delta_1)$. Its determinant is $c$. Since $\Delta_2-\rho\Delta_1=Y\Delta_e$ and $c\Delta_0+\ell(Y)\Delta_e=E$, the transformed column at each clock $Y$ is $(\Delta_e,Y\Delta_e,E)^\top$; the right side is $(E,B,YE-B)^\top$ at the receiver. This uses the original undivided mixed identity, with no division by $\kappa$ or $\lambda$ outside its guard.

After one echo, if the second extra row has $E=0$, its last transformed equation forces $B=0$, and the two independent first entries on the two distinct extra clocks force both the earlier-echo tap and the new self to be zero. Thus two separated roots of one level produce two actual rows with zero self, each using only the original six. Their original mark checks are exactly the three equalities above.

After both echoes, let the next physical receiver be separated from all eight. If $E=0$ at it, the third transformed equation again forces $B=0$, hence $A_0=A_1=A_2=0$ by live $c$. This would be a third separated root of a nonzero quadratic level. Therefore the actual next receiver must have $E\ne0$. Its marked determinant multiplied by $c$ is $\Delta_e(Y_7)\Delta_e(Y_8)(Y_8-Y_7)E$, nonzero. The rank promise is about this literal three-column next marked solve only. Neither another chronology nor an arbitrary repeated-site tableau is covered.

## Replay

Run `PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py` with SymPy and Python FLINT 0.9.0, and compare with `expected.txt`. The replay pins the previous exact six and checks the original primitive identities, the exact degree and coprimality and the polynomial-root guards. The theorem above explains their causal use.
