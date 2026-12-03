# A zero fifth physical weight cannot feed this fixed lower bank's live sixth

For the true [fixed first-five calibration](../dirk14-diffuse-d2-direct-signed-double-echo-level/README.md), **no separated sixth** with the same stipulated low scalar and marked reads can have zero fifth-donor tap. The sixth clock, self and height are arbitrary real numbers in this test. This gives an undivided local obstruction to joining positive and negative fifth-weight sectors in the direct signed construction. It does not exclude an arbitrary method with a zero weight, a different first-five calibration, a clock collision, or a zero sixth weight.

## The actual sixth test

Write the normalized first-five clocks as $0,1,2/3,3/4,v$ with $v=4/3$, and their actual heights as in the pinned exact first-five source. Let $L_4$ and $L_5=(Y-v)L_4$ be the monic hulls of the first four and first five. For a separated new clock $t$, keep the demanded normalized lower scalar values $Jp(t)+gP(p)(t)$ for $p\in P_4$ and the two original marked values $gH(t)$ and $gS(t)$ on the inputs $g$ and $Yg$. Here $g$ on the output side is the actual sixth height, $J$ is the primitive from zero, and $P,H,S$ are the actual calibrated first-five maps. No condition on their signs is used.

Let $r_0,r_1\in P_4$ interpolate the first-five inputs $g,Yg$ and let $a_4=[Y^4]r_0$. Then
$$
 Yr_0-r_1=a_4L_5
$$
by its five known vanishing sites. Write $B_0=H-P(r_0)$, $B_1=S-P(r_1)$, and let $d$ be the literal sixth self, not a fitted independent later component. Subtracting the scalar actions on $r_0,r_1$ from the actual two marked actions gives
$$
 d(g-r_0(t))=gB_0(t)-Jr_0(t),\qquad
 d(tg-r_1(t))=gB_1(t)-Jr_1(t).
$$
These equalities hold regardless of the fifth tap: the interpolants agree on all previous donors, and only the true sixth input differs.

Now suppose the fifth tap is zero. The polynomial $L_4$ is zero at every other earlier donor, so the original scalar equality becomes
$$
 dL_4(t)=JL_4(t)+gP(L_4)(t).
$$
The guard $L_4(t)\ne0$ is actual separation. Clear this equation into the two marked equations. Subtracting $t$ times the first from the second and dividing by $L_4(t)$ yields the affine scalar test $\mathcal A(t)g+\mathcal B(t)=0$, where
$$
\begin{aligned}
 \mathcal A&=a_4(Y-v)P(L_4)-B_1+YB_0,\\
 \mathcal B&=a_4(Y-v)JL_4+Jr_1-YJr_0 .
\end{aligned}
$$
The exact field replay gives degrees $2,5$ and $\gcd(\mathcal A,\mathcal B)=1$. Thus a compatible real clock cannot have $\mathcal A(t)=0$; the Bézout identity over the embedded old field excludes the simultaneous zero. At the live slope set $C=-\mathcal B$, so $g=C(t)/\mathcal A(t)$.

The cleared remaining original equation is the polynomial
$$
 (C-r_0\mathcal A)\bigl(\mathcal A\,JL_4+C\,P(L_4)\bigr)
   -L_4\mathcal A\bigl(CB_0-\mathcal A\,Jr_0\bigr).
$$
It is exactly a nonzero constant times $Y^2L_5(Y)^2$ in the old field, not a residue or a sign estimate. It cannot vanish at any separated real sixth. This calculation does not divide by its height, its self, or either pure marked-column difference, so these exceptional cases are included. The replay additionally confirms the actual original fixed-six fifth cardinal is nonzero, as a separate check.

## Physical implication at a zero cofactor

Let $M$ be a finite literal chronological reverse row array, $w$ its actual individual scalar weights and $\eta\ne0$ the scale. At a live sixth weight, quantify the effective sixth donor coefficient by $M_{6j}w_j/(\eta w_6)$. This divides **only** by the live receiver weight and scale. The original weighted scalar and marked actions, after this division, are precisely the normalized reads above when they are retained. A zero fifth weight forces a zero effective fifth tap, contradicting the previous result. No division by the zero donor weight or deletion of its physical stage is used.

In the distinct signed scalar chart, the true fifth cardinal law $\mathcal I(x_5)g_5=Kx_5\lambda(v)$, the live original $g_5$, and $w_5=\mathcal I(x_5)/\Omega'(x_5)$ at a simple scalar node show that $\lambda(v)=0$ forces $w_5=0$. Therefore a path through that cofactor value cannot be a guarded finite physical continuation in this bank with the live sixth and the same demanded lower reads. This neither excludes another fixed separated fixture on the other side nor supplies a matching root or an overall stage bound.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
