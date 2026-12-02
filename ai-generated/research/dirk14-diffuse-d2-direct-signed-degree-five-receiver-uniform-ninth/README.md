# A receiver-uniform rank-safe ninth gate for the direct signed fold

The actual candidate ninth of the [direct signed fold](../dirk14-diffuse-d2-direct-signed-degree-five-full-eight-deflation/README.md) does not require a live three-by-three **marked** square. Two earlier donor columns can be eliminated using the two original mixed reads that already paid the literal eighth. This gives three affine equations in a single real self tap on the receiver cubic, with no receiver-dependent tap divisor. All six separated receivers of the two [fixed polar eights](../dirk14-diffuse-d2-direct-signed-degree-five-polar-eights/README.md) fail the new gate. A moving scalar rule is not excluded.

## Exact constant donor pivot

Use the normalized clock $Y$ and $X=\eta Y$, $\eta\ne0$. Let $r_j\in P_5$ be the actual interpolation of the three marked inputs $gY^j$, $j=0,1,2$, on the distinct first six donors (including origin). At live $[Y^5]r_0$ set
$$
 \rho=\frac{[Y^5]r_1}{[Y^5]r_0},\qquad e_0=r_1-\rho r_0.
$$
Then $\deg e_0\le4$. Since two polynomials of degree at most five agree at all six original donors,
$$
 r_2-\rho r_1=Y e_0 .
$$
Let $\tau,y$ be the actual seventh and eighth normalized clocks and $\Delta_j(t)=g(t)t^j-r_j(t)$ on either. On these marked columns, the two mixed reads $v_1-\rho v_0$, $v_2-\rho v_1$ give
$$
 \binom{E(t)}{tE(t)},\qquad E(t)=(t-\rho)g(t)-e_0(t).
$$
Their two-by-two donor determinant is $(y-\tau)E(\tau)E(y)$, the live mixed pivot already used to pay the literal eighth. This is independent of the proposed new receiver, including cases when its full marked square happens to vanish.

## One self tap, tested in the receiver quotient

Assume a true separated scalar rule and the already paid eight lower rows, as in the [full two-extra-donor division](../dirk14-diffuse-d2-direct-signed-degree-five-full-eight-deflation/README.md). Keep all its original cardinal divisions, its three-site allocation rank, and its distinct-clock guards. Keep also the [oriented old paired input](../dirk14-diffuse-d2-direct-signed-degree-five-transverse-old-orientation/README.md), its live quartic remainder calculation for $\Gamma$, and the real guard $\gamma_0^2+\gamma_1^2>0$. Do not require that either remainder coefficient individually be nonzero. Let $R$ be the monic cubic whose roots are the three remaining physical receivers.

As there, let $u,v$ be the two shifted and divided extra taps and $d$ the unchanged ninth self. Before a tap solve, the three original mark equations are linear in $(u,v,d)$. The other two necessary comparisons are the projected high comparison
$$
 (\gamma_1\Delta_h-\gamma_0\Delta_{hY})/(\gamma_0^2+\gamma_1^2)
$$
and the separate scalar-six comparison. Apply the common division factor of the full-donor formula to both of them. Their joint zero is equivalent to the actual three high equalities: when the scalar-six error is zero, the old paired-input identity gives $\gamma_0\Delta_h+\gamma_1\Delta_{hY}=0$. This also applies across the old degree-five stratum; no division by its changing degree-six coefficient is used.

Write the five normalized equations as $A_i u+B_i v+C_i(X)d=F_i(X)$. The donor columns $A,B$ are constant. All receiver-dependent coefficients are polynomials: first divide the known donor-hull factors, then use the cancelled three-site allocation coefficient from the preceding proof. Substitute $Y=X/\eta$ and reduce modulo $R$ after the divisions. This does not alter a comparison at any physical root of $R$. From the two mixed equations compute
$$
\begin{aligned}
 u&=\frac{y (F_1-\rho F_0)-(F_2-\rho F_1)
        -d\bigl(y(C_1-\rho C_0)-(C_2-\rho C_1)\bigr)}
           {(y-\tau)E(\tau)},\\
 v&=\frac{(F_2-\rho F_1)-\tau (F_1-\rho F_0)
        -d\bigl((C_2-\rho C_1)-\tau(C_1-\rho C_0)\bigr)}
           {(y-\tau)E(y)} .
\end{aligned}
$$
The remaining original mark and the two projected high equations now have the form
$$
                 \alpha_i(X)d=\beta_i(X),\qquad i=0,1,2,
                 \qquad \deg\alpha_i,\deg\beta_i\le2 .
$$
These are polynomial remainders, not interpolation of sampled numerical errors. At a separated live root $x$ of $R$ with $\alpha(x)\ne0$, the test is exactly that all three $\alpha_i(x)\beta_j(x)-\alpha_j(x)\beta_i(x)$ vanish. Solve the literal self using any live $\alpha_i$ and reconstruct the two shifted taps by the displayed formulas. Equivalently over the reals take $d=(\alpha\cdot\beta)/(\alpha\cdot\alpha)$. If $\alpha(x)=0$, compatibility requires $\beta(x)=0$, in which case the self remains free in this row test. Thus consistency is tested even at rank drops, though the scalar, allocation, and physical separation guards still apply. The six earlier taps come from the same distinct-donor Vandermonde for $1,Y,\ldots,Y^5$; this test pays the stated original ninth row, not the other late rows or the forward restores.

## Fixed exact replays

For each exact polar eight, verify the six-interpolation identity, all donor-division remainders, the true two-by-two pivot and old paired-input relation. At each remaining receiver reconstruct the original chronological candidate row independently from the ordinary three-mark square (which is live on these fixtures). Compare the actual two shifted taps and both independently allocated original high discrepancies to the new polynomial system. This tests all six placements without assuming that a failed marked solve is an obstruction. Both high augmented minors relative to the remaining mark are strictly nonzero on every placement. The scope is two fixed scalar-plus-eight rules, not a common-root exclusion for their moving oriented old family and not a width bound.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
