# Returning the vertical pair after two exterior clocks still blocks a fifth live row

Keep the original scalar and marked low flag of the [vertical degree-six pair](../dirk14-degree-six-vertical-d1-repeat-three-rows/README.md), with actual $D_0=0$, true $G=D_1$ nonzero and purely vertical on the two physical copies, and true $H=D_2$. This packet treats the distinct physical timing **$y,x,z,y$**: two different exterior labels have occurred before the unique return, unlike the [earlier-return cap](../dirk14-degree-six-vertical-d1-early-return-fifth-cap/README.md). All individual weights are live, the pair sum is nonzero, its effective pooled $H$ divided by that sum is nonzero, and the normalized exterior $H$ heights needed here are live. It excludes the next distinct live row in this scope. No claim is made for a later return, zero effective height, additional repeats, or an unrestricted width-twenty tableau.

## Genuine pre-return rows and normalized height transfer

Put $g=G/w$, $h=H/w$. The first reverse clock $y$ has live $g_y=y^2/2$, so $y\ne0$. Scale to $y=1$ and write $r=x/y$, using normalized time units throughout. The first $y$ row has $g_1=1/2,\ h_1=2/3$. The actual next row at $r$ has its true $y$ tap $r^2/[2(r-1)]$ from the scalar first moment. Hence $h_r=r^2(r-3)/6$ and $\mathcal A g=d_0 g+d h$ has its off coefficient $d=3/[2(r-1)(r-3)]$. In particular $r\ne0,1,3$.

Before the return, the first $y$ is the **only** available donor carrying $g$. Thus the actual row at $z$ has tap $\kappa h_z$ on the first $y$, where $\kappa=d/g_1=3/[(r-1)(r-3)]$. The original quadratic scalar hull $(X-r)(X-z)$ evaluated at $z$ therefore gives
\[
                    h_z=\frac{z^2(3r-z)(r-3)}{6(3z-r)} .
\]
The potential scalar pole $3z=r$ is excluded by the nonzero primitive $z^2(3r-z)/6$ there. The live $h_z$ also excludes $z=0,3r$; $z=1,r$ are numerical collisions. On these three actual available donors the two remaining taps at $r,z$ are fixed by the scalar constant and first moment. Their exact values used by the replay are
\[
    a_r=\frac{-z^2/2-\kappa h_z(1-z)}{r-z},\qquad
    a_z=z-\kappa h_z-a_r .
\]
These literal pre-return rows determine the **actual** affine ratios $T,R_0$ of the cubic scalar surplus and $\mathcal A h$ on the exterior rows $r,z$.

At the returning $y$ the new true height $g_4$ differs from $g_1$: their nonzero weighted cancellation and live total weight give $g_4-g_1=-(w_1+w_4)g_1/w_4\ne0$. Set
$\mu=(h_4-h_1)/(g_4-g_1)$ and $h^\flat=h-\mu g$. It is literally flat at both $y$ input coordinates, with value $\nu=h_1-\mu g_1=\bar H_y/\bar w_y$. At $r,z$ it retains $h_r,h_z$. For any **actual** input $X^j h^\flat$ the output is the original $X^j h$ mark minus $\mu\,\mathcal A g$ in normalized units, since $X^j g=g$. In particular its effective ratio for $j=0$ is $R^\flat=R_0-\mu d=R_0-\kappa h_1+\kappa\nu$. Weighted averaging the two original $y$ outputs kills each local $g$ coefficient; it does not merge physical donors or presume the first output had access to $r,z$.

## Exact original return gate, regular and polar

Let $W=(X-1)(X-r)(X-z)$ and $V$ be the quadratic interpolant through $(1,\nu),(r,h_r),(z,h_z)$. The original cubic $W$ vanishes at every available physical donor of either $y$ row. Averaging their actual outputs gives the true scalar condition $J W(1)+K\nu=0$, where
\[
 K=T(1)-1-r-z=\frac{r^2z+3r^2+r z^2-14rz+3z^2}{2(z-3r)(r-3)} .
\]
The input $h^\flat$ also equals $V(X)$ on their actual donor histories. Its original output comparison, after averaging, is
\[
                    m(\nu)=JV(1)+\nu[X^2]V-\nu R^\flat(1)=0 .
\]
In particular it is not a polynomial fit solely on the pooled output coordinates. Both are necessary consequences of the actual split rows. Write $b=JW(1)=-(6rz-2r-2z+1)/12$, and $m(H)=m_0+m_1H+m_2H^2$. Exact elimination **without dividing by $K$** gives
\[
 K^2m_0-bK m_1+b^2m_2=
 -\frac{(r-1)(z-1)\,[ (2r+1)z^2+(2r^2-6r)z+r^2]^2}
        {16(3z-r)(z-3r)^2(r-3)} .
\]
The denominator and outside prefactors are original live guards. Thus
$A=(2r+1)z^2+(2r^2-6r)z+r^2=0$ on **either** genuine real branch.

If $K\ne0$, the actual pooled amplitude is $\nu=-b/K$. If $K=0$, the exact resultant of $A$ and the numerator of $K$ is $16r^4(10r^2-8r+1)$; since $r\ne0$, the latter quadratic must vanish. Here $r\ne1/3$ (it is not a root of that quadratic). The original cubic requires $b=0$, hence $z=(2r-1)/(6r-2)$. Reducing the **uneliminated** $m$ over the exact quadratic shows it is a live multiple of $(H-(r-5/24))^2$, so the actual $\nu=r-5/24$. Its leading coefficient is a unit in the quadratic quotient (the replay tests the divisors). This separate polar proof does not extend a scalar division through $K=0$.

## Fifth collision on both branches of the actual return

Compare the three distinct effective labels $1,r,z$ once both physical $1$ copies have appeared, using the actual flat height $h^\flat$. The effective scalar law still has $K_H(X^2)=1$ and $K_H(X^3)=T$ (the local $g$ output was removed only after true weighting at $1$). Put $F=[X^2]V-R^\flat$, $U=T-1-r-z$, and use the true quotients
\[
                      JV+VF=kW,\qquad JW+VU=W R .
\]
The second genuine mark of $h^\flat,Xh^\flat$ also has its correct degree; its ratio differs from the true $Xh$ ratio only by the constant $\mu d$. Therefore the original two-mark square of the [fourth contact](../dirk14-degree-six-reversible-quadratic-four-rows/README.md) applies to the next actual separated donor/self. It uses the input representatives $V+\theta W$ and $(X-u)V$, both correct on **each** original donor, including both physical $1$ copies; $u$ is the next stage and $\theta=(h_u-V(u))/W(u)$. If $k\ne0$, that square forces $\theta=-k/F(u)$ and $(FR-kU)(u)=0$.

For clarity the remaining exact arithmetic retains all disappearing coefficient branches. In the nonpolar case with $r\notin\{-1/2,1/3\}$, reduction by $A=0$ gives
\[
 k=-\frac{(r-3) K_N}{144r^2(r-1)^2(3r-1)},\qquad
 FR-kU=\frac{E_N}{16(r-1)(3r-1)}\,X(X-1),
\]
where
\[
\begin{split}
 K_N&=32r^4+26r^3z-131r^3-31r^2z+142r^2-10rz-34r+6z,\\
 E_N&=(2r+1)z-4r^2+r .
\end{split}
\]
Their exact resultants against $A$ are respectively
$32r^2(r-1)^4(2r+1)^2(3r-1)$ and
$8r^2(r-1)(2r+1)(3r-1)$, so both coefficients are live in this guard. At $r=1/3$, the only separated return ingress is $z=1/15$ and the original quotients give $k=160/63$, $FR-kU=X(X-1)/28$. At $r=-1/2$, $A$ has degree one and $z=-1/14$, with $k=-49/40$, $FR-kU=-X(X-1)/40$. For the **actual polar** return height above, the exact original quotients instead give $k=5\nu\ne0$ and $FR-kU=X(X-1)/8$.

Thus every allowed fifth numerical root is either the already used $1$, or zero. Since all three effective old clocks are nonzero, at zero the true constant first quotient $V(0)F(0)=kW(0)\ne0$ forces the proposed height $V(0)-kW(0)/F(0)$ to be zero. That violates the stated live fifth height; a fifth zero-height origin is not silently excluded. This proves the stated two-exterior return cap, separately from any scalar reattachment.

## Replay

With SymPy (python-flint recommended):

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact replay tests the live-divisor generic algebra, original polar height square and quotient, and both nonpolar degree-loss specializations. It does not make a separate existence claim for the first four rows or their scalar attachment.
