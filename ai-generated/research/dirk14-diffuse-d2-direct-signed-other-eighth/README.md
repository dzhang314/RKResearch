# The other eighth height on a two-echo level

The two-echo level can pay a different **actual eighth** at the same labeled normalized clocks: its other marked quadratic height has nonzero self and a nonzero tap from the seventh. The exact formula admits two new separated, oriented, signed scalar attachments. They are eight-row prefixes, not complete high projections or order-fourteen tableaux.

## Read the other root from the original marks

Keep the exact [two-echo geometry](../dirk14-diffuse-d2-direct-signed-double-echo-eight/README.md) with affine factor $\lambda=1+sY$, fixing both actual level roots $\tau,y$ in chronological order. The same $s$ throughout these formulas is the continued cofactor slope. At the seventh the height is $k_\tau=p(\tau)/U_e(\tau)$ and the self is zero. At the eighth denote the echo height by $k_0=p(y)/U_e(y)$; it pays all three target residuals with zero self. Here $p=Je$ is the true mixed primitive of the [quadratic level](../dirk14-diffuse-d2-direct-signed-double-echo-level/README.md).

For a proposed different eighth height $k=k_0+\delta$, the mixed residual is $E=\delta U_e(y)$ and the second transformed right side is $B=\delta(U_2-\rho U_1)(y)$. The actual transformed three-column computation for the two extra taps uses $(\Delta_e,Y\Delta_e,E)$ and right side $(E,B,yE-B)$. Since the seventh has $E_\tau=0$, nonzero $E$ forces the eighth self
$$
d=\frac{yE-B}{E}=\frac{(Jp)(y)}{p(y)}.
$$
The second equality uses the already earned mark at height $k_0$, where $k_0(U_2-\rho U_1)=J(Ye)$ and $yp-J(Ye)=Jp$. The remaining first two equations then force the seventh tap $a_7$ and the other height difference:
$$
a_7=\frac{dE}{(y-\tau)\Delta_e(\tau,k_\tau)},\qquad
\delta=-\frac{d\,\Delta_e(y,k_0)}
 {d(y-\rho)+\bigl(d/(y-\tau)-1\bigr)U_e(y)}.
$$
The two true donor excesses at the echo heights are nonzero by the original separated identity. These rational formulas are necessary and sufficient for this other height at the stated live denominators: they solve the three transformed equations and hence the original ones. If $Jp(y)=0$ at live $p(y)$, the equations force both taps zero, incompatible with the proposed $E\ne0$. If the displayed height denominator is zero but $d\ne0$, the original first transformed equation is likewise incompatible. Nothing is inferred at unguarded cofactor or primitive poles.

## Two exact separated attachments

Use the same positive Jacobi Gram reconstruction from the seven **actual** proper heights, replacing the eighth input by the other height above. The replay checks the strict opposite old endpoint orientation signs on rational intervals of radius $10^{-54}$. For every $s$ in each interval, $\eta,a,b$ are continuous unique simple roots in the recorded tubes. Their orientation has a common real zero; the other three simple real roots of $T$ are separately enclosed. The first case includes a proper exterior negative scalar site near $-.4014753$, not a repeated or zero-mass slot.

| Approximate slope $s$ | Dilation $\eta$ | Eighth self | Eighth tap from seventh | All physical gaps |
|---|---:|---:|---:|---:|
| $-.8007560911$ | $.21822105$ | $(3.493,3.494)$ | $(.00030,.00032)$ | $>.0065$ |
| $-.7764597795$ | $.20211393$ | $(.1961,.1963)$ | $(-.00030,-.00028)$ | $>.0127$ |

Every scalar mass has absolute value $>5.9\cdot10^{-11}$. At each common point the fourteen scalar moments, all eleven original cofactor identities, **56 scalar and 24 marked raw comparisons**, the old paired primitive and rank, and all old 72 component/200 rooted-profile comparisons and eligible restore divisors pass. The released degree-six scalar read includes the actual two extra taps on $F_6$, not their zero-self predecessors. Both strict next scalar defects are also checked. The actual future forward restore columns, ninth high projection and full ordinary tableau are not constructed.

Run `PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py` with SymPy and Python FLINT 0.9.0 and compare with `expected.txt`. The predecessor is pinned, but its scalar node sets are not reused here.
