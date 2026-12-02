# A resonant local affine seventh with cubic scalar D5

This is a positive **local real seven-row** result extending the [exact nonlinear five](../dirk14-diffuse-d2-nonlinear-rank-three-five/README.md) in a distinct degree budget. There is a genuine cubic fifth scalar defect and a new exact resonance, not a reduction to rank-four \(W_8\). The signed weights are for checking the physical row equations only. No global scalar quadrature, old attachment, eighth or ordinary order claim is made.

## A free-height, separated sixth

Keep the original \(0,1,2/3,3/4,4/3\) chronology and its true real cubic-field data. Write \(F_5\) for the literal five-site hull, and \(r_0\in P_4\) for the interpolation of their actual \(g\) input. Set \(r_1=(Yr_0)\bmod F_5\). The earlier four proper heights are live; their original scalar fifth-defect ratios uniquely specify a **cubic** \(P_5\). Use this cubic and the established lower ratios \(P_j\) to set \(P(f)=\sum_j[Y^j]f\,P_j\) for degree at most five. The true ratio targets for \(g,Yg\) remain \(H,S\).

For a new separated clock \(y\) and a genuinely free proposed height \(k\), the original scalar equations through \(Y^5\) specify the physical row uniquely. The actual self is \([JF_5(y)+k P(F_5)(y)]/F_5(y)\). If \(R_0,R_1\) are the two real marked residuals, then directly using the original donor discrepancies,
\[
 R_1-yR_0=-J^2r_0(y)+k D(y),
 \qquad D=P(Yr_0)-YP(r_0)-S+YH .
\]
Indeed \(r_1=Yr_0-a_4F_5\) for \(a_4=[Y^4]r_0\). Integration of \(r_1\) subtracts \(a_4 JF_5\), and the self part of the difference adds \(a_4 A F_5\). This cancels the pure primitive and gives the displayed affine height condition. No polynomial height representative on future sites is assumed.

Write \(T=J^2r_0\) and \(U_0=H-P(r_0)\). Over the actual cubic field the gcd of \(D,T\) is one, so the undivided polar branch does not solve this original difference. At live \(D\), \(k=T(y)/D(y)\). The original \(g\) equation, multiplied by \(D^2F_5\), is
\[
 E=D^2F_5 Jr_0-TDF_5U_0+(D JF_5+T P(F_5))(T-Dr_0).
\]
Its exact factorization up to a live scalar is
\[
 Y^4(Y-1)^2(Y-2/3)^2(Y-3/4)^2(Y-4/3)^4(Y-y_6),
\]
where the field generator \(a\) is the actual second proper height from the predecessor and
\[
    y_6=\frac{4066191981}{5707520}a^2
        -\frac{7407928491}{82759040}a+\frac{150099377}{26601120}.
\]
In the actual real embedding \(y_6\in(10.14,10.15)\), \(g_6\in(2.20,2.21)\), and its actual self lies in \((1.88,1.90)\). This is the sole separated candidate for the fixed five with the stipulated cubic \(P_5\); it is a genuine lower triangular sixth satisfying all original 36 scalar and 18 marked comparisons.

## The actual resonant pair and local seventh

Let \(F_6\) be the new literal six-site hull. Now let \(r_0,r_1\in P_5\) denote interpolation of \(g,Yg\) on these six sites, and \(\rho=[Y^5]r_1/[Y^5]r_0\), \(e=r_1-\rho r_0\). Both denominators and \(F_6(\rho)\) are live. Set \(U_0=H-P(r_0)\), \(U_e=S-\rho H-P(e)\). As in the [nonresonant primitive proof](../dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven/README.md), one gets \(Je=\ell e+c r_0\) with \(c=U_e(\rho)\), where \(\ell=(U_e-c)/(Y-\rho)\). But here **exactly** \(\ell'=-1\), with \(c\ne0\). The integrated identity becomes \((Y-\ell(0))Je=c Jr_0\); the companion polynomial identity is \((Y-\ell(0))U_e=cU_0\). Thus the two original low marks on a new zero-self row are satisfied by the same height \(g_y=Jr_0(y)/U_0(y)\) at live \(U_0(y)\).

The actual \(Y^2g\) output ratio \(Q_2\) on the five old proper rows is genuinely quartic, with \([Y^4]Q_2\in(1.72,1.73)\). Thus cubic \(P_5\) alone does **not** make this a true rank-four high frame; division by \(1+\ell'\) would be invalid. This also provides a genuinely independent affine numerator for its seventh.

Choose a separated seventh \(y=3\) and its actual height from the preceding relation. Its six earlier taps are the scalar Vandermonde row and its self is zero. Let \(L_5=F_6/Y\), \(q_4=[Y^4]Q_2\), and \(\delta=Q_2(y)-A(Y^2g)(y)/g_y\) from the actual six-tap action. With \(\lambda(Y)=1+sY\), the original \(Y^2g\) target becomes
\[
              Q_2 -s q_4 L_5/\lambda
\]
without changing any earlier value. It pays the actual new mark precisely for the live \(s=\delta/(q_4L_5(y)-y\delta)\). Here \(s\in(-.786,-.785)\), \(|\lambda|>.046\) on every physical site, and \(g_y\in(.675,.677)\). The lower scalar and first two marked ratios are unchanged. The exact replay binds all 49 scalar and 21 marked comparisons on literal signed raw rows. A next scalar ratio of degree at most five over \(\lambda\) is simply the actual six-proper-site interpolation, not a future stage prediction.

Requires Python 3, SymPy, python-flint, and the pinned exact nonlinear local five.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
