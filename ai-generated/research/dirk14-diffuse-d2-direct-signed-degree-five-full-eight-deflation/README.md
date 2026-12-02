# The full eight-donor quotient for the genuine ninth

The [first-six quotient](../dirk14-diffuse-d2-direct-signed-degree-five-full-donor-deflation/README.md) can be divided further at both paid extra donors. The actual high allocation also loses its apparent $1/R(x_8)$ denominator. This is an exact next-row gate on the guarded topology with both earlier rows paid, not a physical row at a collision.

## Subtract before dividing

Use one-based chronological labels for the seventh and eighth: their normalized labels are $\tau,y$ and physical labels $x_7,x_8$. Put $m_\tau=\mathcal I(\eta\tau)/F_6(\tau)$ and $m_y=\mathcal I(\eta y)/F_6(y)$ for the already paid first-six hull $F_6$. Let $\ell_\tau,\ell_y$ be the two Lagrange linears there and $\Xi(Y)=(Y-\tau)(Y-y)$. The actual marked columns at the two extra donors are $\Delta_\tau,\Delta_y$. The true seventh self is $d_7$; the eighth taps into the seventh and itself are $p_8,d_8$.

After the first-six division, the mark column and right-hand side have exact degree-one remainders modulo $\Xi$:
$$
 \begin{aligned}
 D^N &\equiv \ell_\tau m_\tau\Delta_\tau+\ell_y m_y\Delta_y,\\
 A^N &\equiv \ell_\tau m_\tau d_7\Delta_\tau
             +\ell_y m_y(p_8\Delta_\tau+d_8\Delta_y).
 \end{aligned}
$$
This is evaluation of the actual seventh and eighth mark equations. Let $\widehat D,\widehat A$ be the quotients. Solve the three-column system with columns $\Delta_\tau,\Delta_y,\widehat D$ and right-hand side $\widehat A$ for $u,v,d$. At a separated new normalized label $z=x/\eta$, the literal self is $d$ and the first two extra taps are
$$
 \frac{F_6(z)}{\mathcal I(x)}
 \big(\ell_\tau(z)m_\tau(d_7-d)+\ell_y(z)m_y p_8+\Xi(z)u,
       \ell_y(z)m_y(d_8-d)+\Xi(z)v\big).
$$
The original marked determinant is $\Xi(z)F_6(z)/\mathcal I(x)$ times the new one. These are direct substitutions in the undivided system, together with the earlier donor and cardinal nonzero guards.

## The allocation cancellation

For either $f=h,Y^6$, let $a_f,b_f$ be the two actual earlier differences $f-r_f$. The scalar-six output is the difference from its true primitive. Write $d_{8,f}$ for the actual eighth departure from the established baseline. The reduced self column and baseline numerator from the first-six quotient have respective remainders
$$
 \ell_\tau m_\tau a_f+\ell_y m_y b_f,\qquad
 -\ell_\tau m_\tau d_7a_f+\ell_y m_y(d_{8,f}-p_8a_f-d_8b_f).
$$
These follow from the two actual earlier actions and the baseline definition. Substituting the shifted taps cancels everything except $\ell_y m_y d_{8,f}$. Denote the corresponding quotients by $\widehat D_f,\widehat B_f$.

For $Q_x(t)=(R(t)-R(x))/(t-x)$, its unique lift to $\langle B_3',XB_3',B_3\rangle$ is $Q_x+\gamma_xR$. The coefficient $\gamma_x$ is computed by the same live remainder square, now against the leading coefficients $(0,3,1)$. At a separated root $x$ of the monic receiver cubic $R$,
$$
 w_8\eta^7B_3(x_8)=\frac{m_y}{(y-\tau)R(x_8)},\qquad
 R(x_8)=(x_8-x)Q_x(x_8).
$$
The first identity is the actual cardinal derivative at the eighth. Using the actual-minus-target sign, the two terms containing $d_{8,f}$ before the final division combine to
$$
 d_{8,f}\big(\ell_y(z)m_y
    +w_8\eta^6B_3(x_8)(x-x_7)(x-x_8)(Q_x+\gamma_xR)(x_8)\big)
 =\Xi(z)d_{8,f}\frac{\eta m_y}{y-\tau}\gamma_x .
$$
Here the $Q_x(x_8)$ terms cancel by the displayed factorization of $R(x_8)$; the remainder cancels the last $R(x_8)$ divisor. This argument starts with distinct live physical sites, and the polynomial quotient does not assert literal rows when those guards fail.

The fully divided debt for each input is therefore
$$
 a_fu+b_fv+\widehat D_f(z)d+\widehat B_f(z)+d_{8,f}\frac{\eta m_y}{y-\tau}\gamma_x .
$$
Its product with $\Xi(z)F_6(z)/\mathcal I(x)$ is precisely the physical high debt. For a separated receiver with a live marked square this proves the two-condition equivalence. No later rooted, causal, or restored order claim is made.

## Replay

The executable checks every low remainder, all literal ninth taps, the original marked determinants and all six original high discrepancies on the three fixed exterior receivers. Use SymPy and Python FLINT 0.9.0:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
