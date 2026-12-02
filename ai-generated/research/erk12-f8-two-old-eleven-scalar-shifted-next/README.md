# The collision-free next condition in the shifted rank-two quartic chart

Keep the actual
[shifted first-fifth prefix](../erk12-f8-two-old-eleven-scalar-shifted-fifth)
of the two-old-pair eleven-site construction.
The actual cubic error line is nonzero at \(p\) and has
shifted root \(\rho\ne1\); the genuine fourth plane has
that same root. At the true \(r\) stage all five
distinct scalar observations have the required first
fifth cofactor interpolation. This note reduces the
next actual recipient to a *single collision-free
polynomial test*, and verifies the resulting fixed
fibre veto. It does not exclude moving a clock,
another exact scalar branch, ordinary order eleven
in general, or another ERK12 architecture.

## Actual 5 by 4 donor condition

At the first extra \(v\), only \(s,u,t,r\) are genuine
unshared earlier taps. Use the true profiles of the
prefix, including \(H_i=(g_p/g_i)(y_i-\rho)/(1-\rho)\).
As before the original \(p\leftarrow s\) coefficient
changes the \(s\) column by a cofactor-weighted quadratic
and can be removed in the scalar compatibility.
The true donor columns on the three fourth and two
additional fifth actions are
\[
 \big(y_jD_0(y_j),D_0(y_j),H_j-y_j,
       y_j^2D_0(y_j),(y_j-1)H_j\big)^\mathsf T ,
 \quad j=s,u,t,r .
\]
Their first four rows are invertible on the recorded
fibre. Let \(\lambda\) be the unique coefficients expressing
the fifth row in those four genuine donor rows.
This is an actual four-by-four solve and no coefficient
at the current or a future stage is used.

For the first four features the pure local primitives
are \(F_B,F_D,Y^2/2,F_5\) from the prior proof, respectively.
Let \(F\) be their linear combination by \(\lambda\).
The last feature has zero pure contribution.
For each physical \(X_v\) the projected true residual in
the last row, multiplied by \(g_v/g_p\) before solving
the chronological taps, is
\[
                    P(Y_v)+(g_v/g_p)F(Y_v).
\]
Here \(P\) is polynomial of degree at most three:
it is precisely the fifth target cubic minus the
\(\lambda\)-combination of the other true target quadratics
and cubic. At each of the five earlier distinct labels
\(p,s,u,t,r\) this residual is zero from their actual
already paid rows. This uses the same donor coefficients
with unavailable columns padded by true zeros.

## Cancellation of the genuine earlier collision factors

It follows that the actual cofactor values \(g_i F(y_i)\)
at the first five nodes lie on the cubic \(-g_pP\).
Hence at the actual sixth \(X_v\) the projected condition
after dividing by its nonzero earlier distinctness
product is the six-node divided difference of \(g_iF(y_i)\).
In physical variables its exact value is
\[
        \int_0^1 F(X/x) K(X)
                     \frac{W_4(X)}{X-X_v}\,dX,
                       \qquad K=X(X-1).
\]
Indeed \(\deg F\le5\), so six-node interpolation
of the actual primitive is exact. The cofactor partial
fraction identity replaces its five-degree divisors by
\(N/E_6\), where \(E_6\) runs over the six literal labels.
The remaining factor is exactly \(KW_4/(X-X_v)\).
Choosing \(X_v\) to be an actual root ensures the synthetic
quotient is a polynomial. The factor from local to
physical divided differences is \(x^5\).
This yields a cubic polynomial test in the next physical
clock, with no apparent roots from the earlier
clock collisions. The already paid five-node divided
difference also gives \(\int F(X/x)KW_4=0\):
if \(F\) is degree five, its interpolation remainder
is a multiple of the true \(E_5\), canceled by
\(\int N=0\).

## Fixed-fibre exact no-go and replay

The checker independently assembles the original
four-column coefficient matrix and the true residual
for each remaining possible \(v\).
The determinant on the first four genuine rows is
about \(-5.02740320526444\), live.
All four true remaining residuals are separated from
zero. It separately evaluates the synthetic-quotient
integrals, compares them with the exact cofactor
residuals divided by their actual five distinctness
factors, and checks that each integral is also strictly
nonzero. Thus none of the four remaining labels is a
valid next stage at this **fixed exact first-fifth fibre**,
even though its \(r\) remains valid.
The reduction itself applies to moved variables as long
as the same genuine pivot and earlier source conditions
survive. No conclusion is asserted about such moved
roots or a different rank chart.

Python 3 and python-flint. Set RK_SHIFTED_FIFTH to the
pinned sibling directory if not adjacent.

~~~sh
set -o pipefail
python3 -B shifted_next.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
