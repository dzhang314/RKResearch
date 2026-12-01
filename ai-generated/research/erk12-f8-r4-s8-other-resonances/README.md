# All actual \(G_5\)-resonant forward clocks in the rank-two chart

In the same literal \(F_8/R_4/S_8\) chart let the nonzero
forward horizon \(d\) be off the eight-point scalar mesh,
including \(d\ne1\), with the true scaled dense-five rank-three
source \(H\) and the other actual rooted/chronology assumptions
of the [variable-horizon packet](../erk12-f8-r4-s8-varying-forward-origin).
This addendum deals only with **actual cubic rank two** at
\(G_5(d)=0\). It removes the nonresonance qualification from
that rank-two architectural veto, not from the rank-one
moving-horizon problem or the unrestricted 20-stage question.

Put \(W=X(1-X)\) and \(q_d=G_5/(X-d)\). Since
\((q_d(X)-q_d(d))/(X-d)\) has degree at most three, exact
orthogonality gives
\[
 C_d q_d(d)=\int_0^1 W(X)q_d(X)^2\,dX>0,\qquad
 C_d=\int_0^1 W(X)q_d(X)\,dX .
\]
In particular the true resonance contact is nonzero at
every real root \(d\), independent of any sign of the
eight discrete weights. The replay verifies the exact
polynomial identity modulo \(G_5(d)\) and the nonzero gcd
check separately.

On the seven nonzero reverse nodes the diagonal signed
form is, on degree-four polynomials, exactly the continuous
form with weight \(W(X)(X-d)\). Its radical is the line
\(\mathbb R q_d\) by ordinary \(W\)-orthogonality. That
gives an actual affine \(p_*\) with
\(R_i p_*(y_i)=q_d(1-y_i)\) at those nonzero nodes,
by the same degree-seven distinct-node complement as in
the [full-slot overlap](../erk12-f8-r4-s8-forward-midpoint-radical).
Multiplying by \(Y\) gives the actual equality
\(R_i y_i p_*(y_i)=y_i q_d(1-y_i)\) on **all eight** slots.
Partial fractions at the true off-mesh \(s=1-d\) now give
\[
 \frac{s p_*(s)}{Q(s)}=\frac{p_*(s)}{Q_*(s)}
 =\sum_{y_i\ne0}\frac{\lambda_i y_i x_i G_5(x_i)}{s-y_i}
 =\sum_i\lambda_i y_i x_i q_d(x_i)=C_d\ne0 .
\]
The last equality is exact degree-six scalar quadrature;
the inserted origin term is literally zero there.

The original paired equations for this actual \(d\) are
those in the [scaled RHS sheet](../erk12-f8-r4-s8-forward-midpoint-rank-two-rhs)
before substituting the midpoint. They include the actual
unary endpoint and the extra nonunary leaf value \(d\).
The moving-head contact proof that \(I_dH\) is not
identically zero rescales verbatim for any such \(d\).
If \(E_H=0\), rank two gives \(T_H=0\), but application to
\(Yp_*\) pays \((I_dh/d)C_d\) after the pure \(K_h\) tests
kill \(Yq_d\), an impossibility. Thus the true common
\(\chi\) is earned. Exactly as at midpoint the overlap says
\[
 [q_d(1-\rho)+p_*(\rho)/\chi]E_h
             =-(I_dh/d)C_d .
\]
The factor on the left is nonzero. At the actual nonzero
matched label \(\rho\) it is
\(q_d(1-\rho)(1+1/(\chi R_\rho))\).
As \(R_\rho,\chi\) are nonzero, this implies
\(1+\chi R_\rho\ne0\). Therefore the matching row is
genuinely nonsterile on the actual repaired quartic data
at every resonance \(d\).

Only these prerequisites were needed to invoke the exact
local origin-second/third dispatch and the signed nodal
and two affine horizon gates. Their subsequent matched
and ordinary fifth exclusions do not use \(G_5(d)\ne0\)
once the chronology is known. They apply to the resonant
branches as well, completing the rank-two result for all
off-mesh \(d\ne0\) in the stated chart. No ordinary upper
bound changes.

## Replay

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 contact.py | cmp - contact.log
sha256sum -c MANIFEST.sha256
~~~
