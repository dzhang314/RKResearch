# Exact last-truthful-site boundaries in the movable ERK12 splice

This closes two exceptional cases in the real distinct live
\(F_8/R_6/S_8\) splice with the
[actual movable old plane](../erk12-twenty-f8-movable-old-ingress/README.md)
and the physical old truthful nonendpoint \(r\) in the **last**
reverse nonendpoint slot. Write \(s=1-r\) for its primal clock.
The two cases are \(g-ksG(r)=0\) and \(k=0\), with \(k\) the
true paired coefficient of the
[moving-spike masks](../erk12-twenty-f8-movable-old-all-positions/README.md)
and \(g=G_5(1)=1/132\). The six nonendpoint clocks are distinct,
their original scalar masses and \(G_5\) values are live, and all
original forward dense-five hypotheses remain. Exterior clocks
and signed masses are allowed. The regular last-\(r\) case and
other \(r\) placements are not closed here; no unrestricted
stage bound changes.

## The singular paired pivot is already the pure-last veto

The true last nonendpoint column is silent. For every member
\(h\) of the genuine forward excess space \(H\), its actual
correction and paired debts are
\[
 \eta_h=-I_s h-\xi_h sG(r),\qquad
 g\xi_h+k\eta_h=I_1h .
\]
Hence
\[
       [g-ksG(r)]\xi_h=I_1h+k I_s h .
\]
If the pivot vanishes, the actual live \(sG(r)\ne0\) gives
\(k=g/[sG(r)]\). Since \(G(r)=G(1-s)=-G(s)\), the right-hand side
must be exactly
\[
           I_1h-\frac{g}{sG(s)} I_s h=0\qquad(h\in H).
\]
This is the previously
[excluded pure-last primitive](../erk12-twenty-f8-dense-five-old-endpoint-release/README.md#actual-last-pure-primitive-fails),
for both full and actual rank-three dense-five \(H\). Its proof
only concerns these two forward functionals and covers exterior
\(s\notin\{0,1\}\). No division by the vanishing paired pivot or
extra old-endpoint hypothesis enters this implication.

## Zero paired coefficient: saturate before eliminating the true second clock

Here the paired pivot is \(g\ne0\), and \(\xi_h=I_1h/g\).
Let \(\ell,t\) be the actual first two reverse nonendpoint clocks.
They are distinct from the actual last \(r\).
Write \(G=G_5\) and \(S_r(Y)=Y^2(Y-r)^2\).
The genuine paired coefficient has the formula
\[
 k=\frac{\lambda_r}{u_1}\left(G(r)-G(\ell)
              \frac{I_rS_r}{I_\ell S_r}\right).
\]
Here the original live mass \(\lambda_r\) and \(u_1\) are nonzero.
The denominator
\[
 I_\ell S_r=\ell^3(6\ell^2-15r\ell+10r^2)/30
\]
is nonzero: \(\ell,r\ne0\), and the quadratic in \(\ell\) has
negative discriminant \(-15r^2\). Thus the true \(k=0\) forces
\[
 K_0=\frac{G(r)\ell^3(6\ell^2-15r\ell+10r^2)-G(\ell)r^5}
              {r-\ell}=0 ,
\]
an exact polynomial division at the original eligible
\(r\ne\ell\).

Use the original
[first two reverse equations and nodal quartic](../erk12-twenty-f8-movable-old-finite/README.md).
The actual second clock \(t\) satisfies
\[
 \begin{aligned}
 F(t)&=\frac{G(\ell)[I_tS_r-S_r(t)(t-\ell)]-G(t)I_\ell S_r}
                   {t-\ell}=0,\\
 M(t)&=\frac{N_{\rm num}(t)}{(t-\ell)(t-r)}=0 ,
 \end{aligned}
\]
where \(N_{\rm num}=dN\) and \(N\) is the monic scalar nodal
polynomial. The nodal denominator \(d\) is nonzero by the actual
distinct live Jacobi node equations. Crucially, \(F(r)=-K_0/30=0\)
on this branch **even though \(r\) is not the second clock**.
Do not keep this fake second root in the resultant. Replace \(F\)
by the exact cubic
\[
               F^\#(t)=\frac{F(t)-F(r)}{t-r}.
\]
The actual distinct \(t\) must satisfy \(F^\#(t)=0\). This
division precedes all eliminations or reductions; it is not an
assumption of a nonzero generic subresultant at the actual fibre.

After constant rational clearing, the exact \(t\)-resultant of
\(M,F^\#\) has bidegree \((32,32)\) in \((\ell,r)\). Its
\(r\)-resultant with \(K_0\) has degree 304 in \(\ell\), and factors
as a nonzero constant times \(\ell^{48}G(\ell)^{32}\) and one
primitive irreducible degree-96 factor. The replay checks the
full product and irreducibility of the eligible factor by
residue degree profiles. Only the original guards
\(\ell\ne0,\ G(\ell)\ne0\) remove the other factors.

## The genuine late masks fail on the remaining exact label

At the simple place \((19,\ell=16)\) of that irreducible factor
at least one of the two exact \(r\)-polynomials has unit leading
coefficient, so every possible algebraic \(r\) is integral.
Their residue gcd is \(r-4\). The six nodal roots are distinct
and nonendpoints, all relevant \(G\) values and the nodal
denominator are units, and the four unused reverse clocks
are \(3,7,13,17\). All chronology choices are included by
testing all 12 ordered pairs of the corresponding primal
penultimate and third-last labels \((p,q)\); this is a superset
of the choices compatible with the true second \(t\).

When \(k=0\) neither of these two actual columns has a spike,
and their necessary genuine rows, up to scale, are
\[
                 g I_x h-xG(x)I_1h,\qquad x=p,q .
\]
They must both vanish on some nonzero element of
\(H\cap\{h(p)=h(s)=0\}\).
Write \(h_j=X(X-1)(X-p)(X-s)X^j\), \(j=0,1\).
For every ordered pair the original determinant on \(h_0,h_1\)
is nonzero at the exact residue place. Hence **no**
characteristic-zero geometry on the live irreducible factor
works, without assuming anything about the rank of the two
late evaluations or the particular forward horizon.

## Replay

Run with Python, SymPy and python-flint:

    SYMPY_GROUND_TYPES=flint python3 -B verify.py
    sha256sum -c MANIFEST.sha256

The geometric pure-last veto used for the singular branch is
the separate linked exact theorem. The present replay verifies
the reflection and singular-pivot identities and regenerates
the entire zero-paired-coefficient elimination and residue
chronology checks.
