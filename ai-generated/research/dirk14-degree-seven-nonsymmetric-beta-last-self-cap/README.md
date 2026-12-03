# The changed Beta density fails the original last-self join

Fix the exact
[positive nonsymmetric Beta density](../dirk14-degree-seven-nonsymmetric-beta-density-scalar/README.md).
For any of its four interior roots \(z\) chosen as the last
proper reverse clock, put \(B=\mu/(X-z)\). Assume the literal
degree-seven fold with the old measured hull \(B\), the actual
new origin and seven distinct proper labels, live weights, and
the signed cardinal scalar rule through degree thirteen.
Use the starter marker chart
\[
  D_0=D_1=0,\qquad D_2,D_3\in\theta P_2,\qquad
             M(\theta P_2)\subseteq\theta P_3 ,
\]
and require the original \(D_4,D_5\perp BP_2\) tests. These
tests are necessary in the relevant ordinary order-fourteen
fold with its actual through-eight \(BP_2\) residuals.
Then **no single physical diagonal self** at \(z\) can satisfy
the two tests, whatever the six earlier proper reverse clocks.
This does not refute the separate positive scalar attachment,
postulate an old realization, or rule out a changed density or
marker chart.

## From the physical last column to two raw moment equations

Let \(C_6\) be the six-earlier-proper hull and \(Q_7=C_6(X-z)\).
At a proper site put \(\theta_i=1/[B(X_i)Q'_7(X_i)]\) and
\(\omega_i=w_i/\theta_i\). The exact signed cardinal identity is
\[
                \omega_i=\int_0^1 B(Y)Q_7(Y)/(Y-X_i)\,dY .
\]
For \(k=4,5\) there is a live three-moment system defining
\(P_k=X^k-a_3\) with \(a_3\in XP_2\), and
\(\int\mu X^jP_k=0\) for \(j=0,1,2\). The full scalar
hull \(\mu C_6\) has its first two moments zero. As in the
[actual fifth-defect transfer](../dirk14-degree-seven-half-trapezoid-local-origin-invariant-d5-cap/README.md),
the moment identities give a quadratic \(q_k\) with
\(\omega_iP_k(X_i)=q_k(X_i)\) on the six earlier proper
labels. The same weighted input identity
\(wX^k=wa_3+\theta q_k\) holds on the earlier physical
origin since \(P_k(0)=\theta_0=0\).

On all seven proper labels, the degree-six interpolation
polynomial of the values \(\omega_iP_k(X_i)\) differs
from \(q_k\) by \(C_6\) times its leading coefficient.
That coefficient is exactly
\[
 \sum_{i=1}^7\frac{\omega_i P_k(X_i)}{Q'_7(X_i)}
     =\int_0^1 B(Y) P_k(Y)\,dY =: A_k .
\]
Indeed the signed cardinal identity under the sum reconstructs
\(P_k\) on the full seven-site rule, with degree \(\le5\).
The defect in the actual input identity is therefore exactly
\(\theta_z C_6(z)A_k=A_k/B(z)\) at the last proper
receiver, and zero at every earlier donor. No division by
\(A_k\) is needed.

A lower triangular reverse \(M\) sends that difference into
the last coordinate with multiplier \(d=M_{zz}\), its actual
physical diagonal. The other terms give
\[
        D_k=-wJ_XP_k+\theta p_3+d\,A_k e_z/B(z)
\]
by the actual lower scalar and marked actions. Pair this with
\(B\). The marker term vanishes by the leading-coefficient
cardinal identity; the scalar term is the integral, by the
true degree-thirteen rule and the old roots of \(B\).
Thus the two necessary **undivided** equations are
\[
             d A_4=C_4,\qquad d A_5=C_5,\qquad
             C_k=\int_0^1 B(Y)J_YP_k(Y)\,dY .
\]
In particular \(A_4C_5-A_5C_4=0\). A zero \(A_k\) with
\(C_k\ne0\) would already rule out that orientation;
if \(A_k=C_k=0\) that one test does not constrain the self.
If both \(A_k\) are zero, both \(C_k\) must be zero;
if either \(A_k\) is nonzero, its equation fixes the
self and the cross condition is exactly the compatibility
of the other. These branches explain why an unsupported
ratio division cannot replace the test.

## All orientations at the certified density

In fact both \(A_k\) are strictly nonzero in each of the
four real orientations. In increasing order of \(z\),
the replay outwardly isolates the original cross residual
in the disjoint intervals
\[
 \begin{gathered}
 (-2.289,-2.287)\,10^{-13},\qquad
 (-6.645,-6.643)\,10^{-12},\\
 (-3.919,-3.916)\,10^{-11},\qquad
 (-7.369,-7.366)\,10^{-11}.
 \end{gathered}
\]
Thus no requested physical diagonal exists, before any
attempt to solve other rooted equations or the old bank.
These signs depend on the exact selected density and its
orientation, not on the preceding clock sample used for the
positive scalar attachment.

## Exact replay

The predecessor manifest
`f7ea4882a7ea368eb7ea9dcfb271f17c94572c664f7702417dcbba93de076f4f`
and its source bytes are pinned. The new verifier reruns the
original exact two-moment contraction, matches both monic
polynomials by guarded solves, divides \(\mu\) by each true
isolated root using synthetic division, and outwardly checks
the undivided expressions above.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
