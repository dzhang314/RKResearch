# A true signed scalar attachment on the nonzero-shift quintic branch

This is a **scalar layer**, not eight literal reverse rows.
It gives fourteen distinct real scalar sites with individually
nonzero signed cardinal weights and a moving old two-copy orientation
on the exact
[regular nonzero-shift quintic curve](../dirk14-diffuse-d2-quintic-nonzero-shift-gate/README.md).
The actual seven cofactor contacts are verified for one illustrative
choice of six proper head clocks; those six can be moved independently
at the scalar stage, with weights recomputed. The early chronological
row gates, any forward restore, full ordinary order, and the
twenty-stage width remain separate.

Let \(z\) be the parameter of the exact regular quotient gate,
\(t=(1-z)/(2z+1)\) the dimensionless eighth clock, \(\eta\ne0\)
the physical scale, and \(r=(2z+1)/(8z+1)\).
Use its seven proved unscaled scalar moments, dividing the common
live factor \(r\) out to obtain \(\widehat m_j(z)\) for \(0\le j\le6\).
Define the degree-six kernel \(K\) uniquely by
\[
          \int_0^1 X K(X) X^j\,dX=\eta^j\widehat m_j(z),
                         \qquad 0\le j\le 6 .
\]
The \(7\times7\) matrix is \(G_{ij}=1/(i+j+2)\); its rational inverse
is computed and verified exactly. Write \(R_7=XK/[X^6]K\).
Its three required distinguished roots are
\(1,X_*,X_b\), the old weighted endpoint, first-forward null slot,
and old weighted proper clock. With \(s=1-X_b\),
\(a=(1-X_*)/s\), the original undivided
[old Jacobi restore equation](../dirk14-null-restore-projected-budget/README.md#a-genuinely-moving-old-control-not-a-change-of-late-receive-orientation-alone)
gives the fourth scalar equation.

## Real branch certificate

The four equations are \(K(1)=K(X_*)=K(X_b)=0\) and the original
old orientation. The code pins rational decimal centers in coordinates
\((z,\eta,X_*,X_b)\), near
\[
    (0.46901400912867,\ 1.32864949316816,\
                0.07572208171399,\ 0.52904344945518).
\]
It verifies a genuine contraction of \(x\mapsto x-BF(x)\) on the
closed radius-\(10^{-65}\) box, with a fixed rational matrix \(B\)
and \(\det B\ne0\). Every division pivot is checked by strict outward
enclosures. Forward automatic differentiation encloses the Jacobian
on the entire box. The infinity row-sum bound for \(I-BDF\) is
less than \(10^{-25}\) there, and the literal center displacement
plus that Lipschitz bound times the radius is strictly inside the box.
Thus the kernel roots and original old orientation occur at an exact
same real point, not independent small residuals.

The degree-six coefficient is live, and three other simple roots
of \(K\) are certified by uniform opposite endpoint signs and
narrowed derivatives, near \(0.26329939,0.77692148,0.93081706\).
These six distinct roots exhaust the polynomial. The origin from
the other factor of \(R_7\) is separate. In particular
\(a\in(1.962,1.963),s\in(.4709,.4710)\).
The pinned canonical old replay checks its actual old 72 component
reads, 200 rooted profiles, rank and copy guards, and the old dirty
root in \((1.456,1.460)\). It checks the first-forward null divisor
and the three available nonzero second-forward restore divisors,
not the future actual restore actions.

## Literal scalar cardinals on an example head

The exact scalar kernel depends on \(z,\eta\), not on the six
earlier proper labels used in the local reciprocal interpolation.
Use the illustrative dimensionless labels
\[
             1/8,\quad7/16,\quad2/3,\quad-1/2,\quad-3/4,\quad6/5 .
\]
For their hull \(\Phi\) take \(M\) as the monic degree-five
polynomial part of \(\Phi/(\Phi/M)\) determined by the fixed
inversion coefficients of the proved quintic gate. Explicitly,
multiply \(\Phi\) by the known first six negative Laurent terms
of \(M/\Phi\) and take the polynomial part. This makes the
coefficients of \(\Phi/M\) through \(Y^{-4}\) precisely the
specified \(\ell_0,\ldots,\ell_3\). No constraint on
\(\ell_4\) is used by the regular eighth equation or by the scalar
functional through degree six. In particular the same \(K\)
remains valid when these six labels move and their \(M\) is rebuilt.

Let \(S_7=(X-\eta t)\Phi_X\) and \(L=S_7R_7\); the total hull
has the seven proper contacts plus the seven distinct residual
sites. The correct scalar cofactor numerators are the exact
\(M(X_i/\eta)\) on the first six, and \(M(t)-\lambda\Phi(t)\)
on the seventh. Indeed the
[seven-moment identity](../dirk14-diffuse-d2-quintic-nonzero-shift-gate/README.md#next-exact-scalar-gate-not-yet-an-attachment)
and Lagrange interpolation give
\[
 I_i=\Theta\bigl(M_X(X_i)-\lambda_X\Phi_X(X_i)\bigr),
 \quad I_i=\int_0^1 L(X)/(X-X_i),\quad
 \Theta=\frac{\eta}{r[X^6]K},\quad
 \lambda_X=\lambda/\eta.
\]
All seven stated values and every denominator are live. The
original unique cardinal weights \(b_i=I_i/L'(X_i)\) are
individually live at every site, with lower separation \(0.038\).
Their scalar moments through degree thirteen hold exactly,
and their pure size-fifteen scalar defect is strictly nonzero.
Interval equalities in the replay check these literal values
from independently formed hulls; their exactness is the
polynomial/moment deduction, not containment of zero alone.

Requires Python 3, SymPy and python-flint plus the frozen
quintic gate and three canonical old dependencies pinned in the script.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
