# Exact five-equation real root for the three-rough F15 ingress and high gates

This freezes the exact combined lower and higher
parameters of the separate physical 19-stage
construction. All five equations below are genuine
original source equations once the displayed
linear definitions are made. This packet itself
is an existence proof for their real zero, not
a standalone rooted-tree or tableau certificate.

## 1. Original lower source, including the fourth reader

Choose \(\Theta=5/2\) in the original
[variable dense-five F8 / free-\(\sigma\) F9 bank](../erk12-f9-free-sigma-quadratic-projection).
The four early rough physical clocks are \(\rho\)
times the exact ratios
\[
 (9223366,\ 41014471,\ 59184166,\ 81595742)/9223366 .
\]
Write them as \(\rho,u,x,y\), and put
\(K_3=X(X-1)(X-u/\rho)\). To obtain a lower
physical primitive polynomial \(L=XG\),
its true size-six input \(P\) must belong
to \(K_3\mathcal P_2\cap\ker\Lambda\).
Here \(\Lambda\) is the pinned original
projected source functional at \(\Theta=5/2\).
Define \(P(G)\) by solving the first three
original primitive reads
\[
      \rho I_{s/\rho}P(G)=sG(s)
              \quad(s=\rho,u,x).
\]
The original \(3\)-by-\(3\) matrix on \(K_3\mathcal P_2\)
is live. Its kernel would otherwise have a
degree-at-most-six primitive with double
zeros at \(0,1,u/\rho\) and a seventh zero at
\(x/\rho\). This is an actual chronological
inverse, not a fitted nodal projection.

Use monic Jacobi polynomials \(J_j\) for the
positive continuous weight \(X(1-X)\), and
define
\(\beta=-\Lambda(P(J_5))/\Lambda(P(J_4))\),
\(Q=J_5+\beta J_4\).
The invisible polynomial is \(L_{\rm inv}=XQ\).
Its strict original \(y\)-tap
\(\kappa_y\) is forced by the fourth
primitive equation on \(P(Q)\):
\[
 \rho I_{y/\rho}P(Q)-yQ(y)=
                         \kappa_y P(Q)(x/\rho).
\]
The divisor is guarded. For a
visible polynomial define
\[
 G_*(X)=J_6(X)-\frac{J_6(w)}{J_4(w)}J_4(X)
   +\omega\left(S_a(X)-\frac{S_a(w)}{J_4(w)}J_4(X)\right),
 \quad
 S_a(X)=\sum_{j=0}^3\frac{J_j(X)J_j(a)}
                               {I(X(1-X)J_j^2)} .
\]
Solve for \(\omega\) from the original
\(\Lambda(P(G_*))=0\), with its divisor live.
This ensures the first three real source
equations for both independent lower
columns. The first two nonlinear residuals
are \(Q(w)\) and the original fourth
reader equation
\[
        \rho I_{y/\rho}P(G_*)-yG_*(y)
                       -\kappa_y P(G_*)(x/\rho).
\]
The two lower polynomials \(XQ,XG_*\)
then vanish at the truthful old horizon
\(w\) and have the genuine reflected
singletons through mark three (amplitudes
zero and \(\omega\)), by orthogonality.
The latter amplitude is nonzero.

## 2. Three rough horizons and the physical high taps

The four new chronological old clocks
are \(h,e,z,w\), but only \(w\) is fully
truthful. Put \(K_5=X\prod_{r\in\{\rho,u,x,y\}}(X-r)\).
The actual remaining self-integral at
\(w\) is solved by
\[
 z=\frac{I_w(X(X-h)(X-e)K_5)}{I_w((X-h)(X-e)K_5)} .
\]
Writing \(C_v\) for the old degree-eight
cardinal at \(v\), the high primitive
polynomials for \(K_5X^i\), \(i=0,1,2\), are
\[
 L_i=I_X(K_5X^i)-I_w(K_5X^i)C_w
       -\eta h^i C_e-(\xi h^i+\zeta e^i)C_z .
\]
The physical high taps are
\(\eta/K_5(h)\) from \(h\) to \(e\),
\(\xi/K_5(h)\) from \(h\) to \(z\),
and \(\zeta/K_5(e)\) from \(e\) to \(z\).
This follows from their genuine
earlier contrast reads, not an
independent scalar discrepancy at each site.

For a polynomial \(P\) write
\(F(P)_j=I((1-X)X^jP)\), \(j=0,1,2\),
and \(D_a(F)_j=F_j-a^jF_0\) for \(j=1,2\).
The two safe degree-seven directions
must have \(D_a(F(L_i))=0\) for
\(i=0,1\). Subtracting \(h\) times
the \(i=0\) read from the \(i=1\)
read determines \(\zeta\) from the
first component of the actual \(C_z\)
column. Its second component is
the third nonlinear residual.
An invertible actual \(C_e,C_z\)
two-by-two solve on the \(i=0\)
reads determines \(\eta,\xi\).
All divided pivots are checked.
The last two nonlinear residuals
are the original order-eleven
high midpoint and amplitude conditions:
\[
 I((1-X)(X-a)(X-(1+a)/2)L_2),\qquad
 I((1-X)(X-a)L_2)-(1-a)^2\omega/6 .
\]
The sign in the midpoint condition
is the signed fourth-adjoint /
third-pure cancellation, not a
pure third moment imposed alone.

## 3. Outward existence and guards

The five unknowns are \((\rho,h,e,w,a)\).
The replay shows a rationally
preconditioned strict contraction
on a closed maximum-norm box of
radius \(10^{-140}\) about the
frozen rational center.
The actual invertible preconditioner
is exact rational; outward interval
AD on the whole box gives
center displacement below \(10^{-215}\)
and contraction factor below \(10^{-105}\).
Consequently all five original
equations vanish exactly at a
unique real point in this box.
The exploratory refinement is
not used by the proof.

All twelve distinct scalar labels
(the nine old and \(a,b_*=(1+2a)/3,1\))
have separation greater than .0364,
with every nonendpoint label interior.
The individual scalar/primitive
pivots in the circuit are greater
than \(1.77\cdot10^{-6}\) in absolute
value including the exact lower
evaluation determinant.
The physical row and full rooted
condition checks are in the separate
literal tableau packet.

## Replay

Python 3 and python-flint.
Neither numerical optimization
nor Mathlib is needed for the replay.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
