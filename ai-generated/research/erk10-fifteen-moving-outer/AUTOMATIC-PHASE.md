# The affine late phase is automatic in the regular origin-root chart

Continue in reverse ordinate \(y\), with
\[
 T_3(y)=(y-f)(y-g)(y-h),\quad
 P_{ab}(y)=(y-a)(y-b),\quad P_{de}(y)=(y-d)(y-e).
\]
Write \(V=V_c\) for the prescribed terminal cubic,
\(C_\nu=(1-R)V(R)\), and \(\beta=V(0)/T_3(0)\).
The usual distinctness, nonzero labels and \(C_\nu\ne0\)
are the only divisions in this observation.

For \(z=f,g,h\), the actual cardinal numerator is
\[
 \mu(z)= I\!\left(y(y-1)(y-c)P_{ab}(y)P_{de}(y)
                      \frac{T_3(y)}{y-z}\right).
\]
The coefficient of \(y^2\) in the quadratic interpolation
of the three values \(\mu(z)V(z)/z\) is
\(\sum_{z=f,g,h}\mu(z)V(z)/(zT_3'(z))\).
By substituting the cardinal formula and linearity of \(I\),
this coefficient equals
\[
\begin{aligned}
 &I\!\left(
  y(y-1)(y-c) P_{ab}(y)P_{de}(y)
  \sum_{z=f,g,h}\frac{V(z)}{z T_3'(z)}
                   \frac{T_3(y)}{y-z}\right)\\
 &\qquad= I\!\left((y-1)(y-c)P_{ab}(y)P_{de}(y)
                       (V(y)-\beta T_3(y))\right).
\end{aligned}
\]
Indeed \((V-\beta T_3)/y\) is already a quadratic
interpolant of \(V(z)/z\) at the three distinct, nonzero
tail nodes. The last expression is identically the already
paid [second symmetric head row](../erk10-fifteen-split-fixed-q-spectrum/HEAD-SYMMETRY.md).
It vanishes without dividing by any of the three cardinals,
so covers a zero score at a tail node as well.

Therefore \(-\mu(z)V(z)/(zC_\nu)\) is the value of a
single affine function at all three specified slots. The
affine late phase does not need a separate scalar solve or
the fixed-\(q\) decic specialization. The genuine remainder
proportionalities modulo \(P_{ab}P_{de}T_3\), equivalently the
remaining four head/inner contacts after the three tail
contacts, are still required. This is not a proof that every
split scalar spectrum constructs a tableau.
