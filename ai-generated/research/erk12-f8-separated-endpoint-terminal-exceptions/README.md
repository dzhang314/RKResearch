# The two exceptional denominators of the moving terminal contact cannot vanish

Retain the actual separated-endpoint real F8 geometry,
the full genuine fifth scalar cofactor space including its
three-contact direction, and a genuine correction on every
readable old nonorigin history. These are the hypotheses
of the
[original terminal condition](../erk12-f8-separated-endpoint-active-terminal).
Here we close both exceptional branches \(J_5(k)=0\)
and \(\Xi=0\), for all guarded moving clean contact values,
not merely for a single scalar mesh.

Write \(x,y,1\) for the actual distinct nonzero
primal-forward clean contacts, with \(x\ne2\) from its
original forward guard, and
\[
       m=(1,\omega,\nu),\quad
       \omega=y^3(6y^2-15xy+10x^2)/x^5,\quad
       \nu=(30x^2y-20x^2-60xy+45x+30y-24)/x^5 .
\]
Both \(\omega,\nu\) are live. Let \(r=1-k\ne0\) be the
true primal last active scalar. Set \(M(X)=(X-x)(X-y)(X-1)\).
The actual source basis is \(h_0=XM,\ h_1=X^2M,\ h_2=Xp_2\)
where \(p_2\) interpolates \(m_i/x_i\) at the three contacts.
We use the exact original relations, not just their
determinantal elimination: \(J_5(k)=0\) would force
\(I_rh_j=0\) for all \(j\); \(\Xi=0\) would force
\(\Lambda(h_j)=0\) for all \(j\).

## The terminal Jacobi zero

Reflection gives \(J_5(r)=0\). Put \(A_j=\int_0^r X^j(X-1)\,dX\).
The first two original primitives being zero gives
\[
       A_3-(x+y)A_2+xy A_1
        = A_4-(x+y)A_3+xy A_2=0 .
\]
Their determinant \(A_1 A_3-A_2^2\) is
\(r^6(3r^2-12r+10)/720\), whose gcd with \(J_5\) is one.
Thus the true sums are necessarily
\[
 x+y=\frac{r(4r^2-15r+12)}{3r^2-12r+10},\qquad
 xy=\frac{r^2(6r^2-20r+15)}{5(3r^2-12r+10)}.
\]
These follow from the actual first two sources and do
not fix the orientation of \(x,y\).

Use \(K(a,b)=\int_0^r X(X-a)(X-b)\,dX\). Multiply the
third actual primitive \(I_rh_2\) by the guarded
\(x^5(x-y)(x-1)(y-1)\). Its exact numerator is
\[
 \begin{split}
 N={}&x^4(y-1)K(y,1)\\
     &-y^2(6y^2-15xy+10x^2)(x-1)K(x,1)\\
     &+(\nu x^5)(x-y)K(x,y).
 \end{split}
\]
This is just the three actual cardinal primitives,
before making any quadratic root choice. Substitute
\(y=S-x\) with the proved sum \(S=x+y\),
and divide by \(x^2-Sx+P\) with \(P=xy\).
The exact remainder is \(A+B x\), whose conjugate
product is \(A^2+ABS+B^2P\). If either original
orientation had zero third primitive this product
would be zero. Its numerator has gcd one with \(J_5\),
and all rational denominators in the calculation are
also coprime with \(J_5\). The proof includes the
central Jacobi root \(r=1/2\) and all other roots;
no positivity or finite-place specialization is used.

## The contact functional zero

The condition \(\Xi=0\) is \(B_*=0\), where
\(B_*=\sum x_iJ_5(x_i)/(m_iM'(x_i))\); this uses the
reflection sign, irrelevant to its zero. On this
branch the first two original requirements are
\(\Lambda(h_0)=\Lambda(h_1)=0\). Extract the exact
numerators of \(\Lambda(h_0)/(x^3(x-2))\),
\(\Lambda(h_1)/x^4\), and \(B_*/x\).
Every extracted factor is already guarded live.
For these original three polynomials the exact
elimination contains
\[
 \begin{split}
  &y^3(y-1)(5y-4)(9y^2-21y+16),\\
  &y^2(y-1)(1240x+1935y^3-4143y^2+2076y).
 \end{split}
\]
After the actual nonzero/different clock guards, the
only real first-line possibility is \(y=4/5\), since
the quadratic has discriminant \(-135\).
The second then gives \(x=0\), impossible.
No division by \(\Xi\) or \(J_5(k)\) was used in
either contradiction. Both same-time exceptional
conditions are also excluded.

A regular all-moving completion with \(B_*J_5(k)\ne0\)
is not ruled out here, nor is an actual fifth
rank drop. This is not a width-twenty lower bound.

`SYMPY_GROUND_TYPES=flint python3 -B verify.py | cmp - verify.log`
and `sha256sum -c MANIFEST.sha256` independently recompute the
rational symmetric solve, full quadratic norm/gcd,
and exact Gröbner projection from the original
three real-source numerators.
