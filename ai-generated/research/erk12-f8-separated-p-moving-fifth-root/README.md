# Moving separated-p geometry pays the true fifth gate at a certified real root

This continues the actual
[separated-p rank-six forward construction](../erk12-f8-separated-p-pure-cubic-eleven)
and its
[original high-prefix equations](../erk12-f8-separated-p-prefix-gates),
varying the normalized \(t\) with \(s=3\).
It is genuinely different from the blocked
[fixed \(t=2\) fibre](../erk12-f8-separated-p-fixed-fibre-gate).
The actual receiver order starts \(p_1,s,p_2,t\);
choose \(r=v\) as the fourth effective
label, then the live unshared \(u\).
The result gives an exact **lower and
first high-prefix scalar feasibility**,
not ordinary order twelve or a new stage bound.
The true complementary late \(H\) adjoints
have not been assembled in this packet.

## The exact three-equation root

For \(s=3\), the verified genuine
high-prefix formulas are
\[
 \nu(t)=\frac{t^2(6t^3+23t^2-262t+486)}{253},
 \qquad \tau(t)=-\frac{4(3t^2+23t-48)}{7t-18},
 \qquad z_s=27/11 .
\]
Set the physical labels to
\(p=1/\tau,\ t_{\rm phys}=t/\tau,\ s_{\rm phys}=3/\tau\).
There is one certified real root of the
specified three-equation system in the recorded
rational cube about
\[
 (t,v,u)\approx
 (1.8198964551934289,\ -0.02908392572838071,\
                                   0.8585287366717130).
\]
The width-20 construction is real and signed
if ultimately completed; these actual
\(v<0\) and \(s_{\rm phys}>1\) are not
treated as inadmissible positive-quadrature
branches.

The four linear rows solve for the four
lower coefficients of the genuine free
quartic \(Q_4\) in a shifted Legendre basis
(its highest coefficient is pinned nonzero).
They are the two original nodal equations
\(\int\Pi=\int Y\Pi=0\), the true common
\(z_s\) ratio, and the fourth \(B_0\) primitive
read as in the fixed-fibre derivation.
Here \(\Pi=Y(Y-1)(Y-p)(Y-t_{\rm phys})
(Y-s_{\rm phys})(Y-v)Q_4(Y)\) is in
physical units, and \(B_0,B_1\) span
the true \(D_s\)-null prefix space.
The three checked nonlinear equations are:
1. the other **original** fourth read \(B_1\);
2. \(Q_4(u)=0\), with \(u\) an actual
   available distinct free scalar label;
3. the genuine fifth primitive read on
   the true \(\ker D_s\) input with
   \(f(v)=z_v f(p)\).

The fifth equation evaluates the actual
divided-difference cofactor integral at \(u\).
The fixed rank-four solve keeps the earlier
equations exactly, not by comparing
small numerical residuals.
A native Arb interval automatic derivative
checks the preconditioned map on a rational
cube of radius \(10^{-60}\).
The center displacement is below \(10^{-88}\)
and the sup-norm contraction factor is below
\(10^{-35}\).
All original Gauss, clock, and live-weight
denominators are guarded in that cube.
The contraction theorem proves a unique
real exact common zero **in the cube**.
No global uniqueness is assumed.

The four disjoint rational brackets about
\(0.1441927793,\ 0.3880766087,\ 0.6019723389,\
0.8585287367\) each contain a distinct real
root of the actual quartic. Other fixed
physical labels are separated from those
and one another by more than \(0.028\)
across the guards. The ten exact cardinal
weights have absolute value \(>.009\);
both signs are genuinely present.

## Actual old and innovation guard

Choose the first two free roots as the
literal old signed mates \(a,b\).
The independent outward checker reconstructs
the original rank-four \(p_1,s,p_2\) moment
solves and the actual rank-six \(t,r\)
predecessor frames.
It verifies the original old defect \(d_{p_1}\)
and both pooled \(p_2\gets s\) and \(t\gets s\)
coefficients are nonzero.
For actual \(r=v\) it obtains its nonzero
\(r\gets s\) tap from its paid extra
third direction in \(W_3^*\).
The exact two \(B_0,B_1\) equations
are precisely the consistency conditions
on the kernel of that direction; thus this
tap and the original six-old solve achieve
the actual causal fourth payment on
\(W_3^*\), not just a formal lower degree
interpolant.

At the first unshared \(u\) after \(r\) the
original \(V\) has rank two. Its true
\(D_s\)-null input is nonzero and paid
by the fifth equation; the complementary
tap is determined by the true monic
fourth defect at \(s\).
Finally the actual \(D_s,D_u\) responses
on this \(V\) are outward-proved independent.
Any subsequent receiver consequently has
the required **two genuine earlier
innovation directions** for the scalar
\(T(V)\) equations. This does not pay
the complementary late forward \(H\)
adjoint conditions; those remain
additional. Nothing is inferred here
about all original trees through order 12.

## Replay

Python 3, SymPy, and python-flint.
Set RK_PREFIX_PACKET if the earlier
prefix-gate packet is not adjacent.
The exact original kernel and outward
certificate require no numerical discovery
code.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
