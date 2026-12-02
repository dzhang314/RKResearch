# The next original fourth receiver fails on the fixed terminal-contact mesh

Keep the exact scalar geometry of the
[moving-p terminal-contact root](../erk12-f8-two-old-eleven-scalar-terminal-contact)
in the genuine two-old-pair eleven-site family, with the
literal roles \(p_1,s,p_2,u,t,r\) fixed.
The previously paid contact-free terminal determinant
is not enough to advance to a full method: even the
first of the four remaining **unshared** scalar rows
fails an earlier genuine fourth-input compatibility
condition. All four possible first choices are excluded
at this fixed mesh only. No restriction here is asserted
for moved \(a,s,p\), another root, or a different source span.

## Exact true six-node post-r compatibility

The genuinely complete old cubic frame has rank six.
Thus at an unshared row after \(r\) the supported
coefficients on the six old data are determined by
the true direct cubic-input action once its earlier
unshared taps are specified.
The available independent innovations at the very
first such row are only \(s,u\).
The old \(t,r\) columns are present as actual old
data, not equivalent extra independent innovations.
Redistribution between equal signed pairs does not
change their actual word action.

On the true three-dimensional fourth deficit space
\(V\subset YP_3\), the two innovation functionals are
\(f\mapsto f(s)-\Phi_s(f)\) and
\(f\mapsto f(u)-\Phi_u(f)\).
Their actual two-by-three matrix has rank two here.
The verifier uses a true basis of \(V\):
the leading clock defect \(Y(Y-1)(Y-t)(Y-r)\) in
local units and the exact cubic interpolants of the
real old \(d,P\) exposures at \(0,1,t,r\).
Take a nonzero actual \(f\) in the joint kernel by
its true cross product. Its gauge is the one in
the arithmetic checker, including the sign.

At all five original early distinct labels \(p,s,u,t,r\),
the actual fourth \(T\) response on this input is \(-Jf\);
the earlier \(s,u\) reads vanish by construction.
The actual \(t\) data at \(r\) are already part of the
old supported coefficient, with zero innovation because
\(f(t)=\Phi_t(f)\).
The previously certified \(r\) compatibility therefore
puts the five physical values \(g_i Jf(y_i)\) on a cubic
(\(g_i\) are the true scalar cofactor integrals).
At the next unshared row there is still no live innovation
on this true input, so its new value must join the same cubic.

Let \(E_6\) be the product of the first six actual physical
scalar clock factors, including the chosen next label,
and \(N\) the monic eleven-node polynomial.
The exact fifth divided difference is the integral
\[
                    \int_0^1 Jf(X/p_{\rm phys})
                               \frac{N(X)}{E_6(X)}\,dX .
\]
Indeed the actual six-node Lagrange interpolation is exact
for \(Jf(X/p_{\rm phys})\) of degree at most five.
The cofactor denominators are exactly the physical
distinctness products. There is no extrapolated order
estimate or extra moment assumption in this identity.

## Exact fixed-mesh failure

All four possible first choices are guarded and fail.
For \(a_{\rm phys}\), then increasing order of the three
remaining cubic roots, the displayed nonzero signs are
\(-,-,+,-\).
The checker independently compares the physical integral
and the original cofactor residual divided by its genuine
fifth-degree distinctness product.
The positive prior terminal-rank identity concerns a
different original condition and is unaffected.

## Replay

Python 3 and python-flint.
The hash-pinned terminal-contact sibling must be adjacent
or supplied through RK_CONTACT.

~~~sh
set -o pipefail
python3 -B fourth_late.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
