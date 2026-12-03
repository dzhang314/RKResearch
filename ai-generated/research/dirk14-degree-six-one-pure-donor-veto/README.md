# A single extra clean donor cannot pay this full-support degree-six primitive

This is a reusable **scalar obstruction**, with a literal
DIRK application. It excludes the next marked receiver
using just one extra unmeasured clean old donor when
the prior nonlinear support is already full. It does
not exclude a genuinely dirty ninth or a different
new-side grade/clock-support condition.

## Algebraic statement and all coincident clocks

For real \(e,t\) with \(t\ne0,1\), there are **no**
real \(k,a,z,q,d\) for which every \(p\in P_6\) satisfies
\[
 \int_0^t p=k\int_0^1 p+a\,p(0)+z\,p(1)+q\,p(e)+d\,p(t).
\]
Neither \(e\) nor \(t\) is assumed in \([0,1]\).

Write \(J\) for the primitive from zero, \(I=J|_1\), and
\(L_e(T)=T(T-1)(T-e)\).
If \(e\notin\{0,1,1/2\}\) and \(t\ne e\), take
\[
  G_j=L_e((IL_e)T^j-I(T^j L_e)),\qquad j=1,2,3.
\]
They vanish at all three earlier numerical evaluation
sites and have integral zero, so each must satisfy
\(JG_j(t)=dG_j(t)\). Cross multiplication with the first
input gives two determinants with common live factor
\(t^4(t-e)(2e-1)(t-1)^4\).
Their remaining numerators, in increasing \(j\), are
\[
\begin{aligned}
 R_1&=-3e^2+2et+2e-t,\\
 R_2&=-35e^2t-14e^2+24et^2+32et+10e-12t^2-5t .
\end{aligned}
\]
The exact \(t\)-resultant is
\(3e^2(e-1)^2(2e-1)\), nonzero in this branch.
No original \(G_j(t)\) was divided out.

If \(t=e\notin\{0,1\}\), the actual first input
\(G_1(t)\) is zero, yet
\(JG_1(e)=-e^3(e-1)^3/120\ne0\).
This identity is valid even at \(e=1/2\).
For \(e=1/2\) a separate earlier-null pair is
\(L_e,L_e(T^2-T)\), both of integral zero.
Their exact determinant is
\(t^4(t-1)^4(2t-1)/24\), forcing \(t=e\);
the actual \(JL_{1/2}(1/2)=1/64\) also directly
fails the undivided comparison.

If \(e=0\) or \(1\), its evaluation is simply
another coefficient on an existing endpoint.
The endpoint-and-integral-null pair
\[
 T(T-1)(5T^2-5T+1),\qquad
 T(T-1)(14T^3-21T^2+9T-1)
\]
has determinant \(t^4(t-1)^4(7t^2-7t+2)/3\),
nonzero off the two endpoints. This includes all
pure endpoint repeats.

## Literal full-support implication

Suppose the actual earlier \(F_7\) spans the **whole
physical coordinate space** on the original impure
seed sites. Its complementary earlier stages consist
of a physical origin and a true pure emitter at
unscaled clocks \(0,1\), and a single further pure
unmeasured donor at \(e\). There are no other earlier
rows. The emitter is the actual seed output \(\beta\)
with scalar quadrature degree five and live
\(\varepsilon=\beta C^6-1/7\).
Assume a contemplated new measured row at \(t\) is
pure through seven, and its **actual size-eight
deviations** must be a common multiple \(k\) of the
emitter's. In the
[disjoint degree-eight fold](../dirk14-degree-eight-inactive-fixed-mark-cap/README.md)
this is earned from the original rooted trace, not
an extra simplified tree order condition.

Then every earlier \(F_7\) input must have true new
action \(k\beta\). The literal full-support premise
therefore fixes all original impure taps to the
corresponding \(k\beta\) taps. The remaining earlier
taps can only be on \(0,1,e\), plus the actual self.
This allows arbitrary signs and zero weights and
works with physical duplicated clocks.

Purity through seven pays the original scalar
primitives on \(P_5\). The proportional **actual**
sixth scalar print of size eight requires the scalar
action on any \(p\in P_6\) to be
\(Jp(t)+k\varepsilon[T^6]p\).
But the \(k\beta\) contribution to that scalar
input is exactly \(kIp+k\varepsilon[T^6]p\).
Cancelling the common sixth error gives precisely
the impossible degree-six primitive statement.
There is no use of a hypothetical size-nine mark.

In particular, the positive
[changed-origin rank-six seed and clean ninth](../dirk14-varying-origin-clean-ninth-old/README.md)
cannot be continued by treating that single pure
ninth as an extra unmeasured donor and seeking the
next fully aligned old measured row in the same
fold. The earlier exact nine-row bank and its low
detector remain valid. A ninth with genuine original
defects, a smaller actual \(F_7\) support, or
a different new marked trace space is outside this
argument.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
