# A literal real 20-stage F9/R4/S7 active-origin entrance of exact order ten

This is a nonvacuity control for the
[all-three-off-mesh obstruction](../erk12-f9-r4-s7-all-offmesh),
not a new ordinary order-eleven or order-twelve upper bound.
It uses the actual scaled nine-row dense-five forward bank,
the true four-row old ordinary-three reverse bank, and
seven physically retained scalar sites, including a genuinely
receiving and transmitting origin. There is no forward fold.

Take the scalar nodes \(0,y_1,\ldots,y_6\), with \(y_i\)
in increasing order the six distinct real roots of the
monic \(J_6\) for \(Y\,dY\). Rational opposite signs in six
disjoint interior brackets give all six simple roots.
The cardinal formula defines their exact weights;
all seven are strictly positive by outward evaluation.
Division by \(Y J_6\), using orthogonality to degree at
most five, proves scalar quadrature exact through degree
twelve. Scale the original forward rows by \(d=1/2\)
and its true degree-\(j\) decoder coefficients by \(d^{-j}\).
All scalar \(x\) are off the original \(0,d/2,d\), with
the original polynomial and outward separated clocks checked.
Use old labels \(0,y_1,y_3,\rho=y_5\) and literal
scalar chronology
\[
                  (y_2,y_4,0,y_1,y_3,y_5,y_6).
\]

The old bank is the true strict RK3 four-row construction:
its final old weights \(g,h\) on \(a=y_1,b=y_3\) are
\(g=\rho^2(3b-2\rho)/(6a(b-a))\) and
\(h=\rho^2(2\rho-3a)/(6b(b-a))\).
Its internal tap into \(b\) is chosen so that the
old \(e=LY-Y^2/2\) difference satisfies \(g e_a+h e_b=0\).
Hence its final row pays \(1,Y,Y^2,e\) by the
honest integral. Inverting exactly that four-column
frame gives the three original decoder rows; it
reproduces every word through the second degree and
the last old primitive equals \(I_\rho D_R\) on all
four coordinates. Its true cubic excess space is the
standard \(V_3=Y(Y-\rho)P_1\), as in the original
truthful four-row classification.

Write \(R_i=[\lambda_i k_d(x_i)Q'(y_i)]^{-1}\) on all
seven, including origin. Put the actual second scalar
tap to zero. The original first two \(-I_\ell,-I_t\)
are independent on \(V_3\) (their actual determinant
is separately guarded). Thus for each true cubic
\(v\) they uniquely determine the affine polynomial
whose values at the first two sites are
\(-I_\ell v/R_\ell,-I_t v/R_t\). At every later site
prescribe the actual cubic defect to be \(R_i\) times
that polynomial. Use the literal two earlier
\(V_3\) evaluations to solve the two causal taps.
They are independent, since both \(\ell,t\) differ
from old \(\rho\) and origin. The actual third row
at zero receives nonzero cubic leakage. The next
scalar row also takes its origin input with coefficient
\(1/10\). Since \(v(0)=0\) this does not change the
previous true cubic payment on its original inputs,
but it transmits the actual cubic error at the next
primitive. The transpose has a strictly nonzero
physical coefficient on this path, about
\(0.586107348602\).

There are 24 raw rows. The exact normalized-column
argument in the obstruction packet gives four and
only four prescribed negative-to-scalar fusions,
with outgoing columns and output weights added.
Outward literal inspection checks those row equalities'
enclosures, strict chronology and separation of all
20 remaining rows. The mathematical equality of the
four aliases follows directly from the copied
incoming weights, not interval overlap.

**Exact ordinary ten.** The original forward profiles
are honest through size five, and the true reverse
values on shorter paths are honest. Through size ten
there is at most one child/source of size at least
six, and the only maximal length-three context has
a genuine size-six source. Its cubic response is in
\(R P_1\), orthogonal to \(\lambda k_d P_4\) by
distinct-node Lagrange comparison; the actual size-six
span is contained in this larger polynomial space.
The signed transpose and genuine scalar quadrature
then cancel the nominal terms by exact Fubini.
This proves every equality through ordinary ten.
Independently the literal leaf-graft recursion
encloses zero for all 1,205 rooted conditions through
ten. At size eleven it separates the first failed
shape, written in bracket notation as
~~~text
[[][][][][[][][][][]]]
~~~
with normalized residual
\(0.000519805809506785\ldots\) strictly positive.
Thus this example is not ordinary eleven or twelve.

## Replay

Python 3 plus python-flint. The earlier rational forward
source is digest-pinned. Set RK_RESEARCH_DIR only when
running outside the original research tree.

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 active.py | cmp - active.log
sha256sum -c MANIFEST.sha256
~~~
