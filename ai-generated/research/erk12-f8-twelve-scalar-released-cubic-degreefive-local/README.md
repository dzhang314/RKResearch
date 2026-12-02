# Exact genuine degree-five local prefix, without its physical two-node cardinal lift

Use the actual
[released-cubic twelve-scalar allocation](../erk12-f8-twelve-scalar-released-cubic-ten).
For a prospective ordinary-order-eleven continuation, the ten
nonendpoint scalar positions allow **degree five** in the
fifth cofactor. This degree uses the genuine order-eleven
root budget: the bottom-child product after removing \(K\)
has degree at most \(n-3+j\le8\) when total \(n+j\le11\),
and the paired unary/sibling products have degree at most
\(3+m+j\le8\). Degree five at the fifth does not meet the
genuine order-twelve allowance in the same topology.

This note pays all original words through five on eight
real **local effective cells** with rational defects and
rational ratios, and then proves that **this fixed first
eight cell choice has no physical cardinal lift** with
exactly two more nonendpoint labels. The two statements
are separate: no ordinary order-eleven tableau or stage
upper bound is asserted.

## Exact actual local prefix

Retain the scalar profiles from the order-ten construction,
with actual \(d=D(Y)R\), \(R_i=1/\gamma_i\),
\(D(Y)=-[1+k(Y-1)]/2\), true
\(\mathcal Ld=DRF\) for affine \(F\), and genuinely independent
pure cubic \(R E\) with \(E\) nonzero at the root of \(D\).
After the old Euler row, use the rational anchors
\[
 (s,u,t,H_s,H_u,H_t,k,w)
 =(31/20,1/2,7/5,-3/8,-1/2,-1/2,3/20,23/20).
\]
Solve the actual first quartic frames as in the positive
released-cubic example. The fourth singleton \(v\) gets
its actual clock from the original projected two-alias
linear factor. Here \(v\simeq1.92988\). At the fifth
singleton \(w\) there is exactly one original quartic
alias and its live cofactor ratio fixes the actual row.
After these six effective cells, interpolate the original
fifth outputs for \(\mathcal LY^4\) and \(\mathcal L(Y^3R)\)
by true degree-five cofactors. Every previous lower
target is retained.

At the sixth ordinary singleton \(x\) the true eight-feature
frame on six preceding donors has two actual aliases. For
each, \(I_i\) is the original nominal primitive, and
\(J_i\) is the unique degree-at-most-five interpolant of
\(\gamma_y I_i(y)\) on the six prior actual labels.
The two original necessary read equations are
\(\gamma_x I_i(x)=J_i(x)\). Their cross polynomial,
after removing \(Y^2\) and the genuine six-donor product,
is exactly quadratic. One factor gives the old \(w\);
the other gives the actual distinct \(x\simeq1.45337133938\).
The replay checks both original ratio equations at \(x\)
and then all eight original word-basis read equations.
At the next singleton choose \(y=17/10\); its one live
original alias gives its actual ratio and exact row.
All eight effective labels are distinct and live. Their
eight input columns are independent. No scalar output
masses have yet been attached to these local ratios.

The replay evaluates all 63 literal word vectors (constant
plus 62 nonconstant) on the strictly chronological rows,
directly and from their actual proved cofactor recursion.
It finds true \(P_2\) cubic and \(P_3\) quartic, and a real
degree-five fifth cofactor with nonzero leading coefficient.
In particular the local prefix is not merely a declared
model; its original word payments are verified exactly.

## The fixed local physical lift is impossible

A genuine twelve-label quadrature would have ten
nonendpoint nodes. If these first eight local clocks
and their ratios are retained, then for some nonzero
physical scale \(a\) the remaining two nodes would give a
monic factor \(W_2(T)\). Writing \(E_8\) for the monic
actual eight-node product in local coordinates, put
\[
 \mu_j=\sum_{i=0}^{7}\gamma_i y_i^j/E_8'(y_i),
                    \qquad0\le j\le7.
\]
The first eight actual cardinal ratios impose, up to
one common nonzero factor, the exact eight physical
moments \(a^j\mu_j\) of \(T(T-1) W_2(T)\).
This is the eight-point Lagrange representation of the
bare cardinal evaluations; it does not assume a particular
late order or signs of the two nodes. Since a degree-two
\(W_2\) is orthogonal to every shifted Jacobi
\(G_j(T)=\mathrm{Jacobi}(j,1,1,2T-1)\) for \(j\ge3\)
against \(T(T-1)\), a necessary scale relation is
\[
       \sum_{i=0}^{j}[T^i]G_j\ a^i\mu_i=0,
                         \qquad j=3,\ldots,7 .
\]
The replay computes all five exact rational polynomials
in \(a\), and their gcd is a nonzero constant.
There is no physical lift at this fixed local prefix,
even before asking for real or distinct two late nodes.
This is not an exclusion for different early choices in
the degree-five ordinary-eleven chart.

## Reproduce

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B local11.py | cmp - local11.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy; optional FLINT backing. No forward
numeric fit, pinned Lean cache or external mesh is used.
