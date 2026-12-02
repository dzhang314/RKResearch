# The linear-level degree-seven inlet cannot complete the proper tail

This is an original-action obstruction, not an obstruction to the
positive [six actual rows](../dirk14-diffuse-d2-polynomial-g-seven-rank-three-six/README.md)
or to all real width twenty. It explains why the symmetric polynomial
height chart must be changed **before** its early true G inputs are
all linear. The fixed six has no seventh; even changing scalar
amplitude while retaining the same linear early height cannot provide
eleven distinct proper clocks.

Use the physical normalized reverse row and fixed nonzero constant
\(k\). Suppose all earlier \(g(Y_i)=kY_i\), with actual
\(G_i=b_i g(Y_i)\). Suppose at least four of those earlier labels
are distinct nonzero proper clocks and all the individual weights
are live. The actual paid scalar reads are
\(A1=Y,\ AY=Y^2/2,\ A Y^2=Y^3/3+g\).
Assume the globally retained required output ratios for the two
true inputs \(G,YG\) are polynomial relative to \(g\) of degree
at most two and three, respectively; this includes both the
actual rank-three chart and its earlier higher geometric caps.
On the already realized prefix the two original input vectors
are exactly \(b kY\) and \(b k Y^2\), so their output ratios
are \(Y/2\) and \(Y^2/3+k\).
Four proper evaluations determine the actual retained polynomials
at these allowed degrees. They cannot be changed at a later row.

At a proposed next separated proper clock \(y\ne0\), let its
true difference be \(\delta=g(y)-ky\), and its actual normalized
self be \(\gamma\). The only discrepancy from the stated scalar
representatives is on the one literal self coordinate; their
differences are \(\delta,y\delta\). Subtracting the two true
scalar reads gives the original undivided equalities
\[
                  \gamma\delta=y\delta/2,\qquad
                  \gamma y\delta=y^2\delta/3 .
\]
They hold even if the proposed \(g(y)\) happens to vanish,
and no artificial self or masked donor is introduced.
For \(y\ne0\) a nonzero \(\delta\) gives incompatible values of
\(\gamma\). Hence every new proper receiver must have \(g(y)=ky\).
This proof propagates to every subsequent row, provided the same
true grade outputs continue.

In the symmetric degree-seven chart \(g(Y)=\kappa Y m(Y)\)
with \(m=J_7/(Y-1/2)\) monic of degree six and \(k=\kappa m(1/5)\).
There are at most six distinct proper roots of \(m(Y)-m(1/5)\).
Exactly,
\[
 m(Y)-m(1/5)=\frac{(Y-1/5)(Y-4/5)}{8125}
   \bigl(8125Y^4-16250Y^3+10075Y^2-1950Y+63\bigr).
\]
The four initial proper labels and the actual sixth row's
proper label \(x_6\) are five distinct roots. The sole possible
new proper receiver is \(1-x_6\), by exact symmetry and the
already isolated four distinct roots of the quartic.
In the fixed six geometry the actual scalar tail polynomial
\(m+\Theta e\) is **strictly nonzero** at \(1-x_6\), and it
is distinct from all five fixed scalar head labels, including
the first-forward anchor. Thus it is not an available
seventh scalar site. The dynamic lock also excludes completing
eleven proper distinct labels with a different scalar amplitude,
since \(m(Y)-m(1/5)\) has only six roots. An early nonlinear
true \(G\) input is needed to evade this argument. Repeats,
zero helpers, changed cofactor or global grade conditions are
outside this scoped theorem.

Requires Python 3, SymPy and python-flint, and the pinned
positive six with its original dependencies.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
