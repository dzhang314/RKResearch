# Dyadic anchor restrictions for the moving origin-root chart

Consider only the regular [moving origin-root construction](../erk10-fifteen-moving-outer/README.md)
with reverse ordinates \((0,a,b,c,c,d,e,f,g,h,R)\), \(c\ne0\).
If its required outer cubic splits in \(\mathbb Q_2\), then
\[
 v_2(c)\le1.
\]
If \(c\) is \(2\)-integral, there are two sharpened conditions:
- For \(v_2(c)=0\), \(f\equiv3\bmod4\), and the three outer
  ordinates \(g,h,R\) are all \(2\)-integral, with two even and one odd.
- For \(v_2(c)=1\), \(f\equiv c/2\bmod4\), in particular \(f\) is a
  \(2\)-adic unit.

These are uniform necessities also for rational solutions, not an
exclusion over \(\mathbb Q\) when \(c\) has smaller valuation.
They are not claims about other fifteen-stage architectures.

## Integral-root and repeated-root rules

The cubic moments give a signed maximal-minor vector \(\mathbf m(c,f)\).
In each box below, after the stated clearing, the actual primitive
reduction on the outer variable \(Y\) is read from this vector.
Its nonzero reduction verifies that the three moment rows have rank
three in this box; no separate rank assumption is needed at these
rejecting leaves. A nonzero homogeneous cubic over \(\mathbb Q_2\)
which splits into linear factors has the corresponding factorization
modulo \(2\) after dividing each factor and the product by the common
power of \(2\). The points \(0,1,\infty\) and their multiplicities
then count the true roots in the indicated residue balls.

In particular, a cubic with all three roots integral must
reduce to degree three after primitive normalization. If all
the roots lie in the odd class, substitute \(Y=1+2T\). All three
\(T\) roots are integral, so the same degree-three test applies.
For three poles use \(\widetilde U(T)=(2T)^3U(1/(2T))\); again
all three roots in \(T\) are integral. No simple-root assumption
is made at a repeated cluster.

The prior [two-adic square gate](../erk10-fifteen-origin-two-adic/README.md)
applies with each of \(g,h,R\) in place of \(R\), since it uses
only that the indicated value is a root of the same signed-minor
cubic. It excludes \(v_2(c)=2\) and \(v_2(c)\ge4\).
If \(v_2(c)=3\), it excludes a pole for **any** of the three
outer roots. No assignment of the terminal role changes this
consequence.

## Closing the whole valuation-three slice

Take \(c=8+16t\). If \(f\) is polar, odd, \(2\bmod4\), or
\(0\bmod8\), the normalized cubic reduction is the constant \(1\).
For the polar case use \(1/f=2u\), which reverses the homogeneous
quadratic dependence of the minors on \(f\). Thus only
\(f\equiv4\bmod8\) needs an additional check.

For this last case the table gives the four coefficient bits
of the normalized cubic, as the integer
\(\sum_{j=0}^3 2^j[m_j\bmod2]\):
\[
 \begin{array}{c|rrrr}
 c\bmod64 \backslash f\bmod32 &4&12&20&28\\\hline
 8   &1&14&1&15\\
 24  &15&1&14&1\\
 40  &1&15&1&14\\
 56  &14&1&15&1
 \end{array}
\]
Mask \(1\) has insufficient degree for three integral roots.
Mask \(14\) gives \(Y(Y^2+Y+1)\), not a split cubic over
\(\mathbb F_2\). Mask \(15\) is \((Y+1)^3\). In those four boxes
the primitive reductions after \(Y=1+2T\) have degree zero
or one, again failing the necessary degree-three test.
This is a finite covering of the whole valuation-three slice,
not a bounded search over rational \(c,f\).

## Odd and valuation-one anchors

For every odd \(c\), the earlier discriminant \(\Delta/c^2\)
in its reciprocal root chart, after normalization by \(16\),
has pointwise residue \(3\bmod8\): its nonconstant residue terms are
\(4(t^2+t+v^6+v^3)\) for \(c=1+2t,1/R=2v\).
Since this is a nonsquare unit, all three outer roots must be
integral. The normalized cubic for even \(f\) has degree zero,
and for polar \(f\) it has degree one. For \(f=1\bmod4\) it
is an irreducible cubic; for \(f=3\bmod4\) it is \(Y^2(Y+1)\).
This proves the asserted parity profile for odd \(c\).

For \(c=2+4t\), an even \(f\) gives constant reduction \(1\),
so a split would have three polar roots. Reversing the cubic
and scaling \(Y=1/(2T)\) again gives degree zero. For polar
\(f\) write \(1/f=2u\). If \(t,u\) have opposite parity the
reduction has an irreducible quadratic; if they have the same
parity it is \((Y+1)^3\). The transformation \(Y=1+2T\) either
gives constant reduction or, on the four remaining lifted boxes,
degree one. Specifically the last box pairs \((c,1/f)\) modulo
\((16,8)\) are \((2,4),(10,0),(6,6),(14,2)\).
Finally for odd \(f\) with \(f\not\equiv c/2\bmod4\), in the
two boxes \((c\bmod8,f\bmod4)=(2,3),(6,1)\), the three roots
would all be polar and the reciprocal scaling has degree zero.
Thus \(f\equiv c/2\bmod4\) is necessary.

## Replay and native scope

From this directory:

    python3 -B replay.py ../erk10-fifteen-moving-outer | diff -u exact.txt -
    python3 -B val-one.py ../erk10-fifteen-moving-outer | diff -u val-one-exact.txt -

The two scripts generate the two Lean files with their optional emit
arguments. Their native checks verify the coefficientwise divisibility
and pointwise parity masks of the actual shifted minors, rather than
checking only specialized rational anchor samples. They also verify
the odd-anchor normalized discriminant residue. The splitting and
root-cluster arguments above are mathematical, not a native Lean theorem over
\(\mathbb Q_2\).
