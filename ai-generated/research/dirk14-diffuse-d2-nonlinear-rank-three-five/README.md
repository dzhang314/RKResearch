# Five actual rank-three rows with a genuinely nonlinear early G

This is a positive **local five-row** certificate, with signed
test weights but no full scalar attachment. It escapes the
[linear-level lock](../dirk14-diffuse-d2-polynomial-g-seven-linear-level-cap/README.md):
the actual initial \(G\) heights are not proportional to their clocks.
No ordinary order, scalar rule, sixth row, or new width bound is asserted.

Use dimensionless reverse chronology
\[
                         0,\quad1,\quad2/3,\quad3/4,\quad4/3 .
\]
Let the true normalized \(D_2\) heights at the four proper sites be
\((1/6,a,b,d)\). On a proper row the scalar targets are
\(Y^{j+1}/(j+1)+g P_j(Y)\), where \(P_0=P_1=0\), \(P_2=1\).
With the literal third fixed by \(a\), fit the affine \(P_3\)
from the first two actual proper third defects divided by their
true nonzero heights. The first two proper actual \(G\) action ratios
specify an affine target \(H_0\). The actual fourth scalar row
through \(Y^3\) is uniquely determined, so its literal \(G\)
comparison is the first original equality, not a free coefficient.
Use its true fourth defect with the earlier two to fit \(P_4\)
of degree at most two. Similarly use the three earlier actual \(YG\)
ratios to specify its degree-at-most-two output target. The literal
fifth scalar row pays through \(Y^4\).
Its original \(G\) and \(YG\) comparisons give the other two equations.

The difference between the actual fifth \(YG\) residual and
\(4/3\) times its \(G\) residual is affine in \(d\):
the only potentially quadratic term is the true self tap times
the new input value, and the two input heights at self are in
ratio \(4/3\). The replay computes that exact affine equation,
checks its pivot in the selected field, and binds the selected
solution to the two original equations, not a surrogate resultant.
Use the exact cubic
\[
             1712421a^3-486972a^2+46764a-2128=0 .
\]
It is irreducible over the rationals. Select its simple real root
in \((.16410,.16413)\) by strict opposite signs and a positive
derivative enclosure. Define
\[
              b=\frac{190269}{93184}a^2+\frac{31671}{46592}a
                       +\frac{19}{416},\qquad
              d=\frac{4779}{637}a^2-\frac{381558}{92365}a
                       +\frac{165832}{356265}.
\]
All required denominators are checked by exact coprimality with
the cubic. The original fourth \(G\), fifth \(G\), and fifth
\(YG\) comparisons vanish by exact quotient arithmetic.
The real guards imply \(b>0,d<0\) and
\(a/(2/3)>.246\), genuinely different from the first height
ratio \(1/6\). This is a different actual input function,
not a collision or a renormalization of the linear-level head.

Use local signed weights \((1,-2,3,-4,5)\) only to bind the
literal raw lower triangle. The exact field replay verifies
all 25 original scalar comparisons and both entire actual
\(G,YG\) action vectors. The three actual clock pads
\(G,YG,Y^2G\) are independent by their live values on
distinct proper coordinates. The genuine earlier \(D_3,H\)
are in the two-dimensional first-pad span, and \(D_4\) has
the required quadratic numerator. No independently free fourth
early mark is inferred.

Requires Python 3, SymPy and python-flint. The two local modules
are self-contained; no other packet is imported.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
