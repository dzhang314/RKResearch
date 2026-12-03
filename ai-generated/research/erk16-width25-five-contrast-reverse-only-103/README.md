# Five contrasts with the physical origin: reverse-only exit in characteristic 103

Over any field of characteristic \(103\), a nonzero
degree-at-most-four reflected fit with four distinct
nonunit interior contrast labels and the original
origin in contrast is inconsistent with the three
original reverse stops and six global contrast moments.
There is **no forward-stop hypothesis**. This directly
closes the original single fifth advance with blind
rank four and fifteen distinct physical seed rows, in
characteristic 103, once the hypotheses of the
[physical leakage reduction](../erk16-width25-single-step-blind-rank-four-leakage/README.md)
are imposed. There is no claim in characteristic zero,
other paid characteristics, or outside that scoped
rank/physical chart.

## 1. Original scalar system

Use reflected orientation \(Y=1-c\). The original
five distinct physical contrast labels include the
origin's label one; the other four avoid zero and
one. Let \(a,b\) be the last and the latest different
label in original chronology. They are distinct
nonzero values among the four other labels. Write
\(Q\ne0\) for the same actual fit as in the physical
proof. The true grade-eight reverse port of the
[original fourth-mask proof](../erk16-paid-reflected-rank-two-fourth-mask/README.md)
pays
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=0,\qquad I_{0,b}(Y(Y-a)Q)=0 .
\]
The last test masks the later contrast at clock \(a\).
Let \(Z_4\) be the monic quartic of the four other
numerical contrast labels. The original contrast
moment multipliers \((1-Y)Z_4(Y)Y^j\), \(0\le j\le5\),
annihilate the original contrast pointwise and have
degree at most ten. Their separate genuine costs
are \(4+10+2=16\) and \(3+10+3=16\). They yield
\[
                     I_{0,1}(Y(1-Y)QZ_4Y^j)=0 .
\]

Normalize by \(\widehat Q(X)=Q(aX)\) and \(r=b/a\).
Thus \(a\ne0\), \(r\notin\{0,1\}\), and the two
unmasked local tests are at one. Their kernel has
basis
\[
 H_2=X^2-\tfrac65X+\tfrac3{10},\qquad
 H_3=X^3-\tfrac65X+\tfrac25,\qquad
 H_4=X^4-\tfrac87X+\tfrac37 .
\]
Each masked primitive \(I_{0,r}(X(X-1)H_j)\)
has the common factor \(r^2(r-1)^2\). Its quotient
row is
\[
 T_2=\tfrac r5-\tfrac3{20},\quad
 T_3=\tfrac{r^2}6+\tfrac{2r}{15}-\tfrac15,\quad
 T_4=\tfrac{r^3}7+\tfrac{5r^2}{42}+\tfrac{2r}{21}-\tfrac3{14}.
\]
These are identities over the paid localization;
the exact replay verifies them before reduction.
Also \(T_2,T_3\) have no common root:
\(T_2\) has sole root \(3/4\), where \(T_3=-1/160\).
At least one of these two pivots is nonzero.

## 2. Both projective pivots and the modular projection

For a nonzero pivot \(T_p\) parameterize the two
free coefficients by the homogeneous pair \((s,t)\),
multiplying them by \(T_p\) and using the third
local row to fill the missing coefficient. The pair
is nonzero for a genuine \(Q\). Convert from
\(\widehat Q\) to a nonzero scalar multiple of the
original \(Q\) by multiplying its coefficient of
\(X^k\) by \(a^{4-k}\). No power of \(a\) is lost on
the allowed chart.

Put \(Z_2=Z_4/((Y-a)(Y-ar))\). The six global moments
are a \(6\)-by-\(3\) Hankel system with a nonzero
coefficient vector of \(Z_2\). Hence all twenty
three-row minors vanish. The minors are binary
cubics in \((s,t)\). Use their weighted sums with
weights \((i+1)^j\) for \(j=2,3,5,7,11\), in the
lexicographic row-set order, and take the four
degree-three homogeneous resultants against the
first sum. The generic degree of each affine cubic
is three; the resulting symbolic polynomial
therefore evaluates to the **fixed** cubic
Sylvester determinant also at specializations
with leading loss. In particular the common
projective point with \(s=0\) is covered.

At either pivot the exact common polynomial factor
of these four bivariate resultants over
\(\mathbb F_{103}\) is \(a^9 T_p(r)^9\) up to a
nonzero constant. The replay verifies the factor
and divides it; this is legitimate only at the
original nonzero \(a\) and on the selected chart
\(T_p(r)\ne0\). After division all four polynomials
have bidegree \((90,45)\). Form the two \(r\)-resultants
of the first against the second and third. Both
have degree 6723 and their monic gcd is
\[
                                      a^{1377}.
\]
Any common finite \(r\) makes the fixed Sylvester
determinants zero even when their specialized
leading coefficients drop. The only possible
first coordinate is therefore zero, contrary to
the actual last contrast having \(a\ne0\). This is
a necessary-resultant argument valid over every
extension of the prime field, without assuming
that any abscissa is in \(\mathbb F_{103}\).

This directly excludes the two hitherto leaking
blind-rank-four cells \(f_7=7\) and \(f_7=8\) in
the cited physical chart: that proof has already
earned the original origin in contrast, and the
present calculation only reads the reversed
contrast, so any forward blind leakage is
irrelevant. A lift to characteristic zero would
need further exact arithmetic or specialization
control for the parameter and pivot boundaries;
no such lift is assumed here.

Run with Python and python-flint:

    python3 replay.py
