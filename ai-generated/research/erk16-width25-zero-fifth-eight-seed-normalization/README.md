# Eight seed labels in the zero fifth fit: a simultaneous output normalization

Consider an original strictly explicit 25-stage tableau
of ordinary order sixteen over a field with \(16!\ne0\).
Assume the original ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\)
in rooted grade (size minus one), the actual fifth fit
has rank zero, and the reflected quadratic seed has
exactly eight numerical labels. There is an invertible
original lower-triangular equal-clock change producing
another strictly explicit tableau of the same ordinary
order, with the same pure/full ranks through \(F_8,E_8\)
and the same physical seed support, but **only one
output-bearing row per seed label**. The terminal and
numerical output pools stay unchanged. Every output-bearing
row of this normalized tableau has zero \(F_8\) pure
read, hence genuine monomial stage order eight at
those rows. Over the reals the nine retained output
weights are the positive nine-node Lobatto masses.
This is a scoped normalization, not an exclusion
of this tableau or of the other seed counts.

## 1. Why the original seed pairs have a genuine variance

Write \(c=A\mathbf1,\ y=1-c\), \(B=\operatorname{diag}(c)\)
and \(d=2A^{\mathsf T}(yb)-y^2b\) in original coordinates.
The [realized zero-fit structure, Section 1](../erk16-width25-single-step-zero-fit-seven-seeds/README.md)
gives the original rank-eight blind carrier \(\mathcal H\)
of literal axes with each \(b_i=0\), and
\[
                   F_8=\mathcal H+\operatorname{span}(w,Bw),
                                  \qquad w\in F_7 .
\]
The actual seed read of \(F_7\) is the single \(w\)-line.
The same proof and the
[full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
give the full graded annihilator, the first reflected
seed zero \(A^{\mathsf T}b=yb\), and the original live
terminal with \(y_t=0\), \(d_t=0\). In particular
\(w_t=0\), and \(F_6\subseteq\mathcal H\).

The eight signed seed pools of \(d\) vanish by the
paid degree-seven Lagrange test (the seed kills all
scalar powers through degree thirteen). Thus there
are at least sixteen physical seed rows, and
\(16+8+1=25\) with the terminal. Equality gives
exactly two seed rows at each label, and the origin
is one of those rows. Only these seed rows contribute
to nonzero \(yb\)-pools; there must be at least eight
numerical nonzero such pools by the \(Y\)-weighted
Cauchy test. Thus all eight seed labels are nonzero
reflected values and each has nonzero pooled \(b\).
One seed label is \(1\), the original origin.
The degree-eight hull of the \(yb\)-pools is
\((Y-1)J_7(Y)\), for the monic weight-\(Y(1-Y)\)
Jacobi polynomial, by the ordinary paid moments
after removing that endpoint. The terminal adds
\(y=0\), giving nine distinct output labels.

On the eight physical signed fibre rows
\(\Theta_\alpha(v)=\sum_{y_i=\alpha}d_i v_i\),
the image of \(E_8\) has rank two: the only
annihilating combinations are the degree-at-most-five
polynomial combinations in the exact annihilator
\(dK[Y]_{\le5}(y)\), out of eight independent physical
fibre rows. This trace kills scalar columns and
\(\mathcal H\); it maps \(Bw\) to
\((1-\alpha)\Theta_\alpha(w)\).
Thus \(\Theta(w)\ne0\). The true \(F_7\) grade
gives its moments \(0,\ldots,6\) zero, since
\(dY^k\) tested against \(w\) costs \(7+k+3\le16\).
The eight-node Vandermonde kernel is one
line with all coordinates nonzero (the Lagrange
leading-coefficient weights). Therefore the
two original values of \(w\) at **each**
seed label are different, as the two actual
\(d\)-entries in the fibre are opposite and nonzero.

The ordinary \(b(wY^k)\) moments vanish for
\(0\le k\le7\). Blind \(b\)'s are zero and the
terminal \(w\)-read is zero. On the eight distinct
seed labels Vandermonde therefore says
\[
               b_i w_i+b_j w_j=0
\]
for each physical seed pair \(i<j\).
Write \(b_i+b_j=\mathcal B\ne0\) for this
pair's actual signed mass. None of these
statements merges a physical row or assumes
positivity of an original individual weight.

## 2. Disjoint lower shears and the paid correction

On a pair with \(b_j\ne0\), take the lower
shear \(S\) whose only nonidentity row is
\(\alpha e_i^T+(1-\alpha)e_j^T\) at \(j\),
with \(\alpha=b_i/\mathcal B\).
It is invertible since \(1-\alpha=b_j/\mathcal B\).
On a pair with \(b_j=0\), make no change.
Use the product of these disjoint shears
and put \(A'=SAS^{-1}\), \(b'=S^{-\mathsf T}b\).
It is still strictly lower triangular,
\(S\mathbf1=\mathbf1\), and \(S\) fixes \(c\)
and commutes with \(B\). In a changed pair,
\(b'_i=0,\ b'_j=\mathcal B\) and the \(Sw\)-read
at \(j\) is zero by the exact weighted-mean
equation. In a skipped pair \(b_i=\mathcal B\)
and the original \(w_i=0\).
Thus every pair has the desired output support.
The terminal and original blind coordinates
are unchanged. The new seed is \(S^{-\mathsf T}d\)
by the exact clock commutation, so its two
opposite nonzero entries in each physical pair
stay opposite and nonzero.

It remains to justify order; a general
similarity need not do so. Transport the
new stage vectors back by \(S^{-1}\), so
unary extension still acts by the **old** \(A\).
At a changed pair, the exact transported
pointwise product is the original product
plus
\[
                    -\alpha(u_i-u_j)(v_i-v_j)e_j .
\]
For the disjoint pairs these corrections simply
add. All true elementary vectors through
grade six have equal reads in each pair:
their scalar parts have equal clocks, and
their pure parts are in \(F_6\subset\mathcal H\).
Thus the first possible product correction
has grade fourteen. Through grade thirteen,
every transported tree vector is exactly
unchanged.

Up to grade fifteen, each local correction
uses an unchanged grade-seven/grade-seven
pair of inputs, or unchanged grade-seven/
grade-eight inputs. This is because an input
of grade at least fourteen would require
another input of grade at least seven to
produce a new nonzero pair correction.
The scalar parts have zero read difference.
For grade seven the difference is a scalar
multiple of the original \(\Delta w=w_i-w_j\)
uniformly across the pairs. For grade eight
it is \((s_0+s_1c_i)\Delta w\) by the two
actual columns \(w,Bw\).
Consequently local corrections are linear
combinations of a single vector \(e\) and
\(Be\), where \(e\) has the entry
\(-\alpha(\Delta w)^2\) at each changed
later site and zero elsewhere. Propagating
a grade-fourteen correction through at most
one further grade uses only \(A\), multiplication
by \(c\), or the identity; larger contexts
are not needed. This exhausts the orders
through grade fifteen before testing output.

On a changed pair,
\[
     b_j\,\alpha(\Delta w)^2
       =\frac{b_i b_j}{\mathcal B}(\Delta w)^2
       =b_i w_i^2+b_j w_j^2 .
\]
The last equality is the signed variance
identity with zero weighted mean; it also
holds with zero on the right in skipped
pairs. Thus \(b^Te=0\) and \(b^TBe=0\)
by the genuine \(b(w^2)=b(cw^2)=0\)
moments, of grades fourteen and fifteen.
Also \(b^TAe=(yb)^Te=0\) by the literal
first reflected seed zero. Every transported
correction therefore has zero output.
The new tableau has the same ordinary
rooted order sixteen, and the actual
spaces through grade thirteen transport
exactly, in particular \(F_8,E_8\).
Its \(F_8\) is spanned by the unchanged
blind axes and \(Sw,B Sw\); all of them
vanish at the retained output positions.
This proves the asserted monomial stage
order by the usual paid primitive defects.

Over the reals the scalar quadrature
at the nine Lobatto nodes gives positive
pooled weights. For an internal node use
\(X(1-X)\) times the square of the hull
of the other six internal nodes, of degree
fourteen. For an endpoint use the factor
killing the other endpoint times the
squared internal hull, of degree fifteen.
Each integral is positive and isolates
its own node. Since these signed pools
are now the individual output weights,
the stated positivity follows without
any sign restriction on the original shears.

Run the standalone exact product and
variance identities with Python and
python-flint:

    python3 replay.py
