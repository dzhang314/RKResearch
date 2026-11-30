# Twenty-stage order-fourteen RK by exact weighted repeat compression

This is an exact twenty-stage **general implicit** real-algebraic
Runge–Kutta tableau of order fourteen. It is **not DIRK**, and
does not improve a real DIRK bound. It is a literal compression
of the existing
[certified 21-stage DIRK](../dirk14-twenty-one-restored/README.md).
There is exactly one offending upper-triangular entry for either
physical choice of the merged position, and a nonzero two-cycle
prevents repairing it by permutation.

## Exact rooted averaging

Let \(A,b,c\) be the certified original tableau, \(X=1-c\),
and let \(i,j\) be its repeated physical stages (zero-based
17 and 19). The equal signed weights there are nonzero.
Let \(S:\mathbb R^{20}\to\mathbb R^{21}\) copy the
merged component into both old slots, and let
\(P:\mathbb R^{21}\to\mathbb R^{20}\) weighted-average
the two old components with weights \(b_i,b_j\).
Thus \(PS=1\), \(b^\top=b_*^\top P\), and \(P,S\)
commute with the old/new reflected clocks in the relevant
domain. Define
\[
                        A_*=PAS,\quad b_*^\top=b^\top S .
\]
This is a concrete literal algebraic operation; in
particular \(A_*1=P c\) and its scalar quadrature is
unchanged at every degree.

The original weight-localized repeated marker \(G=wg\)
is nonzero on just the two copies, with opposite values.
The true graded order proof gives \(G\in W_{11}\).
Both stages sample the same decoder value, so this
annihilation is equality of their **physical original
stage profiles** on every tree through size eleven.
Consequently the two primitive child values agree for
each incoming child of size at most ten (its unary root
has size at most eleven). Through root size fourteen at
most one child can have unequal primitive values.
At such a root the operation of weighted averaging
therefore commutes with the actual product of child
primitives, including all branching cases.

Choose a nonzero \(q\) spanning \(\ker P\), supported
on the pair, and write \(1-SP=q\alpha^\top\).
On all true original profiles through size eleven
\(\alpha^\top v=0\). With \(r=P A q\),
a new source in the compressed rooted recursion
has the form \(-r\,\alpha^\top v_{\rm child}\),
since \(A_* Pv-P Av=-r\alpha^\top v\).
The earliest such child has size twelve.
Thus changes from the averaged original profiles first
occur at root size thirteen. At size fourteen there
is at most one affected child, and the only possible
extra operations are a unary \(A_*\) or one clock
multiplication (one leaf sibling).

The original **true all-input** reversed reads for
degrees zero and one are
\[
                    b^\top A=b^\top X,\qquad
                    b^\top X A=b^\top X^2/2.
\]
These are the folded integration-by-parts identities
with \(D_0=D_1=0\), using the literal old copies and
the actual restoration preserving the reads. Hence
\(b_*^\top r=b^\top Xq=0\),
\(b_*^\top X_*r=b^\top X^2q/2=0\), and
\(b_*^\top A_*r=b_*^\top X_*r=0\).
The last equality uses \(PS=1\) and the first raw
reversed read transferred to \(A_*\).
Every affected weighted root through fourteen is therefore
unchanged. This proves ordinary order by exact equality,
not by the interval enclosure replay.
The normalized order-fifteen bush is unchanged and
strictly positive, so the order is exactly fourteen.

## Why neither chronology is diagonally implicit

The repeat is at normalized reverse label \(Y=1\);
between its two physical rows there is exactly one row,
at \(Y=r_0=7/5\). In the original normalized reverse
matrix the actual \(Y,Y^2\) reads give
\[
 \widehat A_{2,1}=\frac{r_0^3}{6(r_0-1)}=\frac{343}{300},
 \qquad
 \widehat A_{3,2}=-\frac{1}{3r_0(r_0-1)}=-\frac{25}{42}.
\]
In the first equation the middle row has zero local
quadratic defect. In the second, the two repeated
columns share \(Y=1\), and the later reverse row
has local quadratic defect \(-1/6\), so subtracting
the \(Y\) read from the \(Y^2\) read isolates the
middle tap. Both taps are guarded and nonzero.
The original scale and signed weight ratios are live;
the restoration modifies only the earliest forward
new column and neither of these entries.

In forward chronology, putting the merged stage at the
earlier copy makes the averaged row read the intervening
row (half its original nonzero late-copy tap). Putting
it at the later copy makes the intervening row read the
merged future slot (its earlier-copy tap). In either case
the other direction is also nonzero. All other entries above
the diagonal are zero by original causality and the absence
of other intervening rows. Thus no ordering of these
literal compressed rows removes the cycle.

## Replay

With SymPy and python-flint installed, run from this directory:

    python3 -B replay.py --all-trees

The code reconstructs the guarded real algebraic original,
checks the physical coefficients and signed weights,
then independently encloses all 53,272 rooted conditions
on the merged tableau. (The two merge chronologies differ
only by swapping the two coupled rows/columns.)
