# Two independently moving early clocks through five shared-copy rows

This is a genuine causal head for the
[literal old-copy overlap construction](../dirk14-eight-old-literal-copy-overlap-seven/README.md).
It leaves the first two rows at \(Y=0,1\), moves the
third and fourth clocks \(r,u\) independently, and
has a rational exact fifth clock with zero diagonal.
It supplies five physical rows and 45 original low reads,
not a continued ninth, scalar attachment, or full tableau.

Keep the actual local mark \(g=1/6\) at \(Y=1\),
\(g=0\) elsewhere. The two ordinary proper rows \(r,u\)
are defined by their original scalar cardinal rules
through \(Y^2,Y^3\), respectively, with the actual
marked primitive \(h=a_{i,1}/6\).
At \(r\) the cubic defect divided by \(h\) gives
\(\lambda=3(r-1)(r-2)\).
The true degree-four scalar and \(h\) marks at \(r,u\)
determine the affine \(P,Q\) on their moved values.

For the fifth candidate \(z\) use the no-self row
on the four actual cards \(L_i\) of \(0,1,r,u\):
\[
                    a_i=JL_i(z)+\lambda h[L_i]_3,
      \qquad h=\frac{JL_1(z)}{6-\lambda[L_1]_3}.
\]
This ensures the original scalar reads through degree
three and \(A g=h\). After dividing the actual residuals
for degree-four scalar and \(A h-Qh\) by the ordinary
contact hull \(z(z-r)(z-u)\), the two remainders both
have degree two, with the exact same monic factor
\[
                     z\left(z+\frac{ru(r+u)}{r^2-4ru+u^2}\right)
\]
over \(\mathbb Q(r,u)\).
The shared marked label \(1\) is not counted as a
root of the ordinary expressions. Choosing
\[
                         z=-\frac{ru(r+u)}{r^2-4ru+u^2}
\]
therefore pays both **original** fifth equations at
once, not just their projection. At \((r,u)=(3/2,2)\)
it is exactly \(42/23\).

The replay checks all 45 original scalar and marked low
reads exactly in the rational-function field. The remaining
\(Y^5\) and \(Yh\) low ratios can be interpolated on the three
live ordinary contacts, leaving one free cubic coefficient
in each for the later fit. All five rows are strictly causal
in the sense of available physical taps; a self tap is
permitted elsewhere, but the fifth one is exactly zero.
On the independent closed real box
\[
         r\in[1.499,1.501],\qquad u\in[1.999,2.001]
\]
outward arithmetic checks all three live diffuse heights and all signed
rational divisors and proves every pairwise clock gap
strictly greater than 0.1. The exact calculations do
not infer any equalities from these parameter boxes.

The later moving sixth/seventh verified on the fixed
\(r,u\) slice is a separate scope. This packet does
not assert the generic later common-factor identity
or pay any scalar-rule condition.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the small polynomial library in the paid-high
reverse packet. All real guard divisions are checked.
