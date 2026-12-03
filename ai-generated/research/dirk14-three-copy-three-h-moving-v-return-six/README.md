# A moving weighted six-row ingress with three H labels

The actual quadratic defect \(G=D_2\) has only one numerical
support, at clock \(1\). Here the shifted defect
\(H=AG-G/2\) has **three** proper numerical supports and
a genuinely split pair at its last one. This is different
from the [two-H-label moving ingress](../dirk14-three-copy-two-h-moving-unmarked-five/README.md),
where \(A(YH)\) is an extra independent direction off \(H\).
The present four-column dual model is
\(\mathbb RG+HP_2\); \(A(YH)\) is measured inside it.
These are six exact weighted reverse rows, not a scalar
attachment, a full order-14 tableau, or an upper bound.

Under the [original reverse rank theorem](../dirk14-three-copy-arbitrary-multiplicity-rank/README.md),
clock pads of three nonzero distinct \(H\) supports give
\(W_{11}=\mathbb RG\), \(W_{10}=\mathbb RG+\mathbb RH\),
\(W_9=\mathbb RG+HP_1\) and \(W_8=\mathbb RG+HP_2\)
if \(G\) is supported at \(1\) and \(H\) is off \(1\).
These dimensions are realized on the original local rows
for their relevant columns. The construction verifies the
resulting necessary scalar and marked comparisons directly.

## Physical matrix and guards

Take either real root of \(t^2-3t+1=0\); the two roots
are isolated in \((19/50,39/100)\), \((261/100,263/100)\).
Use
\[
 z=tr,\qquad v=(1+t)r,\qquad
 X=(0,1,r,z,v,v),\qquad
 w=(1,1,1,1,1,-1/4).
\]
The full moving domain is \(r\ne0\) and
\(r,z,v\ne1\). All other distinct-site differences
are nonzero multiples of \(r\) with known field constants,
and \(2t-1,t-2,2t-3\) are nonzero at both embeddings.
The literal physical reverse operator is
\(A=\operatorname{diag}(w)\widehat A\operatorname{diag}(w)^{-1}\);
the six nonzero weights here permit this local representation.

The first two rows of \(\widehat A\) are the zero origin
and trapezoid \((1/2,1/2)\). The row at \(r\) is the
integrated-cardinal rule on \(0,1,r\) through degree two.
At \(z\), use the degree-three cardinal solve with scalar
targets \(z,z^2/2,z^3/3,z^4/4+h_z\ell_3\), where
\[
 h_r=\frac{r^3}{36(r-1)},\quad
 h_z=\frac{z^3(2r-z)}{36(1-r)(r-2z)},\quad
 \ell_3=3(r-1)(r-2).
\]
These are the actual exterior heights \(H_i/w_i\);
the scalar pivot for \(z\) uses \(r-2z\ne0\).
The coefficient \(\ell_4(Y)\) in \(D_4\) and the affine
\(m_0(Y)\) in \(AH\) are determined by these two actual
exterior rows with nonzero \(H\).

At the first \(v\), solve scalar totals on \(0,1,r,z,v\)
through degree four with height \(h\) and targets
\(v^{j+1}/(j+1)+h\ell_j(v)\), where \(\ell_j=0\) for
\(j\le2\). This is a genuine original \(AG\) pole:
the \(1\)-cardinal primitive is zero and its \(h\)
coefficient is exactly \(6\). Thus the required
\(1\) coefficient \(6h\) holds undivided for any \(h\).
Its actual \(AH\) residual then gives an independent
nonzero square,
\[
 -\frac{3(r-1)(2t-3)}{5r^2}(h-h_v)^2,\qquad
                 h_v=\frac{5r^3(t-1)}{36(r-1)}\ne0 .
\]
This fixes the actual first \(v\) row without choosing a
canceled rational limit.

The sixth row returns immediately to \(v\), with different
height \(2h_v\). Its literal deweighted coefficients are
\[
 \left(
 -\frac{r(20rt-20r-23t+37)}{12},\
 \frac{5r^3(t-1)}{3(r-1)},\
 -\frac{5r(5rt-3r-t-1)}{12(r-1)},\
 -\frac{5r(t-11)}{12},\
 -\frac{r(t+1)}{12},\
 0
 \right).
\]
The entry into the first \(v\) is nonzero and the actual
self is zero. Its \(v\)-tap split is the one required by
\(AH\), with live height-difference pivot \(2h_v-h_v\);
the subsequent \(A(YH)\) and fifth scalar comparisons
are verified rather than used as surrogate definitions.

## Actual actions and pool

The literal raw matrix gives exactly
\[
       G/w=(0,1/6,0,0,0,0),\qquad
       H/w=(0,0,h_r,h_z,h_v,2h_v).
\]
All 60 original physical row comparisons are checked:
\(D_j=k_j G+H\ell_j(Y)\) for \(0\le j\le5\),
\(AG=A(YG)=G/2+H\),
\(AH=H m_0(Y)\), and \(A(YH)=H m_1(Y)\).
Here \(k=(0,0,1,3/2,9/5,2)\);
\(\ell_3\) is constant, \(\ell_4,m_0\) affine, and
\(\ell_5,m_1\) quadratic or lower. All coefficients are
calibrated on physical antecedent rows and rechecked
on the sixth.

The two individual \(v\) weights are \(1,-1/4\), their
scalar pool is \(3/4\), and their **actual** \(H\) pool is
\(h_v/2\ne0\). The replay also verifies the full six-row
minor of \([wP_4,H]\) and the rank-four minor of
\([G,H,YH,Y^2H]\). The nonzero \(G\) pool at \(1\) is
still unmatched. No seventh row or global weight moments
are earned here.

## Exact replay

The code is self-contained over the quadratic field with
free \(r\). The only specialized denominators in the
physical construction are distinct-site differences,
the displayed live early pivot, the nonzero marked
heights, the marked split at \(v\), and the six fixed
nonzero individual weights.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
