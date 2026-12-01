# Positive seven-interior cubic carrier veto from four true rough coordinates

This excludes real ordinary order twelve in a guarded splice, not every
20-stage tableau. It applies to the regular
[horizon-free five-old-row chart](../erk12-twenty-r5-collinear-old-ingress)
when its actual cubic carrier is nonzero. No quartic collinearity or
grade-five mixed-ratio hypothesis is needed.

## Actual inputs and source identity

Use a dense-five forward decoder with actual evaluation at origin
and endpoint, and its literal primitive at the endpoint. For the
genuine size-six source space \(H\), assume
\[
 H\subset B_5=X(X-1)\mathbb R[X]_{\le3},\qquad \dim H\ge3.
\]
The actual size-six and nonunary size-seven sources with children
at most five span \(B_6=X(X-1)\mathbb R[X]_{\le4}\).
Adjoining the actual size-eight bush gives
\(B_7=X(X-1)\mathbb R[X]_{\le5}\).
The independent exact replay checks both spans and \(\dim H=4\)
for the pinned literal Owren–Zennaro prefix.

On the strict reverse side use five distinct old rows, one at
origin and four with nonzero actual quadratic defect
\(d=LC\mathbf1-(C\mathbf1)^2/2\). Here \(C\) is multiplication by
the reverse clock \(Y\). The old quadratic decoder \(D_R\) evaluates
at origin, reproduces \(1,Y,Y^2\), and its kernel is
\(\langle d,Cd\rangle\). It is honest through length two and kills
all nominal-zero cubic combinations, so a cubic word's old deficit
is its cubic nominal coefficient times
\(\sigma=Y^3-D_R(C^3\mathbf1)\).
These are true old frame hypotheses, not conditions on nominal old
clocks alone.

Use the original calibrated signed-copy splice with strict causal
scalar taps \(\Gamma\), scalar origin zero, and seven distinct scalar
interiors \(0<y_i<1\) in any physical order, with positive masses
\(\lambda_i\). Quadrature including the origin is exact through degree
eleven. Put \(x_i=1-y_i\), \(Q(Y)=\prod_i(Y-y_i)\), and
\[
 R_i=\bigl(\lambda_i y_i(1-y_i)Q'(y_i)\bigr)^{-1},\qquad
 M=\sum_i\lambda_i x_i R_i.
\]
No value \(R(0)\) is invented. Write \(I_t f=\int_0^t f\), and set
\[
 K_h(i)=\sum_j\lambda_j h(x_j)\Gamma_{ji}-\lambda_iI_{x_i}h,
 \qquad \mathcal E_h(f)=\sum_iK_h(i)f(y_i).
\]
For \(f(0)=0\), exact Fubini gives
\(\mathcal E_h(f)=\sum_i\lambda_i h(x_i)((\Gamma f)_i-I_{y_i}f)\)
in the degree ranges below.

For a genuine word \(W\) with nominal polynomial \(w\), put
\(\Delta_W=w-D_RW_{\rm old}\) and
\(\epsilon_W=W_{\rm scalar}-w\). The
[original one-large-child expansion](../erk12-twenty-one-real/README.md#exact-order-proof-and-the-coupled-conditions)
gives its source contribution
\[
 \mathcal R_h(W)=\mathcal E_h(\Delta_W)+\sum_iK_h(i)\epsilon_W(i).
\]
Indeed the scalar next primitive is
\(Iw-I\Delta_W+\Gamma(\Delta_W+\epsilon_W)\), the normalized
opposite old donors cancel, and the nominal terms cancel by Fubini.
For a source of size \(m\) and a word of length \(j\),
\(\deg h\le m-1\), \(j\le11-m\), and the extra primitive costs one
degree, so every relevant product has degree at most eleven.
The first source size is six, so two erroneous children do not
occur through twelve. The expansion is linear in the genuine
source and the actual word.

Cubic scalar word values are honest. Apply the pure cubic clock
test to each size-six and nonunary size-seven source listed above,
and to the size-eight bush. There is no intervening larger source
in these tests. This gives \(\mathcal E_h(\sigma)=0\) on \(B_7\).
By interpolation on seven distinct nodes the one-dimensional
annihilator of the evaluated polynomials of degree at most five
has coordinates \(1/Q'(y_i)\). Hence
\[
     (\Gamma\sigma)_i-I_{y_i}\sigma=kR_i .
\]
The true defect at origin is zero. This packet assumes **\(k\ne0\)**;
no assumption on the first interior value \(\sigma(y_1)\) is needed.

## Five polynomial moments forced by original trees

Take any literal size-six tree \(\tau\) and denote extra leaf children
by \(\ell^j\). The trees \([\tau,\ell^j]\), \(j=3,4,5\), test
the pure clock powers \(X^j\); each old deficit differs from \(X^j\)
by a quadratic in \(Y=1-X\) and vanishes at origin.

For \(j=2,3\) use the nominal-zero, scalar-value-zero word
\[
 C^j d=(1-X)^j\bigl(L(1-X)-(1-X)^2/2\bigr).
\]
Its actual scalar value vanishes already by scalar quadratic honesty.
Expand in powers of \(X\). Each \(X^b L X^a\), with \(b\le j,a\le1\),
is the literal tree \([[\tau,\ell^b],\ell^a]\) of size
\(8+b+a\le12\). Its only additional large source is
\([\tau,\ell^b]\), whose remaining word \(X^a\) is auto-paid.
The pure clock terms correspond to \([\tau,\ell^{b+a}]\) of size
\(7+b+a\le12\), with \(a\le2\), and have no intervening source.
Thus these true combinations give
\(\mathcal E_h(D_R C^j d)=0\) on \(H\).
The four original vectors \(d,Cd,C^2d,C^3d\) are independent by the
Vandermonde on the four nonzero defect coordinates. As the decoder
kills precisely the first two, their last two images span the
quadratics vanishing at origin. The three higher pure clock tests then
give
\[
              \mathcal E_h(Y^j)=0\quad(h\in H,\ 1\le j\le5).
\]
In particular this does not use the extra quartic collinearity
equation of the horizon-free sample.

## Two original paired contexts give a positive Gram system

Use \([[\tau],\ell^3]\) (size eleven) and
\([[\tau,\ell],\ell^3]\) (size twelve). Their size-six source words
are \(L X^3\) and \(X L X^3\), respectively.
The actual cubic deficit for \(X^3\) is \(-\sigma\); its scalar
value is honest and the two words therefore have scalar value errors
\(-kR\) and \(-k X R\). Their old deficits vanish at origin and
have degree at most five, so their polynomial pieces are already
paid on \(H\).

Their only additional large source is the actual size-seven unary
or size-eight nonunary parent, respectively. At \(X=0\) its source
vanishes; at \(X=1\) its source is \(I_1 h\) by the literal endpoint
primitive, including the extra leaf that evaluates to one.
Modulo \(B_6\) or \(B_7\), respectively, its source is \(I_1 h X\).
The remaining word is \(X^3\), so its entire contribution is
\(-k M I_1h\) by the actual cubic payout. The exact leaf-graft
checker verifies both endpoint identities and both literal sizes on
every actual size-six generator. Dividing by the live \(k\) gives
\[
 \sum_i K_h(i)R_i+M I_1h=0,\qquad
 \sum_i K_h(i)x_i R_i+M I_1h=0 .
\]
These are paired equations, not separate assertions about isolated
larger sources.

The five polynomial moments imply
\(K_h(i)=(A_h+B_h y_i)/(y_i Q'(y_i))\) by interpolation.
For \(I_1h=0\) the two paired equations, after subtraction, are the
zeroth and first moments of \(A_h+B_hY\) for the positive weights
\[
           \nu_i=1/[\lambda_i y_i^2(1-y_i)(Q'(y_i))^2].
\]
Their Gram determinant is
\(\sum_{i<j}\nu_i\nu_j(y_i-y_j)^2>0\), so **\(K_h=0\) whenever
\(h\in H\) and \(I_1h=0\)**. This step uses real positivity and
strict interiority, not just characteristic zero.

## Last two causal columns contradict degree

Let \(s,p\) be the last and penultimate physical scalar interiors.
Since \(\dim H\ge3\), choose nonzero \(h\in H\) with
\(I_1h=0\) and \(h(x_s)=0\).
From \(K_h=0\), the last column of strict \(\Gamma\) gives
\(I_{x_s}h=0\). The penultimate column only reads the last receiver,
whose actual \(h\)-value is zero, so \(I_{x_p}h=0\) as well.
The nonzero polynomial \(I_Xh\) of degree at most six has double
roots at \(0,1,x_s\) and another distinct root at \(x_p\):
the primitive and derivative both vanish at the double roots.
Seven multiplicities are impossible.

This covers every scalar chronology in the stated guarded chart.
The zero carrier \(k=0\), fewer than four nonzero rough old
coordinates, other forward source spans, and signed or exterior
quadrature are not ruled out here. The verified overall real stage
interval is unchanged.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B source_check.py

The independent forward/source hypotheses and original tree sizes
use standard-library fractions. Outside the repository tree set
`RK_RESEARCH_DIR` to the repository's `ai-generated/research`
directory for the pinned literal prefix.
