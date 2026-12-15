# No proper grade-(5,5) contact at word order fourteen

**Claim.** In a DIRK tableau of word order at least fourteen,
there is no one-site contact between an anchored forward
grade-five column and an anchored reflected grade-five column
at a zero primitive diagonal with clock \(\mu\ne0,1\).
The proof uses no width, clock multiplicity, or output-weight restriction.
It works over any field in which \(14!\ne0\).
A contact means the forward column starts and the opposite
one ends at that site, with both entries nonzero. Anchored
means the two scalar models vanish at zero in their own variables.

Let \(Q(x),H(y)\) be their polynomial models in the
[forward and reflected word pairing](DIRK-LINEAR-WORD-BOUND.md),
and let \(S\ne0\) be the product of their entries at the contact. Any paid pairing with a primitive on either side
is zero by triangularity and the zero diagonal; pure clock
marks on the forward side give \(\mu^n S\).
At shift three, if \(Q\) uses at most three exponents, the
three primitive rows separate all the shifted moments
(the Vandermonde after clearing denominators). The clock-only
row would give \(0=\mu^3S\). Thus \(Q\) uses at least four
exponents; the same holds after reflection.

### The Jacobi constraint

Write \(Jf(x)=\int_0^x f(u)\,du\). The supported descendants have
models
\[
 \mathcal V=\operatorname{span}
       \{Q,xQ,JQ,x^2Q,J(xQ),J^2Q\}\subset x\mathcal P_6 .
\]
The three twice-advanced models are independent by a
three-column primitive denominator Vandermonde; \(Q,xQ\)
have smaller distinct least degrees. Thus \(\dim\mathcal V\ge5\).

In the moment pairing against \(y\mathcal P_5\), the opposite
grade-six advances of the opposite matched column \(\mathbf N\), namely
\((Y-(1-\mu)I)\mathbf N\) and \(A^{\mathsf T}\mathbf N\), give two independent
annihilators: each is supported strictly before the forward support.
Their scalar models \((y-(1-\mu))H(y)\) and \(JH(y)\) differ in
least degree because \(1-\mu\ne0\).
The pairings are paid (grades seven and six). Hence the
paired rank of \(\mathcal V\) is at most four. The full pairing
from \(x\mathcal P_6\) against \(y\mathcal P_5\) has one-dimensional
kernel, spanned by
\[
 K=x(429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1).
\]
Indeed the square Gram matrix for \(x(1-x)\,dx\) on
\(\mathcal P_5\) is nonsingular (the usual shifted Hilbert
determinant, with prime factors at most 13), and \(K/x\)
is its next orthogonal polynomial. Direct integration
checks the six zero moments. Consequently
\(\dim\mathcal V=5\) and \(K\in\mathcal V\).
It follows that \(Q\) has degree five and nonzero linear term.

### The coefficient recurrence

Normalize \(Q=\sum_{i=1}^5 q_i x^i\), \(q_1=1\). By its two
lowest degrees the unique relation among the six models is
\[
 JQ-xQ/2=A_0x^2Q+B_0J(xQ)+C_0J^2Q.
\]
The corner pairing gives \(-\mu/2=A_0\mu^2\), so
\(A_0=-1/(2\mu)\). Coefficients of \(x^{i+2}\) give
\[
 -i(i+1)q_{i+1}
  =2q_i[A_0(i+1)(i+2)+B_0(i+1)+C_0],\qquad 1\le i\le5
\]
with \(q_6=0\). Every coefficient is nonzero up to \(q_5\),
since an internal zero would propagate. The quadratic on
the right vanishes at five, and its leading coefficient is
fixed by \(A_0\). Put \(r_i=\mu^{i-1}q_i\); then
\[
 r_{i+1}/r_i=\frac{f(i)}{i(i+1)},\qquad
 f(i)=(i-5)(i+t)
\]
for one \(t\), with \(r_6=r_7=0\) and \(t+1,\ldots,t+4\ne0\).

Now rescale \(x=\mu z\) and divide both \(K,Q\) by \(\mu\).
In the basis \(Q_s,zQ_s,z^2Q_s,J(zQ_s),J^2Q_s\), the first
two coefficients of the rescaled \(K\) are \(1\) and
\(\beta=-27\mu-r_2=-27\mu+2(t+1)\): the first two degrees of
\(K_s\) have coefficients \(1,-27\mu\), those of \(Q_s\)
have coefficients \(1,r_2\), and the last three basis models
start in degree three. Pulling the expansion back to \(x\)
gives \(K=Q+(\beta/\mu)xQ+(A/\mu^2)x^2Q
+(B/\mu^2)J(xQ)+(C/\mu^2)J^2Q\). Independently pair this with
\(H(1-x)\). The left side is zero by the Jacobi condition;
the two primitive terms are zero by the corner; the first
three terms give \((1+\beta+A)S\) by the geometric clock
reads. Thus \(A=-1-\beta\). Therefore the numbers
\[
 E_i=\frac{(i+1)(i+2)}{r_i}
      (K_{i+2}\mu^{i+1}-r_{i+2}-\beta r_{i+1}),
 \qquad i=1,\ldots,5
\]
are values of a quadratic with leading coefficient \(-1-\beta\).
Here \(K_j=[x^j]K\).

### A polynomial identity with two free extra roots

Use \(K_{i+1}/K_i=(i-7)(i+8)/(i(i+1))\). With
\(U_i=\mu^{i-1}(11)_{i-1}/(1+t)_{i-1}\), where
\((a)_j=a(a+1)\cdots(a+j-1)\), the exact expression is
\[
 E_i=\frac{2700\mu^2 U_i}{i(i+1)}
       -\frac{f(i)f(i+1)}{i(i+1)}
       -\frac{\beta(i+2)f(i)}i .
\]
The last two terms have polynomial part with leading
coefficient \(-1-\beta\) and remainders
\(-270\mu t/i+30t(t-1)/(i+1)\), by evaluation at \(i=0,-1\).
Thus, subtracting this polynomial part and dividing by 30,
the remaining values are affine. Equivalently there is a cubic
\[
 P(i)=i(i+1)(d+ei)+9\mu t(i+1)-t(t-1)i
\]
satisfying \(P(i)=90\mu^2U_i\) for \(i=1,\ldots,5\).
Its recurrence is
\[
               (i+t)P(i+1)=\mu(i+10)P(i),\qquad i=1,\ldots,4 .
\]
It also holds at \(i=0,-1\): use
\(P(1)=90\mu^2,\ P(0)=9\mu t,\ P(-1)=t(t-1)\).
This is a polynomial identity, since its difference has
degree at most four and six distinct roots. Its leading
coefficient forces \(\mu=1\) because \(P(1)\ne0\), the
desired contradiction.

This replaces the primitive-only middle test for proper contacts.
Zero- and unit-clock contacts remain possible under this argument.
This is an independently audited written proof, not a Lean certificate.

## A consequence at width twenty

Assume the [two exact middle seams](DIRK-EVEN-TIGHT-BORDERS.md),
five zero diagonal entries, and fifth defect dimensions
\(f_5^+=f_5^-=4\). Each grade-five word space then has dimension
ten, and its commutator image lies in a grade-seven defect space
of dimension at most seven. Its kernel has dimension at least three.
The respective anchor removes one dimension by the constant
forward vector or the reflected weight vector. Thus each
[anchored pivot set](DIRK-EVEN-TIGHT-BORDERS.md#the-low-grade-kernels-and-their-pivot-positions)
contains at least two indices. All these indices are interior
zero-diagonal sites. As only three such sites are available, the
two sets meet. At a common index, the defining first and last
nonzero entries form a one-site contact; the literal endpoint
anchors give the required vanishing model constants.

The contact theorem therefore forces an interior zero-diagonal
stage at clock zero or one. In particular this excludes the
\(A/B\), \(B/A\), and \(B/B\) placements with no such repeated
endpoint clock. A repeated endpoint clock at a stage of zero
output weight still counts. This does not exclude every
width-twenty DIRK tableau.
