# A real nonlinear square gate for seven active clean sites

**Scope.** Continue the [five-clean ten-carrier chart](../erk11-nonhalf-five-clean-carrier-quotient/README.md)
with a genuinely quadratic profile \(Q\), and restrict to seven distinct
physical clean clock labels, each with \(Q(c_i)\ne0\).
The seven clocks are \(0,r,s,u,v,\theta,1\) in **physical order**,
where \(\theta=1-y\). This packet defines a scalar square obstruction
and rigorously excludes an open interval in a symmetric real family.
The unrestricted five-clean case and the overall 17–18 bound remain open.

## 1. Clean weights and the uniquely constrained clean edges

The actual clean selector \(U\) has grade two and scalar model \(Q\).
Put \(x_i=c_i\) for the physical clean ordering,
\(d_i=b_iQ(x_i)\), and \(I_j(z)=\int_0^z X^j Q(X)\,dX\),
\(J_j(z)=I_j(1)-I_j(z)\). The paid scalar reads of \(U X^k\)
for \(k=0,\ldots,8\) say that the seven \(d_i\) quadrature
weights integrate \(Q\) times any polynomial through degree eight.
The first seven reads determine all weights by a nonsingular
Vandermonde. The last two are equivalently
\(\int_0^1 X^j Q(X)H_7(X)\,dX=0\), \(j=0,1\), with
\(H_7(X)=\prod_i(X-x_i)\). Then \(b_i=d_i/Q(x_i)\), all nonzero.

For the clean edge matrix set \(T_{ij}=b_iA_{ij}Q(x_i)Q(x_j)\)
for \(i>j\), zero for \(i\le j\), using only the clean coordinates.
The previous forward and adjoint grade-four bridges give the
incoming and outgoing \(j=0,1\) primitives:
\[
\sum_{j<i}x_j^k T_{ij}=d_i I_k(x_i),\quad
\sum_{i>j}x_i^k T_{ij}=d_j J_k(x_j)\quad(k=0,1).
\tag{1}
\]
The chronological border tests are \(I_1(r)=0\) and
\(J_1(\theta)=J_0(\theta)\); the latter is the automatic mirror.
For the homogeneous equations, rows 2,3 and columns 6,5 are
zero using distinct first and last adjacent clocks. The remaining
block is rows 4–7 and columns 1–4, with entry (4,4) zero by
strictness. On each half the two \(1,X\) null constraints leave
dimension two, so the unrestricted block has four degrees of
freedom. The forced zero removes one.

Each paired moment
\[
 \sum_{i>j}x_i^a x_j^b T_{ij}
   =\int_0^1 X^a Q(X)I_b(X)\,dX
\tag{2}
\]
is paid by \(C^a U\) (grade \(a+2\)) against \(A(C^b U)\)
(grade \(b+3\)), as long as \(a+b\le5\). In particular
\((a,b)=(2,2)\) costs 9 and \((2,3),(3,2)\) cost 10.
The fourth position \((3,3)\) would cost 11 and is **not** used.
On each four-clock half, the complementary \(X^2,X^3\) moments
give a coordinate system for the two-dimensional homogeneous
space by an ordinary four-site Vandermonde. Consequently the
four moments with \(a,b\in\{2,3\}\) would give a coordinate
system on the unrestricted four-dimensional block.
The coefficient of the missing \((3,3)\) entry in the constraint
\(T_{44}=0\) is nonzero: it is the product of the leading
coefficients of the two degree-three Lagrange polynomials for
that entry's two coordinates. Thus the three **paid** positions
alone fix the block and remove every homogeneous direction.
There is at most one clean-edge matrix satisfying (1),(2);
their availability does not assert existence of a complete tableau.

## 2. A cheaper exact formula for the new square

The actual residual \(f=A(C^2U)-I_2(C)\) is pure of grade five.
On the first three physical clean rows its values are
\[
 f(0)=0,\qquad f(r)=-I_2(r),\qquad f(s)=r I_1(s)-I_2(s).
\]
The two last equalities use the actual donors with clocks 0 or
\(0,r\), respectively, since \(U\) vanishes on carriers.
Its four paid pairings against \(U X^k\), \(0\le k\le3\), have
total grade at most ten. They give the zero clean moments
\(\sum_i d_i f_i x_i^k=0\).
By the same Vandermonde/barycentric argument as for the carrier
trace, these four reads mean
\[
d_i f_i=\frac{R_2(x_i)}{H_7'(x_i)},\qquad \deg R_2\le2.
\]
The three known values at \(0,r,s\), with nonzero \(d_i,H_7'\),
uniquely determine \(R_2\). This avoids solving for any clean edge
when evaluating the square test and shows that it depends only on
the first of the three intermediate chronological clocks \(s,u,v\).

Let \(M_0=1-\sum_i b_i,\ M_1=1/2-\sum_i b_i x_i\). With
\(Q=q_2X^2+q_1X+q_0\), set \(M_2=-(q_0M_0+q_1M_1)/q_2\).
The two virtual weights have exactly these three residual scalar
moments since they are supported at the roots of \(Q\).
In the affine polynomial basis \(1,X\) the virtual Gram is
\[
 G=\begin{pmatrix}M_0&M_1\\M_1&M_2\end{pmatrix},\qquad
 \Delta_G=M_0M_2-M_1^2\ne0.
\]
This follows also by the change of basis to the two distinct
virtual evaluations, whose individual weights are nonzero.
Let \(m_j=\sum_i b_i f_i x_i^j\) for \(j=0,1\).
The actual carrier trace of \(f\) has degree at most five.
Its evaluations at the virtual roots can be represented by
an affine polynomial with coefficient vector
\(-G^{-1}(m_0,m_1)^{\mathsf T}\), by the two paid pure
scalar reads. The actual rooted square \(b(f^2)=0\) is paid at
grade five plus five. In terms of the recovered clean and virtual
profiles it is equivalent to the necessary scalar numerator
\[
 \boxed{\Delta_G\sum_i b_i f_i^2+
 M_2m_0^2-2M_1m_0m_1+M_0m_1^2=0 .}
 \tag{3}
\]
No carrier clocks enter the computation of (3).
The required guards are \(q_2\ne0\), the distinct clean labels,
nonzero \(d_i,Q(x_i)\), simple distinct virtual roots, and
\(\Delta_G\ne0\); an actual tableau satisfies those on this chart.
The Lean file checks the denominator-cleared adjugate step.

A related real inequality, independent of scalar coincidences,
uses the **physical** origin coordinate. The nine-dimensional
quotient has inertia \((8,1)\) or \((7,2)\) and the scalar
degree-five subspace is positive of dimension six. Its orthogonal
complement \(V\) has dimension three, and contains the nonzero
pure grade-five class, a null vector with zero physical origin
entry by strict explicitness. Project the literal origin coordinate
vector onto \(V\). Its norm is \(b_1-36b_1^2\): the positive
projection is \(b_1\) times the uniform degree-five reproducing
kernel at \(0\), whose diagonal value is
\(\sum_{k=0}^5(2k+1)=36\) by shifted Legendre polynomials.
If the total negative count is one, a strictly negative norm
for this projection would leave a positive definite plane
orthogonal to it in \(V\), impossible for the null class.
Hence \(0<b_1\le1/36\). If the count is two, a strictly positive
projection norm is impossible by the reversed signature, giving
\(b_1<0\) or \(b_1\ge1/36\). In particular both virtual weights
negative imply \(b_1\ge1/36\), since all physical clean weights
would be positive. No scalar labels have been pooled here.

## 3. Real interval where the square excludes a sign-admissible family

Consider the symmetric profile \(r=y,\theta=1-y,t=2-3y/2\)
with additional clean clocks \(\{p,1/2,1-p\}\), in any physical
order. Rescaling \(Q\) and \(U\) by \(1/y\) gives
\(Q=-3X^2+3X+3y^2/2-2y\). The two border moments are
identically zero. The hull moment \(\int Q H_7=0\) is odd
around \(1/2\), while \(\int XQH_7=0\) yields
\[
 z=p(1-p)=
 \frac{198y^4-462y^3+363y^2-110y+12}
 {66(y-1)(21y^3-28y^2+9y-1)} .
\]
The denominator is nonzero on the interval used here.
At \(y=-1\) this gives \(z=1145/7788\). The exact replay in
\(\mathbb Q(\sqrt{1561494})\) checks rank and consistency of
the edge equations for all six orders, agrees with the direct
barycentric \(f\), and finds (3) nonzero in each.
At this point \(b_1=17251/320600>1/36\), all seven actual clean
weights are positive, and the two virtual weights are negative.
So this example passes the prior real sign/inertia bounds.

The directed-ball replay rigorously proves that on
\[
                         |y+1|\le2^{-32}
\]
the seven scalar labels are distinct, the relevant guards and the
same strict signs hold, and the numerator of (3) is
\(>10^{-10}\) for all three possible \(s\). It evaluates the
rational expressions and the positive square root for \(p\) using
enclosures over the **whole** interval, not sample values. This
excludes a real interval in the symmetric family, not the general
five-clean chart.

## 4. What a repeated clock would still need

Real contact with a virtual root was excluded in the preceding
packet by the six-\(U\)-active proof. A different issue is repeated
**active physical clean clocks**, including an early–late clock
coincidence. Then the seven-site Vandermonde determines only pooled
masses; the four clean zero moments of \(f\) similarly determine
only pooled weighted defects. The clean-edge kernel need not have
the rank just computed, and the pure square is a sum of individual
physical squares, not the square of a pooled defect. These branches
need repeated-clock divided-difference or physical-edge analysis,
with individual masses and defects retained. The distinct-clock
formula is not applied by taking a limit through vanishing pivots.

## Replay

Run `python exact_model_replay.py` (SymPy 1.14.0) and
`python real_interval_replay.py` (python-flint 0.9.0) with assertions
active. Run `lean ERK11NonhalfFiveCleanSquare.lean` with stock Lean.
