# Fixed-label and scalar-value cuts for the remaining proper independent DIRK14 cores

**Exact scope.** Retain the real ordinary order-fourteen
width-twenty hidden moving-\(q\) chart with original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\),
maximal invariant \(U=\mathbb R u\subset M_4\)
at the proper forward clock \(\tau\ne0,1\), true
\(M_2=\mathbb Rq\) with \(q\notin U\), and
\(g|_H=0\) on the off-core \(q\)-support \(H\).
The core restriction \(q_\tau=q|_\tau\) is independent
of \(u\), its signed numerical pool and the
ordinary local discrepancy mass \(K\) are nonzero.
Retain the remaining case of five core raws, or
four with the cubic \(g\) external to the core.
The last core-supported four-raw case was
[excluded separately](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-four-core-cubic-complete/README.md).
This note excludes the indicated fixed-label
allocations, and gives a separate necessary
reverse constraint for the remaining Gauss case.

## 1. Actual fixed-label cuts and clean counts

Use the original \(v\in F_4\), its nonzero
polynomial \(P\in\mathcal P_4\) on \(H\),
and \(m_\tau=(P(c)-v)|_\tau\) extended by zero
from the
[local mass proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-local-mass/README.md).
The original cubature is
\[
  \int_0^1 P(X)p(X)\,dX
    = \sum_{\rm clean\ i} b_iP(c_i)p(c_i)+Kp(\tau),
                  \qquad \deg p\le9 .
 \tag{1}
\]
A clean means an actual off-core \(q\)-zero
row of nonzero ordinary weight.
Its axis is in \(E_7\) and \(F_7\) vanishes at
its physical raw. The
[exact remaining counts](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-hidden-proper-independent-large-core-cuts/README.md)
give two or three real cleans in this scope:
a four-raw external cubic has an off-core
unweighted proper pure axis, while five core
raws already cost one more support direction.
Together with at least twelve \(H\) raws,
neither case has space for four real cleans.
When there are exactly two, testing (1) with
their two-node hull times \(X-\tau\) and
\(\mathcal P_6\) gives a nonzero multiple of
\(L_7\) after multiplying \(P\) by that hull.
Thus \(\tau\) and both cleans are proper Gauss
roots, \(P(0)\ne0\), and the literal first
is a distinct unweighted exterior ghost:
it is at zero, and cannot be an \(H\) row
because \(v_1=0\), a proper core raw, or a
proper Gauss clean.

For three distinct proper **real** cleans,
a mask on the two physically later actual
axes gives the fixed-label forward read
when they are Gauss or when the common
non-Gauss parameter is \(\lambda=0\).
For completeness, the
[actual-axis kernel construction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-complete/README.md)
needs only the true \(E_7\) axes, the first
zero and faithful scalar split, and the
rank-seven \(B_*\) with zero clean restriction.
These original ingredients are all paid
in the present invisible chart. The
grade-six hyperplane restricted to the
two chosen real axes yields the scalar
model \(XW/[(X-a)(X-t)]\) (up to a nonzero
common factor), where \(W=L_7\) in the Gauss
case and \(W=H_*=(L_6+L_7)/X\) at \(\lambda=0\).
Indeed in the Gauss case the model numerator
of the \(L_7\) kernel sum has its zero at
zero from the first-axis scalar coefficient;
in the non-Gauss case the \(L_7\) amplitude
sum is zero and cancels the linear
kernel numerator term. This is true
grade six, regardless of whether the
literal first is a ghost. The ghost
and all unselected real rows have literal
zero entries in the mask. A forward
read at the earlier real clean \(r\) is
therefore zero with its original pure
error zero, giving the primitive on
three distinct actual proper Gauss or
\(H_*\) roots. The
[fixed 105- and 60-role scalar facts](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates)
exclude these two situations.

Thus Gauss has exactly two real proper cleans
and a literal exterior ghost. If the non-Gauss
pencil is fixed \(\lambda=0\), there are three
real cleans, one being the literal weighted
origin, leaving exactly two real proper
cleans. Non-Gauss with three real proper cleans
must be moving. These are actual exclusions
of the alternative fixed-label allocations;
no virtual \(\tau\) detector is used.

## 2. The actual proper core scalar value cannot vanish

In the two-clean Gauss case, with the real
proper labels \(r,t\), the preceding
three-node cubature says
\[
               (X-\tau)(X-r)(X-t)P(X)=\kappa L_7(X),
                                                 \quad\kappa\ne0.
 \tag{2}
\]
Since \(\tau\) is a simple Gauss root,
\(P(\tau)\ne0\).

For three real cleans the remaining case
is non-Gauss. Let \(B\) be their monic
hull. Testing (1) with
\((X-\tau)B\mathcal P_5\) makes
\((X-\tau)BP\) orthogonal to \(\mathcal P_5\)
in degree at most eight. Thus it lies in
\(\operatorname{span}(L_6,L_7,XL_7)\).
Two distinct actual proper clean zeros
in their common non-Gauss pencil give
\[
                 (X-\tau)BP=\kappa XW_\lambda,\qquad
 W_\lambda=H_*-\lambda L_7,\quad \kappa\ne0 .
 \tag{3}
\]
This permits either the weighted literal
origin or all proper real cleans.
The mass proof places proper \(\tau\) in
this pencil, with \(L_7(\tau)\ne0\).

Every real root of \(W_\lambda\) away from
the poles is simple. Indeed the rational
function \(H_*/L_7\), of numerator degree
six and denominator degree seven, has
simple poles at the seven Gauss roots
\(z\in(0,1)\) and residues
\[
                        \frac{L_6(z)}{zL_7'(z)}>0 .
\]
For the sign, the exact kernel identity
\(K_6(z,z)=(7/2)L_7'(z)L_6(z)>0\)
holds at \(L_7(z)=0\); the kernel is a sum
of squares including the constant.
Thus the derivative of \(H_*/L_7\) is a
strictly negative sum of positive multiples
of \((X-z)^{-2}\) away from the poles.
At its real level \(\lambda\),
\(W_\lambda'=L_7(H_*/L_7)'\ne0\).
As \(\tau\ne0\), the right side of (3) has
a simple zero at \(\tau\). The left then
forces \(P(\tau)\ne0\), since \(B(\tau)\ne0\).
This is the actual quartic trace value,
not a statement that it differs from
every local raw amplitude.

## 3. Separate necessary Gauss reverse tail

In the two-clean Gauss allocation, order
the two real cleans \(r,t\) physically,
and let \(i_t\) be the real latest clean
index. Equation (2) shows the scalar
reverse integral
\[
                            J_t=\int_t^1(X-t)P(X)\,dX
\]
is nonzero. To see it exactly, use a
place over \(7\) in the splitting field
of \(L_7\), normalized by \(v(7)=1\).
In the centered coordinate \(Y=2X-1\),
\(16P_7(Y)=429Y^7-693Y^5+315Y^3-35Y\)
has unit leader and reduces, after monic
normalization, to \(Y^7\).
All roots are integral and reduce to zero.
After omitting \(r,\tau\), the centered
monic complementary quintic reduces
to \(Y^5\). The scalar integral, up to
a nonzero common factor (including the
arbitrary \(\kappa\)), is its integral
from \(2t-1\) to \(1\). Its reduction is
\(1/6\) by degree-five primitive and
unit denominators. No valuation is
assigned to the arbitrary real scaling
\(\kappa\). The same argument, omitting
\(r,t\), gives
\(\int_\tau^1(X-\tau)P\ne0\).

In the original tableau use the signed
contrast \((C-t)[b\odot P(c)-b\odot v]\).
Its scalar degree is at most five, and
its subtracted mark is in \(M_5\).
Its reflected primitive discrepancy
belongs to \(M_6\) by the \(5+8=6+7=13\)
Fubini test, as does the actual transpose
advance of its mark. The latest real
clean axis lies in \(E_7\) and kills
both. The input support outside the core
has only the two actual cleans, and is
zero at \(i_t\). Thus the exact signed
physical read is
\[
       b_{i_t}J_t=(\tau-t)
          \sum_{\substack{i>i_t\\c_i=\tau}}
                        A_{i,i_t}b_i(m_\tau)_i \ne0 .
 \tag{4}
\]
If there were just one actual core raw
\(i\) after \(i_t\), then \(A^{\mathsf T}u\)
at the real clean would be
\(A_{i,i_t}u_i=0\) by the genuine \(M_5\)
support. The nonzero term in (4) forces
\(u_i=0\), \(b_i\ne0\), and \((m_\tau)_i\ne0\).
The original pointwise \(q_\tau\odot m_\tau\in U\)
then gives \(q_i=0\), a forbidden weighted
joint-zero core axis by the larger-core
cuts. Thus at least **two actual core
raws are strictly after the latest real
clean**, independently of any amplitude
or singleton assumption.

Also no true local \(E_7\) vector of
nonzero ordinary mass can be supported
entirely on those later core rows.
Otherwise use \((C-\tau)[b\odot P(c)-b\odot v]\)
with the same scalar and signed grades.
It kills the whole core pointwise, and
its only other support is on earlier
actual cleans. Its actual transpose
paired with the later \(E_7\) vector
would give \(\int_\tau^1 (X-\tau)P=0\),
contrary to the same quintic calculation.
Equivalently the ordinary weight
restriction to this later core set
lies in the span of the corresponding
restrictions of \(u,q_\tau\).

The reverse constraints are only
necessary. In particular no assertion
quantifying the amplitudes of \(m_\tau\)
or excluding the remaining two-clean
Gauss chart is made. No scalar gate
was rerun and the unrestricted bound
is unchanged.
