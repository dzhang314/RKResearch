# Four-clean nonhalf ERK11 endpoint chart

**Result.** In the maximal rank-two, all-live endpoint chart with nonhalf
tail and exactly four clean physical prefix rows, the earliest nonzero clean
clock has a pivot-free algebraic gate with projection of bidegree (9,24).
Over the reals a separate sign test discards open width regions; over
characteristic zero the entire repeated-origin slice \(c_{13}=0\) is
impossible. These are conditional results. They do not close the nonhalf
chart or change the real ERK11 bound 17–18.

**Inherited chart.** Use the [maximal all-live endpoint reduction](../ERK11-ALL-LIVE-ENDPOINT-REDUCTION.md)
and [exact adjoint/pure duality](../ERK11-ADJOINT-PURE-DUALITY.md).
Stage grade is rooted degree minus one. Write \(E_j\) for the numerical stage
space, \(F_j\) for its pure, zero-model subspace, and
\(\langle f,g\rangle_b=\sum_i b_i f_i g_i\). A pointwise product of total
grade at most ten is read by \(b\) as the integral of the product of its
models. Every \(b_i\ne0\), \(bA=b(1-C)\), and \(c_{17}=1\).
The tail has normalized backward labels \((t,1,1,p,q,0)\) with
\(p\ne1/2\), \(t\ne0,1\), \(Z=(1-X)/y\), \(y=1-c_{13}\ne0\).
Set \(\theta=1-y\) and
\[
q_t(Z)=2(t-2)Z^2+3Z-t,\qquad Q(X)=y^2q_t((1-X)/y).
\]
The pure defect \(\delta=Ac-c^{\odot2}/2\) is zero on clean rows and
\(\ell q_t(Z_i)\) on each carrier, with \(\ell\ne0\).
The four late carriers are physical rows 12, 14, 15, 16; the two late
clean rows are 13 and 17. Since \(F_j=\delta K[X]_{\le j-2}\) for
\(j=2,3,4\), each clean row is point exact through grade four.

The inherited prefix separation requires at least four distinct clean prefix
clocks at which \(Q\ne0\). Here exactly four **physical** prefix rows are
clean, so those clocks are distinct and \(Q\ne0\) at each. This is automatic
with eleven distinct carrier clocks and also covers the four-clean portion
of the ten-carrier chart; the five-clean ten-carrier portion is not covered.
The first row is the clean origin. No separation of an early clean clock
from \(\theta\) or from 1 is presumed.

## 1. Actual earliest-clean primitive and a pivot-free projection

Define the grade-two vector \(U=Q(C){\bf1}-(y^2/\ell)\delta\), with model \(Q\).
It vanishes literally on all carriers and equals \(Q(c_i)\) at each clean
row, including rows 13 and 17 where \(Q(\theta)=y^2(t-1)\) and
\(Q(1)=-ty^2\) are nonzero. Let \(H_3\) be the monic hull of the three
nonorigin clean prefix clocks, and \(H_4=XH_3\). The grade-six vector
\(UH_4(C)\) vanishes on every physical row except possibly 13 and 17.
Pair it with \((1-X)(X-\theta)S\), \(\deg S\le2\), to obtain the paid reads
\[
\int_0^1 W(X)H_3(X)S(X)\,dX=0,\qquad
W=X(1-X)(X-\theta)Q. \tag{1}
\]

Let \(r\) be the first nonorigin clean clock in physical chronology.
All predecessors of the row are carriers or have clock zero, so its
component of \(A(CU)\) vanishes. The vector has grade four, giving
\[
0=\int_0^r XQ(X)\,dX=\frac{r^2}{12}K(t,y,r).
\]
Writing \(Q=q_2X^2+q_1X+q_0\), this yields
\[
(q_2,q_1,q_0)=\big(2(t-2),-4(t-2)-3y,2(t-2)+3y-ty^2\big),
\quad K=3q_2r^2+4q_1r+6q_0=0. \tag{2}
\]
The only division at this step is by the nonzero \(r^2\) and 12.

In (1) write \(H_3=(X-r)(X^2+vX+w)\) and
\(m_j=\int_0^1 X^j(X-r)W(X)\,dX\). The vector \((w,v,1)\) is a nonzero right
kernel vector of the Hankel matrix \((m_{i+j})_{0\le i,j\le2}\), whose
determinant \(L(t,y,r)\) thus vanishes. The precise degrees in \((t,y,r)\)
are \(K:(1,2,2), L:(3,9,3)\). The padded five-by-five Sylvester determinant
\(R=\operatorname{Res}_r(K,L)\) is, up to a rational scalar, irreducible
of bidegree (9,24) and must vanish. A common finite root kills this
matrix even when the specialized degree drops: the kernel vector is the
descending powers of that root, ending in 1. Conversely \(R=0\) is
not sufficient; it can include degree drops or nonreal common clocks.
The equations \(K=L=0\) and (1) remain required. No moment pivot is used.

## 2. Real-only sign interval cut

For \(t\ne2\), (2) requires the discriminant
\[
\Delta=-32(t-2)^2-48(t-2)y+144(t-1)^2y^2\ \ge0.
\]
At \(t=2\) use the actual linear equation, \(r=(3-2y)/2\), instead.

Independently, **\(Q\) must change sign strictly inside \((0,1)\)**.
If \(0<\theta<1\), the change of variables \(Z=(1-X)/y\) gives
\[
\int_\theta^1(1-X)Q(X)\,dX=y^4\int_0^1 Zq_t(Z)\,dZ=0 .
\]
Since \(q_t(0)=-t\ne0\), the sign change occurs in \((\theta,1)\).
If \(\theta\notin(0,1)\) and \(Q\) had no interior sign change, the
weight \(W\) in (1) would have fixed sign away from finitely many points.
Were there fewer than three sign-changing roots of \(H_3\) in \((0,1)\),
choose \(S\) to be the product of their linear factors, of degree at
most two. The nonzero integrand in (1) would be sign-definite,
impossible. Thus every root of \(H_3\), in particular the chronological
\(r\), would lie in \((0,1)\). The fixed sign of \(Q\) would make
\(\int_0^r XQ(X)\,dX\ne0\), contradicting (2). The same argument
shows more generally that \((X-\theta)QH_3\) has at least three
odd-multiplicity roots in \((0,1)\).

Width regions **not discarded by this sign test alone**, before imposing
the other equations:
- \(0<y<1\): no rejection by this test.
- \(y\ge1\): require \(y<1/\rho_+(t)\), the inverse of the smallest
  positive sign-changing root of \(q_t\). This root exists in \((0,1)\)
  by the signed integral above. The separate characteristic-zero result
  below discards \(y=1\).
- \(y<0\): \(0<t\le2\) is rejected. For \(t<0\) or \(t>2\), let \(\rho_-\)
  be the unique negative root of \(q_t\). It is simple, and one needs
  \(1/\rho_-(t)<y<0\).

Indeed, \(Z\) ranges between 0 and \(1/y\) in the open physical interval.
The inequalities are strict because an endpoint zero is not an interior
sign change. For \(0<t\le2\), all terms of \(q_t(Z)\) are nonpositive
when \(Z<0\), with a strictly negative term; for the other two \(t\)
ranges the quadratic leading and constant coefficients have opposite
signs. These statements are real sign arguments, not a claimed general
ordered-field or ring transfer.

## 3. Exact characteristic-zero exclusion when row 13 repeats the origin

Set \(y=1\), so \(\theta=0\), and use field algebra only. The selector
\(UH_4(C)\) now also vanishes at physical row 13, leaving at most row 17.
Pairing against \((1-X)S\) for \(\deg S\le3\) shows that \(QH_3\) is
orthogonal to \(K[X]_{\le3}\) for the functional of weight \(X(1-X)\).
Its degree-at-most-five kernel is spanned by
\[
R_4=42X^4-84X^3+56X^2-14X+1,\qquad
R_5=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
These are orthogonal with distinct leading degrees, while the \(4\)-by-\(4\)
moment Gram is nonsingular over \(\mathbb Q\) by positive definiteness
over the reals. Thus \(Q\) divides a nonzero linear combination of \(R_4,R_5\).
For \(t\ne2\), their two pseudo-remainders modulo \(Q\) must be dependent.
The exact coefficient determinant is
\[
-32(t-2)^3D(t),\qquad D(t)=70t^4-228t^3+252t^2-110t+15 .
\]
Independently, the primitive numerator \(\Pi\) of \(R(t,1)\) has degree
nine, with coefficients in `replay.py`; we need \(\Pi(t)=0\). The exact
integer Bézout identity in the replay and Lean file expresses
\(\Pi A+DB=3263893008215103\ne0\). It excludes all \(t\ne2\), without
any real-root assumption. The true degree drop \(t=2\) is not fed to the
pseudo-remainder computation: direct substitution gives
\(\Pi(2)=8468064\ne0\), and a finite common \(r\) would still force the
padded Sylvester determinant to vanish.

## 4. Mirroring the actual primitive, without reverse order

Let \(A^*=B^{-1}A^{\mathsf T}B\) for \(B=\operatorname{diag}(b)\).
For \(k=2,3,4\), \(h_k=(A^*)^k{\bf1}-(1-C)^k/k!\) lies in \(F_k\):
it annihilates \(E_{10-k}\) under the \(b\)-weighted pairing by the
paid repeated-forward-primitive read, and these annihilators are precisely
\(F_k\) in the inherited ranks. Also \(A^*F_2\subset F_3\) and
\(A^*F_3\subset F_4\). Put \(h_1=0\) since \(A^*{\bf1}=1-C\).
Then
\[
A^*(1-C)^j=j!\big((A^*)^{j+1}{\bf1}-A^*h_j\big)
\quad (j=1,2,3).
\]
Thus at every clean row \(A^*\) applied to any scalar polynomial of
degree at most three reads the point value of its backward primitive.
Subtracting the defect parts of \(U\) and \(CU\) changes nothing at
these rows, by the two flag inclusions.

At physical row 13, \(A^*((1-C)U)\) vanishes: its only later donors are
14,15,16 where \(U=0\), and 17 where \(1-C=0\). Its scalar primitive
equals the identically-zero integral in `2, so the literal mirror does
not give an independent width polynomial.

More generally, forward and backward primitives on \(U,CU\) have no other
independent compatibility obstruction on the clean subtableau. List its
six clocks as \(x_1=0,x_2=r,x_3,x_4,x_5=\theta,x_6=1\) in physical
order. Set \(d_i=b_iQ(x_i)\) and \(T_{ij}=b_i A_{ij}Q(x_i)Q(x_j)\)
for \(i>j\), using clean rows for both indices. Let
\(I_j(x)=\int_0^x z^jQ(z)\,dz\), \(J_j(x)=\int_x^1 z^jQ(z)\,dz\)
for \(j=0,1\). The row and column equations are
\[
\sum_{j<i}(1,x_j)T_{ij}=d_i(I_0(x_i),I_1(x_i)),\qquad
\sum_{i>j}(1,x_i)T_{ij}=d_j(J_0(x_j),J_1(x_j)).
\]
Rows/columns at the extreme ends give zero; the next give one effective
equation each and the two existing border tests, leaving 18 effective
scalar reads. The homogeneous equations kill row 2, row 3, column 5,
column 4 (use \(x_1\ne x_2\), \(x_5\ne x_6\)). The remaining \(3\)-by-\(3\)
block has columns in a one-dimensional kernel for \(1,x_i\) on
rows 4–6 and rows in a one-dimensional kernel for \(1,x_j\) on
columns 1–3. Thus there is one free edge direction and rank 14.
The four compatibility reads
\(\sum_i d_i x_i^a I_b(x_i)=\sum_j d_j x_j^b J_a(x_j)\), \(a,b=0,1\),
are independent on the 18 abstract right-hand entries: vary both incoming
entries freely at rows 3 and 4, using \(x_3\ne x_4\).
These reads hold from the paid scalar reads of \(U X^a I_b\) and
\(U X^bJ_a\) (each of grade at most seven) and exchanging the
order of the two scalar integrals. This concerns only these clean-edge
equations; no reverse-order method or full tableau completion is asserted.

## Replay

Run `python replay.py` with `python-flint==0.9.0` (do not use Python `-O`).
Run `lean ERK11NonhalfFourClean.lean` with stock Lean. Lean checks the
cleared earliest gate and discriminant, zero mirror numerator, deflated
Hankel kernel, integer Bézout and degree-drop evaluations. Exact determinant
construction, physical rooted support, and real sign geometry are separate.
