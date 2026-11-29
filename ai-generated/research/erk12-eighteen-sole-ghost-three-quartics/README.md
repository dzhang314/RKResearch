# Three quartic pure directions cannot survive the sole-ghost ERK12 equality case

**Scope.** Real, strict, ordinary order twelve, width eighteen with
exactly one internal ghost and \(f_6=7\). The
[live-defect exit](../erk12-eighteen-sole-ghost-seven-live-defect/README.md)
already forces this ghost to be physical row 2 and the true
quadratic defect to be \(d=d_2e_2\ne0\).
We rule out \(f_4=3\). Its sole-internal remaining chart has
\(f_4=4\), without deciding whether \(f_3=2\) or \(3\).
No wider zero-weight or unconditional stage bound is inferred.

Reuse the exact weighted ingress of that packet:
\[
 F_5=\mathbb R e_2+wP_3(c),\qquad w_2=0,\qquad
 N=\#\{\text{living head clocks}\}\ge5.
\]
This is a genuine scalar-clock span, not an assertion that \(F_6\)
equals its six-dimensional clock extension. In this ingress \(f_4\le4\)
because its living projection is \(wP_2\)-valued by one paid
clock shift, with at most the one ghost kernel. The three actual
directions \(e_2,V,CV\) below give \(f_4\ge3\).
Grade is rooted tree
size minus one and a living row has nonzero output weight.

## 1. Physical entrance and exactly paid low pure flags

Put \(\theta=c_2\ne0\), \(V=Ae_2\), and \(t=c_3\).
Since \(d_3=0\) and only the origin and row 2 precede physical 3,
\(\theta V_3=t^2/2\). If \(t=0\), both preceding coefficients
of physical 3 vanish by this identity and the row sum, giving
a literal duplicate of the origin. The real width floor excludes
it. Thus \(t\ne0,V_3\ne0\).

A genuine cubic pure projects on the living part into \(wP_1(c)\):
compare its two paid clock shifts inside \(F_5\) on at least five
effective labels. If the cubic pure projection had dimension
two, it would be all \(wP_1\), whose one-step \(C\) advance
requires three living directions in \(F_4\), in addition to \(e_2\).
So the hypothesis \(f_4=3\) forces
\[
                  F_3=\langle e_2,V\rangle,\qquad
                  F_4=\langle e_2,V,CV\rangle.
\]
For the second equality, \(V=wR(c)\) on living rows with a
nonzero affine \(R\), hence its first two clock powers are
independent on at least four labels. Here \(e_2\) is already
grade two, \(V\) is true grade three. The original scalar
cubic primitive error \(A c^2-c^3/3\) belongs to the
first displayed span. Its coefficient of \(V\) is
\(\theta^2-2\theta t/3\) by evaluation at physical 3.
Thus this coefficient is obtained without assuming stage order
three at physical 3 or any higher rank identification.

On the literal living indices use only the numerical operator
\(M=A_{LL}/t\), the numerical clock \(X=c/t\), and the
restriction of \(U=\theta V/t^2\). This keeps actual chronological
predecessors, except that the removed donor coefficient is handled
explicitly. It does not assert a new tableau order for \(M\).
On the living part,
\[
       M X=X^2/2-U,\qquad M X^2=X^3/3-(2/3)U .
\]
These are just the actual quadratic/cubic primitives minus
their physical ghost donor columns. At the first living row
after the ghost the numerical \(X=1\), \(U=1/2\).
Write \(x=c_4/t\). The two displayed identities at physical 4
solve the only live nonorigin tap and the \(U\) read there:
\[
            M_{4,3}=x^2(x-1),\qquad
            U_4=x^2(3-2x)/2 .
\]
If \(x=0\), all original physical row-4 coefficients vanish.
If \(x=1\), both its original clock and its ghost donor read
agree with physical row 3, and there is no tap into row 3;
the row sums give literal equality of the two original rows.
Either duplicates a stage and contradicts the width floor.
Thus \(x\ne0,1\).

The true original \(AU\) (with the ghost coordinate retained as
zero input) is grade four and on the living part lies in
\(U P_1(X)\). Its first read at clock 1 vanishes because the
older \(U\) reads are zero. At physical 4 it reads \(M_{4,3}/2\),
nonzero by the preceding paragraph. Thus \(U_4\ne0\) and
\(2x-3\ne0\). The original scalar quartic primitive likewise
has living error in \(U P_1(X)\). Evaluating these two
primitive identities at physical 3 and 4 gives the following
exact additional relations:
\[
 M U=\lambda(X-1)U,\qquad
 M X^3=X^4/4+[-1/2+\mu(X-1)]U,\qquad
  \lambda=\frac1{3-2x},\quad \mu=\frac{x-1}{2(2x-3)}.
\]
For the latter primitive, subtract the original physical
ghost contribution \(A_{i2}c_2^3\) first; it multiplies the
same \(U\) and hence merely changes the constant coefficient.

## 2. Confinement of the living chronology

Maintain inductively that all living predecessor clocks are
\(0,1,x\), with \(U\) values respectively \(0,1/2,x^2(3-2x)/2\).
These are true for the three seen living rows. At the next
living row with clock \(y\), group the actual incoming \(M\)
coefficients at clocks \(1,x\) as \(T,S\); earlier zero clocks
have no \(U\) or marked scalar read. The four true relations
give a linear system in \(T,S,U_y\). Put \(k=2x-3\ne0\) and
clear the nonzero row denominators. Its augmented matrix is
\[
 \begin{pmatrix}
  2&2x&2&y^2\\
  3&3x^2&2&y^3\\
  k&-k^2x^2&2(y-1)&0\\
  4k&4kx^3&2k-2(x-1)(y-1)&ky^4
 \end{pmatrix}.
\]
Its determinant is \(12kxy^2(x-1)(y-1)(x-y)^2\).
Every actual row must therefore have \(y=0,1,x\), without
requiring signs of any incoming coefficients or output weights.
The coefficient minor on the last three rows is
\(12kx^2(x-1)(x-3y+xy)\).
It is nonzero at \(y=0,1\), and at \(y=x\) unless \(x=2\).
By uniqueness of the linear solution in these cases, the
\(U_y\) values are the calibrated ones: each calibrated solution is
the one already realized at that clock's first occurrence.
The grouping system at that first occurrence is allowed to have
\(S=0\) or \(T=0\); those remain valid candidate numbers now.

There is a separate actual paid guard at the remaining repeat
\(y=x=2\). The vector \((A/t)((C/t-I)U)\) is an original pure
of grade five, with the full original \(U=\theta Ae_2/t^2\).
At its first physical row with clock \(x\), the advance is zero:
every old \(U\)-nonzero predecessor had clock \(1\).
Its living representation is \(wQ\) with \(\deg Q\le3\),
and this first row has \(U\ne0\), so \(w\ne0\). Hence \(Q\)
vanishes at \(x\), and the advance is zero at every actual
living row of clock \(x\). At the new repeat the inductive
predecessor reads make that same advance equal
\((x-1)[x^2(3-2x)/2]S\).
Its coefficient is nonzero, so \(S=0\).
The first two scalar relations then separately determine
\(T,U_y\) and restore the calibrated solution. This treats
arbitrarily many actual repeated rows without assuming a
lower-grade span for the higher conditioned advance.

Thus all ordinary output mass lies on at most three original
numerical clocks (namely \(0,t,tx\)). Ordinary scalar exactness
through degree eleven contradicts the positive integral of
the square of their monic cubic hull (already degree six).
This excludes the \(f_4=3\) chart. The written rank and
chronology proof is separate from the companion exact Python
and stock Init identity check for its augmented determinant
and repeated-clock minor.
