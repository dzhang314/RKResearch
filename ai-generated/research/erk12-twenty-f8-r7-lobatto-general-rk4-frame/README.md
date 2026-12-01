# The genuine generic RK4 old frame for a two-row ERK12 deformation

This is an **ingredient**, not a stage bound. Start with the
general four-stage explicit ordinary-four bank at real
clocks \(0,a,b,1\), with \(a,b\) distinct, nonzero,
not \(1/2,1\), and \(\Delta_4=6ab-4a-4b+3\ne0\).
Append its literal output as row five. This is the first
five rows of the [verified generic reverse constructor](../erk12-twenty-one-real/build21.py);
no particular sixth row is retained here.

The row-three tap on \(a\) is
\(p=b(b-a)/(2a(1-2a))\). If \(w_j\) are the exact
four Lagrange integrals at \(0,a,b,1\), the row-four
tap on \(b\) is \(q=1/(24w_4 p a)\) and its tap on
\(a\) is \(t=(1/(6w_4)-w_3 p a/w_4-qb)/a\).
Use the row sums to set each origin tap.
The checker verifies all eight ordinary-four rooted
conditions symbolically on these literal rows, with
signed weights permitted.

Write \(C=\operatorname{diag}(c)\), \(L\) for the old
strict matrix, and let \(d=Lc-c^2/2\). Its three
nonzero physical entries on the dirty clock groups
\(a,b,1\) are
\[
 -a^2/2,\qquad
 -ab(2b-1)/(2(2a-1)),\qquad
 -a(2b-1)/(2\Delta_4).
\]
It vanishes at the origin and the literal fifth output.
This is a new low spectrum compared with the
[one-clock starter](../erk12-twenty-f8-r7-lobatto-unequal-deformation/README.md).
In particular \(d,Cd,C^2d\) are independent.
The actual first-five measurements yield affine
polynomials \(E,F\) and quadratic polynomials \(G,V\),
fixed by their measured ratios to \(d\) on the dirty
clocks, such that
\[
 Lc^2-c^3/3=E(C)d,\quad Ld=F(C)d,\quad
 L(Cd)=G(C)d,\quad Lc^3-c^4/4=V(C)d.
\]
These are checked actual vector equations. Only the
first two identities are cubic-low conditions; the
last two are true quartic-tail conditions considered
later. The fifth actual vector \(L(C^2d)\) together with
\(d,Cd,C^2d\) has rank four on the first-five rows
(rank four is the most possible because the origin is
zero). Its nonzero symbolic determinant is recorded
in the receipt.

For an added old row at clock \(x\) that preserves
those four measured equations, the literal five
previous donor features and their right side are
\[
 M(x)=
 \begin{pmatrix}
 \mathbf1^{\mathsf T}\\
 (c^2-E(x)c)^{\mathsf T}\\
 (d-F(x)c)^{\mathsf T}\\
 (Cd-G(x)c)^{\mathsf T}\\
 (c^3-V(x)c)^{\mathsf T}
 \end{pmatrix},\qquad
 \begin{pmatrix}
 x\\ x^3/3-E(x)x^2/2\\-F(x)x^2/2\\
 -G(x)x^2/2\\x^4/4-V(x)x^2/2
 \end{pmatrix}.
\]
The grounded determinant is
\[
 -\frac{a^2b(a-1)(a-b)(b-1)(x-1)\Delta_x}
             {4(2a-1)\Delta_4},
 \qquad \Delta_x=2abx-ab-ax-bx+x .
\]
Thus at regular \(x\) those measured quartic equations
give a unique sixth row, not an assumed extra degree
of freedom. At \(x=1\) the matrix is singular but its
literal old output gives a solution. The \(\Delta_x=0\)
locus is distinct and not discarded. Their actual
fixed-Lobatto dispatch is a separate proof.

## Replay

    sha256sum -c MANIFEST.sha256
    SYMPY_GROUND_TYPES=flint python3 -B verify.py
