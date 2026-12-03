# An exact first exterior for the three-vertical second-defect flag

Keep the real restored three-copy off-old geometry of the
[arbitrary-multiplicity rank theorem](../dirk14-three-copy-arbitrary-multiplicity-rank/README.md).
The following is a **five-row literal reverse prefix**, not
a scalar attachment, a complete ordinary DIRK method, or
an upper-bound improvement. Its third proper row has true
zero scalar weight and nonzero raw quadratic defect. Its
fourth proper row has live scalar weight, no quadratic
defect, and a genuinely independent nonzero exterior
\(Y^2G\) action. Both real algebraic embeddings work.

## Actual rank requirements for a three-vertical completion

Suppose a twelve-new completed fold with the stated old
decoder has \(G=D_2\) supported at exactly three distinct proper
numerical labels and the sum of the actual \(G_i\)'s at each
label is zero. No signed weight is divided by here. Since all
three \(G\) groups are nonzero, the original pads
\(G,YG,Y^2G\) are independent and the exact grades give
\(W_{10}=GP_1\), \(W_9=GP_2\). Put \(T=A(Y^2G)\) for the
actual normalized reverse transpose action. It belongs to
\(W_8\). If \(T\in W_9\), then \(W_9\) is invariant under
the reverse action: the other two basis vectors already
have their appropriate \(W_{10},W_9\) outputs. Also \(W_9\)
is clock-invariant because its \(G\) support has only three
numerical labels. Its orthogonal complement \(Z_9\) would
therefore be a physical forward/clock-invariant space
containing \(B\). The same scalar causal-quotient
contradiction as in the arbitrary-multiplicity theorem
applies to this space, since the original \(D_0,D_1,D_2\)
kill \(Z_9\). Thus
\[
                         W_8=GP_2+\mathbb R T
\]
is a direct sum. The original positivity proof also yields
eleven independent columns in \([wP_6,GP_2,T]\) on the
first eleven reverse rows. This is a requirement on any
such completed method with actual zero \(G\) pools, not a
claim inferred from this partial local prefix.

In particular scalar actions through degree four have the
form \(A(wf)=wJ f+G\mathcal P(f)\), with
\(\mathcal P(1)=\mathcal P(Y)=0,\mathcal P(Y^2)=1\),
\(d_3=\mathcal P(Y^3)\in P_1,d_4=\mathcal P(Y^4)\in P_2\).
The two true marked outputs \(AG=Gm_0(Y)\) and
\(A(YG)=Gm_1(Y)\) use degrees one and two. Unlike the
diffuse flag, the third marked output \(T\) need not
vanish where \(G=0\). This is the independent aperture
used below.

## Exact two-embedding physical prefix

Let \(r\) be either root of \(5r^2-14r+5=0\), let
\(u=-1\), and \(v=5(r+1)/6\). The physical chronological
reverse labels, scalar weights, and true \(G\) are
\[
 (0,1,r,u,v),\qquad (1,1,1,0,1),\qquad
          (0,1/6,t,1,0),\qquad t=(7r-65)/360 .
\]
The two \(r\)'s are isolated respectively in
\((2/5,43/100)\) and \((237/100,12/5)\). All five physical
labels are distinct in both embeddings. There is no numerical
fitting or discarded radical orientation.

The actual origin row is zero. The row at \(1\) uses
coefficients \(1/2,1/2\). At \(r\), the taps into \(1,r\)
are
\[
  a=(r^3/6-t)/(r-1),\qquad b=(r^3/3-r^2/2+t)/(r(r-1)),
\]
and the origin tap is \(r-a-b\).
The erased third proper row \(u\) has original scalar taps
\(1/r,-1/(r-1),1/[r(r-1)]\) into \(0,1,r\).
Its literal self is determined by the original \(G\) equation
using \(m_0\) fitted on \(1,r\). Its true scalar third and
fourth reads fix the corresponding evaluations of \(d_3,d_4\);
they are not values assigned after changing a raw donor.

At \(v\), use the exact integrated scalar Lagrange coefficients
\(\beta_i\) at \(0,1,r,v\) through degree three. The
given quadratic field also has
\[
 J\{Y(Y-1)(Y-r)(Y-v)\}(v)=0,\qquad
 \beta_v=0,\quad
 \beta_1=\frac{5(11r+5)}{108},\quad
 \beta_r=\frac{5(5r+11)}{108}.
\]
Thus this literal scalar row is pure through degree four.
Its tap into the **physical erased \(u\)** is
\(-\beta_1/6-\beta_r t\), using \(G_u=1\);
this tap has no effect on scalar inputs. It makes the
true \(G\) read zero. The remaining original first marked
condition is
\[
           (1-u)\beta_1/6+(r-u)\beta_r t=0
\]
exactly in the field, and gives the actual \(YG\) read
zero. No scalar row at the erased donor is divided by its
weight. The replay verifies **all** original lower
triangular coefficients and the scalar/marked equations
using this exact literal matrix.

The new measured direction at the exterior is
\[
          T_v=(A(Y^2G))_v=(20-31r)/81\ne0.
\]
It is positive on the small embedding and negative on the
large one. On these five actual rows \(GP_2\) has rank
three, and \(T\) is independent because only it can be
nonzero at the exterior. The fifth scalar defect is also
in the indicated four-dimensional space on this prefix:
remove \(T\) with the exact coefficient \(D_5(v)/T_v\),
then interpolate the three genuine earlier \(G\)-ratios
on \(1,r,u\); both the exterior and first origin already
give zero. This checks all six original scalar and all
three marked reads on the five actual rows in the
graded candidate form.

The actual first \(G\) entries on \(1,r,u\) still need
opposite partners in a completion. No partners, later
physical rows, projected scalar quadrature, or order
beyond these literal five-row read checks are claimed.
In particular a flat same-clock copy is not silently
substituted for an independent required return.

## Exact replay

The replay works in \(\mathbb Q[r]/(5r^2-14r+5)\), verifies
the rational root brackets and all denominators, directly
builds the raw matrix with its erased donor, and checks the
exact matrix identities. The structural rank predecessor
is public at `5dceba63`. No Lean or numerical witness is used.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
