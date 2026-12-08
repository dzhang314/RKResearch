# Two reusable graded pairing criteria: reflected transpose and a strict middle-block pencil

These two exact statements isolate
linear structure in the ordinary
rooted-tree order equations.
The first strictly weakens the
full-low-image assumption of the
[weighted reflected transpose theorem](../erk-weighted-reflected-transpose-order-criterion/README.md);
the second gives a separate
finite-dimensional causal test
for lower bounds. Neither by itself
asserts an improved unrestricted
stage minimum.

## 1. A smaller sufficient criterion for the weighted reflected transpose

Let \(R\) be a nonzero commutative
unital ring supporting ordinary
rooted order \(p\) with the usual
cleared factorial equations.
Assume \(p!\) and every stage
weight \(b_i\) are units.
(The tall-tree condition itself
forces \(p!\) to be a unit.)
Let \((A,b)\) be an ordinary
Runge--Kutta tableau of order
at least \(p\), with actual
\(c=A\mathbf1\),
\(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\).
Assume the actual first-adjoint
alignment \(b^{\mathsf T}A=b^{\mathsf T}Y\).

Use grade equal to rooted order
minus one. For a rooted tree \(t\)
its scalar model \(q_t\) is the
usual polynomial recursively
given by \(q_\bullet=1\),
\(q_{[t]}=Jq_t\) and
\(q_{t\#u}=q_tq_u\).
Here \(J\) is the formal
polynomial primitive with
zero constant coefficient:
\(JX^k=X^{k+1}/(k+1)\).
All degrees used in the order
proof have invertible denominators.
For a formal linear combination
of trees the scalar model
extends linearly.
Let \(E_j\) be the module of
its actual numerical columns
through grade \(j\) and let
\(F_j\subset E_j\) consist of
actual columns admitting a
formal representative with
zero scalar polynomial.
No uniqueness of a scalar model
is needed for this ring statement.

Define
\[
 \widehat A=B^{-1}A^{\mathsf T}B,\qquad
                      m=\lfloor(p-1)/2\rfloor .
\]
Its actual row sums are earned
by alignment:
\[
     \widehat A\mathbf1
          =B^{-1}A^{\mathsf T}b
          =B^{-1}(b^{\mathsf T}Y)^{\mathsf T}
          =\mathbf1-c .
\]
The following **finite generator tests** suffice
for \((\widehat A,b)\) to have ordinary
rooted order \(p\):
\[
 \begin{array}{ll}
 \widehat A(1-c)^{\odot k}
       -(1-c)^{\odot(k+1)}/(k+1)\in F_{k+1},
                      &0\le k<m,\\[2mm]
                \widehat A F_j\subset F_{j+1},
                      &0\le j<m .
 \end{array}                                                   \tag{1}
\]
The power zero means \(\mathbf1\);
its first test is automatic.
The second may be checked on
any spanning generators of
the actual \(F_j\).
The full equalities
\[
        (BF_j)^{\mathsf T}
              =\operatorname{Ann} E_{p-1-j}
                        \quad(1\le j\le m)
\]
are sufficient but are not
required for (1).
If \(A\) is strictly lower
triangular, reversing physical
indices makes \(\widehat A\)
strictly lower triangular as well.

### Proof

Ordinary order gives
\[
             b^{\mathsf T}\Phi_t(A)=I q_t,\qquad
             I f=(Jf)(1)
\]
for trees through grade \(p-1\)
and hence for their linear
combinations. Products of
actual represented columns
of grades \(i,j\) are genuine
through grade \(i+j\), using
rooted sum, and their scalar
models multiply. In particular
\(F_i\odot E_j\subset F_{i+j}\).
Extension gives the usual
\(A F_i\subset F_{i+1}\).
Clock marking is multiplication
by a genuine grade-one column.

For each reflected tree \(t\)
define the actual reverse defect
\(D_t=\Phi_t(\widehat A)-q_t(1-c)\).
First, through grade \(m\),
condition (1) and the genuine
product inclusions imply
\[
                              D_t\in F_{\operatorname{grade}(t)} .
                                                               \tag{2}
\]
Indeed the leaf defect is zero.
An extension of a grade-\(j-1\)
child has defect
\(\widehat A D_t+
 \widehat A q_t(1-c)-(Jq_t)(1-c)\).
The two terms belong to \(F_j\)
by the second test and
the first test extended
linearly to a polynomial of
degree at most \(j-1\).
For a rooted sum the defect
is the sum of two scalar-polynomial
multipliers of child defects
and their componentwise
product. These belong to the
required \(F_{j_1+j_2}\) by
the genuine product inclusions.
This proves the low-grade
induction without assuming
reflected order.

For arbitrary \(k\le p-1\)
and polynomial \(f\) of degree
at most \(k-1\), the reflected
primitive defect
\[
                  z_f=\widehat A f(1-c)-(Jf)(1-c)
\]
has weighted row
\((Bz_f)^{\mathsf T}\) annihilating
the original \(E_{p-1-k}\).
For each represented test
with scalar model \(q(X)\)
the two numerical pairings
are exactly
\[
         I\{f(1-X)Jq(X)\},\qquad
         I\{(Jf)(1-X)q(X)\}.
\]
They agree by formal polynomial
integration by parts: the
derivative of \((Jf)(1-X)\)
is \(-f(1-X)\) and the
boundary term is zero.
This identity is valid over
the indicated ring because
all the necessary integer
denominators are units; it
requires no real positivity.

Now induct through every
grade \(j\le p-1\) to show
\[
                 (BD_t)^{\mathsf T}
                         \in\operatorname{Ann} E_{p-1-j}.   \tag{3}
\]
Extension follows from the
primitive-defect result and
the true transpose equality
\((B\widehat A D)^{\mathsf T}
 =(BD)^{\mathsf T}A\).
For a rooted sum with grades
\(j_1,j_2\), the two scalar
multiplier terms are handled
by ordinary clock marking
inside the appropriate original
annihilated space.
For its cross term, at least
one child has grade at most
\(m\), since \(j_1+j_2\le p-1\).
If a child's grade is zero,
its defect is zero.
Otherwise, use (2) for
the lower child: it is an
actual original \(E_{j_2}\)
column. For any original test
in \(E_{p-1-j_1-j_2}\),
its product with that
child defect belongs to
\(E_{p-1-j_1}\).
The other child weighted
row annihilates that product
by induction. Since \(B\)
is diagonal, this is
exactly the weighted pairing
of the cross term.
This proves (3) including
all nonlinear rooted sums.

Testing (3) against
\(\mathbf1\) now gives
\(b^{\mathsf T}D_t=0\).
The original scalar rule
gives \(b^{\mathsf T}q_t(1-c)
=I(q_t(1-X))=I(q_t(X))\),
the last equality again
formal polynomial integration.
This proves reflected order.
The full-low-image criterion
implies (1): for the first
test use the primitive-defect
annihilation just proved;
for the second use
\((B\widehat A v)^{\mathsf T}z
 =(Bv)^{\mathsf T}Az=0\)
for \(v\in F_j,z\in E_{p-2-j}\),
and then the corresponding
full-image equality of grade
\(j+1\). Thus (1) is the same
order mechanism with less
surplus rank assumed.

The weakening is genuine.
For example, the ordinary
three-stage order-three Kutta
tableau over the rationals
\[
 A=\begin{pmatrix}0&0&0\\1/2&0&0\\-1&2&0\end{pmatrix},
 \quad b=(1/6,2/3,1/6)^{\mathsf T},
 \quad c=(0,1/2,1)^{\mathsf T}
\]
has alignment by direct
multiplication (and the four
order conditions are
\(b^{\mathsf T}\mathbf1=1\),
\(b^{\mathsf T}c=1/2\),
\(b^{\mathsf T}c^2=1/3\),
\(b^{\mathsf T}Ac=1/6\)).
Here \(m=1\), all tests (1)
are automatic, and the
weighted transpose reversed
is in fact the same tableau.
But \(F_1=0\) while
\(\operatorname{Ann}E_1\ne0\)
(the nonzero row
\((1,-2,1)\) annihilates
\(\mathbf1,c\)).
So the prior full-low-image
equality fails, whereas
the finite criterion
and reflected order hold.

## 2. A pairing pencil that must be a strict physical middle block

The following separate
observation uses actual
strictness and works without
any reflected-transpose
hypothesis. Let \(A\) be strict
lower triangular for an
order-\(p\) tableau over a
field with the required
factorial units.
Choose a physical prefix
of length \(a\) and suffix
of length \(b_0\) with
\(a+b_0\le s\).
Let \(\mathcal M\) be the
remaining consecutive
physical middle block of
length \(n=s-a-b_0\).

Choose represented columns
\(u_1,\ldots,u_r\in E_i\)
that are zero on the prefix,
and represented columns
\(v_1,\ldots,v_k\in E_j\)
that are zero on the suffix.
Write \(f_\ell,g_m\) for
their respective scalar
polynomials from the
chosen actual representatives.
Over the reals these models
are unique whenever
\(2i,2j\le p-1\):
a zero numerical representation
with nonzero scalar
\(q\) would have numerical
square zero but positive
scalar integral \(I(q^2)\),
contrary to ordinary order.

For a word \(T\) of length
\(d\) in the letters \(A,C\),
use \(T(J,X)\) for the
corresponding scalar operator
word, replacing each \(A\)
by the zero-based primitive
and each \(C\) by multiplication
by \(X\).
If \(i+j+d\le p-1\),
its analytic pairing matrix is
\[
                  (G_T)_{m\ell}
                =I\{g_m\, T(J,X) f_\ell\}.
\]
Let \(U_{\mathcal M},V_{\mathcal M}\)
be the matrices of the
actual middle-block column
values, and \(B_{\mathcal M}\)
the diagonal of the actual
middle weights.

Then the exact bridge identity is
\[
 G_T=V_{\mathcal M}^{\mathsf T}
       B_{\mathcal M}
       T(A_{\mathcal M,\mathcal M},C_{\mathcal M,\mathcal M})
       U_{\mathcal M}.                                      \tag{4}
\]
Ordinary rooted payment
identifies the analytic
pairing with the actual
one \(v_m^{\mathsf T}B
T(A,C)u_\ell\).
In any nonzero term of
that matrix product,
physical indices can only
increase under \(A\)
and stay fixed under \(C\).
The input index is after
the prefix, and the output
index is before the suffix.
Every intermediate index
therefore lies inside
\(\mathcal M\).
This proves the exact
middle-block factorization
(4), not an approximation
by a smaller tableau.

If the word contains
\(h\) strict extension
letters, its middle-block
matrix has zero rows among
the first \(h\) and zero
columns among the last
\(h\) (or is zero when
\(h\ge n\)).
Consequently
\[
                    \operatorname{rank}G_T
                                  \le\max(0,n-h).
\]
In particular any nonzero
analytic pairing of rank
\(r_*\) forces
\(s\ge a+b_0+h+r_*\).
When the analytic rank
is zero this statement
does not falsely infer
\(n\ge h\).

There is an especially strong
test at exact saturation.
Suppose \(r=k=n\) and
\(G_I\), the empty-word
pairing, is invertible.
Then every factor of
\(G_I=V_{\mathcal M}^{\mathsf T}
 B_{\mathcal M} U_{\mathcal M}\)
is invertible.
In particular the actual
middle weights are
nonzero. If the one-letter
pairings are paid, define
the two analytic pencils
\[
                    P_A=G_I^{-1}G_A,\qquad
                    P_C=G_I^{-1}G_C .
\]
By (4) they are jointly
similar to the actual
strict-lower and diagonal
middle matrices via
\(U_{\mathcal M}\):
\[
 P_A=U_{\mathcal M}^{-1}
          A_{\mathcal M,\mathcal M}U_{\mathcal M},
 \qquad
 P_C=U_{\mathcal M}^{-1}
          C_{\mathcal M,\mathcal M}U_{\mathcal M}.
\]
In particular \(P_A\) is
nilpotent, \(P_C\) is
diagonalizable with the
actual central clocks
(and real spectrum for
a real tableau).
Every word in these
two **pencil matrices**
containing \(P_A\) has
trace zero, by their
joint strict triangular
and diagonal realization.
These are necessary even
when the corresponding
long word's scalar
pairing is not separately
paid: the two one-letter
pencils already recover
the actual common block.
For any additionally
paid word \(T\),
\(G_I^{-1}G_T=T(P_A,P_C)\)
follows too.

This gives a compact
rank and joint-matrix
test for an explicit
lower-bound chart. For
example in the aligned
width-nineteen ERK12
full-image chart one may
take two cuts of length
eight and grade-five
prefix-zero and suffix-zero
combinations. Each kernel
has dimension at least
three when the actual
\(E_5\) rank is eleven.
If an analytic
three-by-three empty-word
pairing is nonsingular,
the two paid one-letter
pencils must be realized
by a common strict
three-stage internal
physical block. This
test does not assume that
the requisite nonsingularity
always holds; that remains
a concrete scalar pairing
problem in each chart.

Written exact general
argument (including the
ring-valued transpose
criterion and field rank
pencil), not a native Lean
certificate.
