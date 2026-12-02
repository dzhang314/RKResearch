# True local rank and late two-read compatibility for the twelve-label Euler relay

The
[literal 20-stage real order-nine control](../erk12-f8-twelve-scalar-euler-relay-nine)
uses the canonical F8 forward decoder, twelve distinct scalar sites
with ten live nonendpoints, two signed old pairs, and the earlier
strict Euler old stage at the eventual last scalar clock \(a\).
All forward and old folds are actual. This note specifies a higher
**conditional linear system** and checks its exact rank at one
rational diagnostic mesh. It does not assert the higher low
equations are feasible there, and does not assert order twelve.

## The genuine required read frame in this chart

Write \(Y=T/a\), \(y_a=1\), where \(T\) is the physical reverse
coordinate, and use the actual cardinal numerators \(g_i\) on the
ten nonendpoints. The twelve-node rule is exact through degree
eleven without imposing extra nodal equations. Consider the
stronger actual common-envelope requirements, not necessary
for every tableau,
\[
 d=\mathcal LY-Y^2/2=H,\qquad H_i=D(y_i)/g_i,\qquad
 D(Y)=-g_a[1+k(Y-1)]/2 .
\]
This gives the correct true old Euler value \(H_a=-1/2\).
The old and late \(a\) profiles are required to agree through five.
For each actual row require the true pure and defect read formulas
\[
 \begin{split}
 \mathcal LY^j &= Y^{j+1}/(j+1)+H P_{j-1}(Y),&1\le j\le4,\\
 \mathcal L(Y^m H)&=H Q_{m+1}(Y),&0\le m\le2 ,
 \end{split}
\]
with \(P_0=1\), \(\deg P_j,\deg Q_j\le j\),
\(P_{j-1}(1)=2/(j+1)\), \(Q_{m+1}(1)=0\).
There are twelve free coefficients after these fixed values.
This frame really propagates all the actual words of grades
two through five by suffix recursion. Clock prefix multiplies
the pure nominal or the defect polynomials by \(Y\). A primitive
of a nominal monomial uses the first formula, and a primitive
of a previously earned defect uses the second at its actual grade.
The earlier and later \(a\) rows are equal on those words
because their original readings (including clock row sum) are
fixed to the same values. They are not constrained to be
identical on grade six.

The genuine through-four nonconstant inputs are spanned by
\(Y,Y^2,Y^3,Y^4,H,YH,Y^2H\); through five also use
\(Y^5,Y^3H\). These expressions are true original word combinations
and not invented target directions: \(H=d\) has grade two.
They are independent on the ten actual nonendpoints. Indeed if
\(P(Y)+H Q(Y)=0\) with \(P(0)=0,\deg P\le5,\deg Q\le3\), pair
\(g_i P(y_i)=-D(y_i)Q(y_i)\) with \(P(y_i)/y_i\) in the
ten-point leading-coefficient sum. The right polynomial has
degree at most eight and hence gives zero. The left interpolates
exactly through degree nine in \(Y\) under the continuous
\(T(T-1)dT\) rule with actual cardinal numerators. Thus
\[
               \int_0^1 T(T-1)\frac{P(T/a)^2}{T/a}\,dT=0 .
\]
The integrand sign is definite apart from the common nonzero
\(a\), so \(P=0\). Then \(Q=0\) at at least nine distinct nodes,
since \(D\) is nonzero affine. This is a real continuous-sign
argument, not a positivity assumption on the scalar masses.
In particular the low and next nonconstant input ranks on
all ten earlier donors of \(L\) are seven and nine.

## The last actual two reads

If the original low equations hold, the actual ninth and
tenth effective stages are denoted \(w,r\), with \(r\) the
last ordinary singleton before \(L\). At every low grade up
to five the cofactor degree is at most \(j-1\) at length \(j\),
because \(D P_{j-2}\) has that degree. For the original
one-large-child telescope, the paired terms after removing
the common \(K(X)=X(X-1)\) have degree at most seven and the
terminal bottom terms through grade five have degree at most
eight. All vanish in the actual ten-site leading-coefficient
rule. This is the same true rooted calculation as in the
[earlier full-fifth inverse](../erk12-f8-two-twins-aligned-last-contact),
with the appropriate two extra scalar sites. The true forward
size-six source space is \(H_F\subset KP_3\) of dimension
three. Only its top primitive of length six is unpaid.
The pure and defect representative tests not already in the
low input span are exactly
\[
 \begin{split}
 \sum_i\lambda_i h(1-T_i)(\mathcal LY^5)_i
      &=\int_0^1 h(X)((1-X)/a)^6/6\,dX,\\
 \sum_i\lambda_i h(1-T_i)(\mathcal L(Y^3H))_i&=0
                                      \qquad(h\in H_F).
 \end{split}
\]
They are true rooted conditions, since every genuine length-five
reverse input is a linear combination of the nine earned inputs
and the constant; the corresponding root contexts are obtained by
the actual unary and leaf-sibling operations. Old signed pairs cancel
from the sums and both endpoints have zero \(h\). Under the earlier
low equations this six-scalar system suffices through order twelve;
the note does not assert it has a real solution.

When the exact ranks on the eight and nine earlier distinct
donor labels are respectively \((7,8)\) and \((7,9)\) at
grades four/five, and the endpoint evaluations at \(a,w,r\)
are independent on the genuine \(H_F\), the row adjustments
are particularly simple. The one low-null direction at \(w\)
changes a nonzero line in the two high reads. The two actual
low-null directions at \(r\) can realize both high reads
independently. The three actual low-null directions at \(L\)
also realize both high reads, with one remaining direction
invisible at this grade. A row modification preserves all
lower word values at the later stages, since it only changes
the primitive on inputs outside the through-four space.
Each such change is multiplied by the actual corresponding
live scalar mass and the source evaluation \(h(1-T_i)\).
Consequently, once the full low ingress is paid, precisely
one high compatibility remains: for a nonzero \(h_*\) in
the common kernel of the \(a,r\) evaluations, its two missing
reads must lie in the one actual line supplied by the strict
\(w\) row. This is an ordinary \(2\times2\) determinant,
not a numerical dimension heuristic; the other two source
directions can be paid arbitrarily at \(r,L\).
There is no requirement to choose any clock from a previously
excluded final Jacobi contact.

## One exact diagnostic mesh, not a higher tableau

The replay uses the rational clock mesh displayed in the
order-nine control, but sets the slope to \(k=1/5\), **not**
the exact control's cubic slope. All twelve bare cardinal
moments, all genuine feature ranks and the three canonical
source-evaluation rank are exact. Fix \(b=3/4\) in the
forward canonical source. On this diagnostic the first seven
local donor matrices are column-full; the eight-, nine- and
ten-donor nonconstant ranks are \((7,8),(7,9),(7,9)\).
The literal fixed-mesh system has 55 actual nonorigin tap
unknowns and twelve polynomial coefficients. Its 70
original low equation rows have rank 61, augmented rank 62:
**this mesh and slope do not solve the higher low conditions.**
With the six original high rows the ranks are 66 and 67.
These are exact ranks for this stated sample and support the
conditional calculation; neither the sample's failure nor its
ranks are an exclusion over moving real meshes. No fitting
or evaluation of rooted conditions at a nonexistent solution
is used.

## Reproduce

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B physical_rank.py | cmp - physical_rank.log
sha256sum -c MANIFEST.sha256
~~~
Python 3 and SymPy with optional FLINT backing.
