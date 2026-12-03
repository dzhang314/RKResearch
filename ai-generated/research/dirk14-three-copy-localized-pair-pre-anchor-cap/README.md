# Positive integral cap for the localized repeated-pair DIRK14 fold

This rules out promotion to ordinary order fourteen in the
[original twenty-stage repeated-pair fold](../dirk14-twenty-repeated-pair-gates/README.md)
with its live low \(\lambda\) and cubic \(C\) coefficients.
It uses a signed local vertical \(G\) and an independent
diffuse \(H\). It is **not** an exclusion of arbitrary
twenty-stage DIRK14 tableaux, and it leaves the exact
order-thirteen witness of that fold unchanged.

## A version of the pre-anchor gate for arbitrary physical marks

Retain a real restored three-copy fold with physical reverse
clock \(X=1-c\), three old copy nodes at \(1,a,b\), degree
thirteen full scalar quadrature, and the true old size-seven
residual space \(U=BP_3\) on new coordinates for
\(B=(X-1)(X-a)(X-b)\). Let \(M\) be the actual lower triangular
reverse transpose, \(w\) the physical new weights and
\(D_j=M(wX^j)-wJX^j\), \(0\le j\le6\); \(J\) integrates
from zero. Require \(D_j\perp U\) and no output weights
on other old coordinates. There are \(n\) physical new rows,
including a unique reverse-zero row, and the final reverse
clock \(z\) is distinct from the three old copies (it need
not be distinct from all new clocks).

Put \(C_4=B(X)(X-z)\). Suppose a physical weighted input
space \(W\) satisfies the following conditions:

1. Its origin coordinate is zero, and restriction to the
   first \(n-1\) physical rows is injective on \(W\).
2. \(W\) annihilates every evaluation of \(C_4P_3\).
3. \(MW\) annihilates \(U\).

Then \(n\ge8+\dim W\). In particular a live five-direction
space requires at least thirteen physical new rows.

To see this, if \(n<8+\dim W\), restrict \(wP_6\) and \(W\)
to the first \(n-1\) physical rows. A dimension relation
gives \(wp=f\) there for some \(p\in P_6,f\in W\) not both
zero. Injectivity on \(W\) implies \(p\ne0\). At origin
the relation gives \(p(0)=0\) when that weight is live;
if the weight is zero, replace the automatic zero equation
with \(p(0)=0\) before applying the dimension count.
The two cancellations from the
[three-copy integral proof](../dirk14-three-copy-distinct-pre-anchor-rank/README.md)
now give
\[
       \int_0^1 p C_4 P_3=0,\qquad
       \int_0^1 (Jp) C_4 P_2=0 .
\]
For the first, the last row and all old copy rows are
killed by \(C_4\), and by hypothesis \(W\) kills the
remaining evaluations. For the second, the original
difference \(wp-f\) is supported only at the last physical
row, where the test \(C_4P_2\subset U\) is zero. Causality
preserves that one-coordinate support under \(M\), so the
two true annihilations leave only the integral. Both tests
use ordinary degree at most thirteen. Integration by
parts with the primitive of \(C_4q\) from \(1\), \(q\in P_2\),
then gives \(\int p(X-1)P_2=0\). This uses the invertible
remainder map modulo \(C_4\) from that proof (determinant
the square of the four-site Vandermonde divided by 5040).
Writing \(p=Xs\), the two tests make \(s\) orthogonal to
\(P_2+(X-a)(X-b)(X-z)P_3=P_6\) for the positive density
\(X(1-X)\). Its strictly positive square is a
contradiction. No positivity of a signed scalar or
marked component appears.

## Application to the original local vertical and diffuse flag

In the named twenty-stage fold there are eight genuine
old rows and twelve actual new rows, with one repeated
proper pair and ten proper numerical sites off the old
copies. The scalar rule and restored \(U=BP_3\) are those
of that exact construction. Use \(Y=X/s\) for the true
nonzero normalizing scale. The physical \(G\) is nonzero
and supported on the two copies of one label, with
opposite values, so it kills every scalar-clock
evaluation. The pooled \(H\) law is
\[
 B(x)\sum_{i:X_i=x}H_i=K\,U_0(x)/L'(x)
\]
on the ten proper sites, with \(L\) their monic hull,
\(K\ne0\), and \(U_0\) a nonzero affine polynomial.
This is the original scalar-cardinal law; its real
constant or affine factor may vanish at one numerical
label. It does not tie the two actual \(H\) coordinates
at the repeated site. Both \(G\) and \(H\) vanish at
the origin. Use the physical space
\[
                          W=\langle G\rangle + H P_3 .
\]
Its restriction to the first eleven physical rows
is injective. At least eight singleton proper labels
remain in that prefix, and at most one of them has
\(H=0\) by the nonzero affine law. Thus a cubic
multiplier of \(H\) vanishing there must be zero.
At least one nonzero coordinate of \(G\) remains even
if the last row is a copy of the pair. This proves
injectivity and dimension five without merging a
physical coordinate. The space kills \(C_4P_3\): for
\(G\) use the true vertical cancellation, and for
\(HP_3\) the pooled leading-cardinal numerator has
degree at most \(1+3+1+3=8\) after removing \(B\).

Finally, ordinary order fourteen forces \(MW\perp U\)
from the actual read list in the original fold:

* \(MG,MH,M(YH)\) are already combinations of the
  vertical \(G\) and scalar multiples of \(H\) of
  sufficiently low degree, by the three original
  marked reads. They kill \(U=BP_3\).
* The original \(D_3\) is a nonzero scale times
  \(3G/2+\lambda H\); its order-fourteen tests on an
  extension of a size-seven input with up to two
  extra leaves pay \(M(Y^2H)\perp U\). Indeed the
  polynomial remainder lies in \(BP_6\) and is killed
  by both terms; use a linear combination of leaf
  tests for \(Y^2\), and the true \(Y^2G=G\).
  Here \(\lambda\ne0\).
* The original \(D_5\) is a nonzero scale times
  \(2G+HC\), with \(C\) the cubic read numerator from
  that fold. Its order-fourteen test on the simple
  extension of a size-seven input pays \(M(Y^3H)\perp U\):
  the \(BP_4\) remainder is killed by \(HC\), and the
  lower \(H\) modes were just paid. Here \([Y^3]C\ne0\).

All these uses of \(D_j\) are of original tree tests
and use the same literal primitive transfer in the cited
fold; they do not presume an order-fourteen weighted
polynomial approximation. The \(D_6\) annihilation on
\(U\) likewise follows directly from order fourteen on
size-seven inputs. The generalized pre-anchor gate now
contradicts \(n=12\). At \(n=13\) its dimension count
does not contradict the existing width-21 witnesses.

The guarded original \(\lambda,[Y^3]C\) scope is essential
to this application of the gate. A different marked-output
rank, additional repeated or zero-pooled directions,
changed old decoder rank, or unrestricted width-twenty
tableau is not covered.

## Replay

Checks the canonical sources, actual component restriction
on an exact signed pair, and the scalar and original
tree-grade budgets. The analytic positivity proof is
the displayed argument, not a finite numerical search.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
