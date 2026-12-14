# Two palm tests and one denominator split for orders 13–20

The shorter [projected pairs](verify_projected_pair.py) give the following
**exact** ERK upper bounds over every nonzero commutative ring \(R\)
inverting \(p!\) that receives a unital map from a commutative clean ring.
Only the target needs to invert \(p!\).

| Order \(p\) | Stages | \(g=\gcd(D_1,D_2)\) | Least \(k\) with \(g\mid(p!)^k\) | Unpaid primes \((q,r)\) |
|---:|---:|---:|---:|---:|
| 13 | 28 | 75518194752000000 | 3 | 23, 73 |
| 14 | 31 | 274611617280000 | 2 | 131, 73 |
| 15 | 37 | 1306887671100211200000 | 3 | 19, 17 |
| 16 | 43 | 475003403534499840000000 | 3 | 17, 19 |
| 17 | 49 | 38279408032847036030976000000000 | 4 | 23, 37 |
| 18 | 56 | 24292701251614465173504000000000 | 4 | 29, 19 |
| 19 | 63 | 46107710399190856669349031936000000000 | 3 | 29, 23 |
| 20 | 69 | 825697703526413387648090112000000000 | 4 | 37, 59 |

This includes all admissible local rings, arbitrary products of local
rings, rings of Krull dimension zero and their algebras. It also includes
every admissible ring of positive characteristic \(n\): the source
\(\mathbb Z/n\mathbb Z\) is a finite product of local rings by CRT.
For the dimension-zero implication see the [existing proof](../erk10-sixteen-rational-portfolio/CLEAN-RINGS.md).

## Why the order stays exact

The existing [replay](verify_projected_pair.py) checks the rooted
identities through \(p\). To exclude order \(p+1\), use the same two
trees for both grids at every order. With \(C=\operatorname{diag}(A\mathbf1)\),
the normalized defect for a bush with \(j\) leaves under \(p-j\)
unary extensions is
\[
 P_j\coloneqq\frac{(p+1)!}{j!}\,\mathbf b^\mathsf{T}\!A^{p-j}C^j\mathbf1-1 .
\tag{1}
\]
The factorial ratio is an integer. On **each** of the sixteen tableaux,
the reduced numerators of \(P_4,P_8\) are coprime. The values need not
agree between grids. For example, at order 13, grid 1,
\[
 P_4=74741/180,\quad P_8=1401988933/12899450880,\quad
 85866077520P_4-328045935329280P_8=1 .
\]
Indeed, if \(P_j=n_j/d_j\) then \(d_jP_j=n_j\) holds over the
coefficient localization, and integer Bézout gives the identity with
right side one. This proof needs no inverse of \((p+1)!\).
Even \(P_0,P_2\) suffice after inverting \(p!\): the numerator gcd is
1 except for 7 at order 14, 572 at order 15, and 13 on the first
order-18 grid. The two tests witness failure at the next grade, not
sufficiency for the earlier grades.

## When the two literals can be assembled

Let \(D_i\) be the least common coefficient denominator of grid \(i\).
The exact criterion for choosing the literals on complementary factors is
\[
 \exists e\in R:\quad e^2=e,\qquad D_1\mid e,\qquad D_2\mid(1-e).
\]
Indeed, \(D_1\mid e\) says precisely that \(D_1\) is invertible in
\(eR\): multiply any partial inverse by \(e\) to support it there.
Likewise for the other factor. Assemble the entries in the same stage
slots via \(R\cong eR\times(1-e)R\), ignoring zero factors.
Triangularity, order through \(p\), and the Bézout identity for
\(P_4,P_8\) all hold componentwise, with the coefficients of the
identity assembled in the same way. They survive **any** unital map
to a nonzero ring, including a noninjective map.

For a clean source \(B\), use the coprime integers \(a=D_1/g,b=D_2/g\).
Write \(xa+yb=1\) over the integers. Cleanness means we can write
\(xa=u+h\) in \(B\), where \(u\) is a unit and \(h^2=h\).
Then \(a\mid1-h\) and \(b\mid h\), by multiplication by \(1-h\)
and \(h\), respectively. Map into \(R\) and take \(e\) to be the
image of \(1-h\). Since \(g\) is a unit in \(R\), this gives the
required split.

The last table column supplies a sharp limitation on this argument:
\(q,r>p\) are distinct primes dividing \(D_1,D_2\), respectively.
The subring of \(\mathbb Q\) with denominators prime to \(qr\) inverts
\(p!\) but neither \(D_i\). It is a domain, so its only idempotents
are 0 and 1. Thus even two maximal ideals can obstruct this selection.
This is **not** a nonexistence result for other tableaux of the same width.

## A separate scalar question: demanding the same defect one

For the two shorter grids of a given order, how small a degree of
forcing permits a **single** test \(y'=y+f(t)\) whose normalized
grade-\(p+1\) defect is **exactly one on both**, with initial value
and forcing coefficients in \(U=\mathbb Z[1/p!]\)?
The minimum degree is **2 at orders 13–15 and 6 at orders 16–20**.
This is stronger than requiring a nonzero defect on each grid.

Over the rationals, take \(y(0)=\alpha_0\) and
\(f(t)=\sum_{j\ge1}\alpha_j t^j/j!\). Substituting into the linear
stage equations, the numerical minus exact coefficient of \(h^{p+1}\),
multiplied by \((p+1)!\), is \(\sum_j\alpha_j P_j\).
A constant forcing gives the same defect as the initial value, and
\(P_1=P_0\). The polynomial identity, not an unscaled Taylor series,
transfers to the allowed rings.

For a list of indices, multiply the two rational defect rows by the
same positive common denominator \(L\), obtaining integer rows \(a,b\).
Let \(d\) be \(a-b\) divided by the gcd of its entries when nonzero.
The integer kernel of \(d\) is generated by \(d_j e_i-d_i e_j\):
choose \(z\) with \(d z=1\) and write any kernel vector \(v\) as
\(\sum_{i,j} v_i z_j(d_j e_i-d_i e_j)\). For zero difference use
the coordinate vectors. Let \(G\) be the gcd of the values of \(a\)
on those generators. The least positive integer obtainable as a common
defect with integer coefficients is \(G/\gcd(G,L)\), since an integer
target \(m\) is attainable exactly when \(G\mid Lm\).
Consequently defect one over \(U\) is attainable exactly when this
least integer divides a power of \(p!\). The replay constructs a
solution using only indices \(0,2\) or \(0,2,6\), respectively, and
checks an unpaid factor using **all** indices below each stated degree.

## Replay and status

Run `python -B verify_palm_transport.py` for the pairs. Add `--details`
for rational defects, Bézout coefficients and common scalar tests.
Add `--uniform` to check both palm pairs also on the ten single
factorial-unit tableaux of orders 11–20, including the
[22-stage](../erk11-twenty-two-shared-origin/README.md) and
[24-stage](../erk12-twenty-four-forward-alias/README.md) improvements.
This lightweight check does not replace the full rooted replay.

The [generic Lean results](../../lean/RKCert/ReviewedNative/RobustExplicitPair.lean)
include exactness from two integer receipts, clean-ring gluing and
arbitrary base change. The high-order pair calculations and the argument
here are exact arithmetic and mathematics, not native Lean certificates.
