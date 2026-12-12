# The moving-cubic Lobatto zero pair must have an origin before the third witness

**Scoped chronology.** In the genuine real ordinary lower triangular
twenty-stage order-fourteen ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
              =(12,14,15,16,18,19,20),\qquad f_5=3,
\]
let maximal clock-invariant \(U\subset M_4\) have dimension three,
with one-dimensional reflected-zero component physically supported
on exactly two rows. Suppose the true forward \(F_3\) is clock
noninvariant. Then the first scalar-live retained reflected-zero
row in the actual \(U\)-quotient must occur strictly before the
third distinct nonzero scalar-live retained witness.
Grade is rooted size minus one and \(M_j=\operatorname{Ann}E_{13-j}\).
The early-origin case, invariant cubic and unrestricted width twenty
are not excluded.

## 1. Pay the original no-origin cubic and count the remaining roles

The [fixed Lobatto hull theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-moving-cubic-lobatto/README.md)
gives exactly the two endpoints and six interior derivative roots
as the actual scalar-live retained numerical hull. This is a pooled
numerical statement; it does not reorder any row. In reflected
coordinates the proper labels are one and the six roots of
the shifted \(L'_7\), since the derivative roots are stable under
\(x\mapsto1-x\). The unique scalar-live retained zero is \(o\).

Suppose \(o\) is not strictly before the third distinct proper
retained witness. That proper witness is itself at a nonzero
clock, so there is no scalar-live retained zero through it.
This is precisely the condition of
[the first-zero proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-first-retained-cut/README.md#2-pay-the-hypotheses-at-the-actual-first-retained-event)
for transferring the small actual cubic and its slope to a core
with a reflected-zero part. In that transfer no assumption that
omitted raw origin weights vanish is made. The original
[third-slope calculation, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-proper-core-third-slope/README.md#2-the-denominator-is-earned-and-the-third-label-is-actual)
uses just the genuine retained history after its separate
proper-support first-origin sensor. Accordingly the first
three actual proper retained labels \(a,b,t\), in their
unrescaled reflected clocks, satisfy
\[
  S P^2+(27P-12S^2)Q=0,\qquad
  S=a+b+t,\quad P=ab+at+bt,\quad Q=abt .
\tag{1}
\]
In particular this applies when any of the three proper
clocks is the reflected endpoint one: its nonzero and
distinctness properties pay the same clock divisions.
The relation is symmetric, so the chronology does not
single out an ordering in the finite role check.

The
[existing degree-five interior table](../dirk14-width-twenty-low-nineteen-fourth-double-three-proper-core-invariant-third-complete/README.md#3-the-genuine-six-tap-payment-and-the-omitted-zero-test)
checks (1) on all \(\binom63=20\) unordered triples of
the six interior roots; its algebraic root test uses no
core-support or pivot chronology premise once (1) is
paid. The only triples not checked by that table include
the endpoint one and two distinct interior roots, exactly
\(\binom62=15\) possibilities. No reflected-zero role can
occur among the three proper witnesses.

## 2. Exact endpoint replay

The fixed interior polynomial \(L'_7/56\) has increasing
coefficients \((1,-27,225,-825,1485,-1287,429)\) and unit
leading coefficient at \(107\). At a place above \(107\)
of the splitting field, all its actual roots are integral
by its monic normalization. The replay verifies six
distinct roots of its full-degree reduction, over
\(\mathbb F_{107}[\sqrt2]\), and that the endpoint one
is not a root. Thus the monic factorization reduces
without collision and maps the two actual distinct
interior labels at that place to two distinct members
of the six. No labeling by real order is imposed.
The endpoints and all coefficients of (1) are integral.

The code checks exactly the fifteen unordered pairs of
these six roots. In addition to (1) it evaluates its
independent expanded form for endpoint one:
\[
       R^2(R+1)+(-10R^2+5R-12)L+(R+28)L^2,\qquad
       R=a+b,\quad L=ab ,
\]
where \(a,b\) here denote the two interior labels in any
order. Both values agree at every role and none is zero.
The literal source receipt has empty stderr and the
arithmetic stdout is in `expected.txt`.
The cap is twenty seconds and there are no other
residue or parameter scans. Together with the twenty
already verified interior triples this contradicts
(1) for the entire no-early-origin branch.

The true earlier \(o\) placement thus remains the only
one compatible with this moving-cubic necessary filter.
No conclusion is made about an earlier \(o\) itself.
