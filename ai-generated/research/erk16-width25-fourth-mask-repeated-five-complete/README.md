# Width 25: complete original five-label fourth-mask exclusion with at most one repeat

Let \(K\) be a field with \(16!\ne0\). In the original strict
width-25 order-sixteen chart, suppose \(f_8=10,\ f_7\le8\),
\(f_5=5,\ f_6=6\), the fifth fit has positive rank, and the
blind rank is three. Suppose the contrast of the actual
degree-four/three generator earned by this single fifth
advance has exactly five numerical labels on at most six
physical rows. Then this chart is impossible. In particular
it cannot have an additional physical repeat on top of the
five labels. This is only an exclusion for the stated
full-eighth remainder, not a stage-floor theorem.

## 1. Literal physical input, not a compressed tableau

Section 4 of the
[lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
earns the very same generator in actual \(F_4\), full
blind compensation there, \(F_7\)-nullity at each original
live zero-seed site, and the physical origin as a contrast.
It already excludes exactly five physical contrast rows.
For six, take the actual four chronological choices
\(u,a,z,h\) of the
[repeated-contrast stops](../erk16-width25-fourth-mask-repeated-contrast-stops/README.md):
the first nonzero contrast clock, first outside \(\{0,u\}\),
last contrast clock, and latest clock different from \(z\),
respectively. Each of the six physically paid stopped
equations listed in that proof remains true, as do the six
global \(X(1-X)\)-weighted equations on \(qZ\), where \(Z\)
is the monic quartic of the four nonzero numerical labels.
The contrast values of \(q\) are nonzero, and no contrast
clock is one. Every stop is chronological, not numerically
ordered; the physical masks kill all relevant earlier or
later repeats individually.

The same repeated-contrast packet has already excluded
\(z=0\) and \(u=z\) in every paid field by exact univariate
resultant gcds. We therefore have distinct nonzero roots
\(u,z\) of \(Z\), both different from one. Put
\[
                     Z_2=Z/((X-u)(X-z)),\qquad v=1-z .
\]
This is an actual monic quadratic with two distinct
nonzero roots different from both \(u,z\). No identification
of its roots with \(a,h\) is required.

## 2. At least one actual inner stop is on \(Z_2\)

There is exactly one repeated clock among the six distinct
physical rows. If \(a\) is not a root of \(Z_2\), then
\(a=z\) because \(a\notin\{0,u\}\). The two other nonzero
clocks must occur after the first \(a\)-row and before the
last \(z\)-row. In particular those two \(z\)-rows are
physically different, and \(z\) is the unique repeat.

If \(h\) is not a root of \(Z_2\), then \(h=0\) or \(u\),
because \(h\ne z\). The physically latest \(h\)-row then
comes after the two other nonzero clocks, both distinct
from \(z\). Neither the physical origin nor the first
nonzero \(u\)-row can be this \(h\)-row. Thus the clock
\(h\in\{0,u\}\) itself is repeated. This is incompatible
with \(a=z\), which would have spent the only repeat on
\(z\notin\{0,u\}\). Therefore at least one of \(a,h\) is
a genuine root of \(Z_2\). The optional exact replay
checks all fifteen normalized six-row words with one repeat.

## 3. Existing paid algebra, one inner equation sufficient

For degree at most two of \(q\), the two left equations and
six global equations immediately give the
[all-paid weak-five low-degree contradiction](../erk16-paid-low-degree-weak-ports/README.md).
For degree three use the
[all-paid cubic contradiction](../erk16-paid-weak-five-cubic-reflected-exit/README.md)
on the two distinct actual outer roots \(u,z\) with nonzero
\(q(u),q(z)\).

For degree four, the original quartet of outer equations and
the six global equations are exactly the matrix equations
\(Mq=0,\ H(q)Z_2=0\), using the coefficients of the actual
quotient \(Z_2\). The derivation of these two equations uses
no extra identity on the roots of \(Z_2\). Thus the
[paid projection](../erk16-paid-weak-five-quartic-projection/README.md)
and the [integer hull](../erk16-paid-weak-five-quartic-parameter-hull/README.md)
leave only the three prime characteristics
\[
       151969,\qquad 90388477266463,\qquad 622290605501492615306086577.
\]
Their exact
[exceptional geometric-fibre replay](../erk16-paid-weak-five-quartic-exceptional-primes/README.md)
first solves the four outer and six global equations
**without** either inner test. For each prime it verifies
the unique geometric outer pair, one-dimensional \(q\)
and \(Z_2\) kernels, and the two *separate* gcds
\[
 \gcd\!\left(Z_2,\,T\mapsto I_{0,T}(X(X-u)q)\right)=1,\qquad
 \gcd\!\left(Z_2,\,T\mapsto I_{T,1}((1-X)(z-X)q)\right)=1.
\]
These are gcds of polynomials with paid coefficients over
the corresponding splitting field. They stay coprime on
any extension, and scaling a kernel generator does not
affect the obstruction. The second formula is exactly the
reflected primitive in the replay, with \(Y=1-X\) and
\(Y-v=z-X\).

By Section 2 at least one of those two primitives vanishes
at an actual root of \(Z_2\), using the forward stop at \(a\)
or the reverse stop at \(h\), respectively. Its corresponding
gcd is one, contradiction. In particular, one never assumes
that both exposed inner clocks are roots of \(Z_2\).
The published integer projection/hull and exact residue
gcds cover all paid characteristics, not just ordered fields.

## 4. Immediate original-tableau scope

For positive fit rank with \(f_5=5,\ f_6=6,\ f_7\le8\) and
blind rank three, the five-numerical-label chart at
\(|S|\ge8\) is entirely excluded: \(m\ge15\) seed rows,
and the three blind rows and terminal leave at most six
physical contrasts. This last inference is a physical
row count, not a rank substitution. The \(|S|=7\) case
can have more contrast rows and is not claimed here. Nor
are larger blind rank, six or seven numerical contrast
labels, or the double fifth advance excluded by this packet.

Run the optional finite chronology audit with
\(\texttt{python3 replay.py}\).
