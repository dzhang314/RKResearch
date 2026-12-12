# Ground-only f95 type and exact Frobenius period budget

**Source only, unrun.** This opens only the remaining degree-95
good residue factor at 19 in the fixed earlier-ghost, all-live,
first-weighted-fourth real DIRK14 width-20 chart. It reads the
published [f12 closure](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-shared-ordinary-fifth/RECEIPT.md)
and the [f12 ground arrays](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight/RECEIPT.md).
No pair, fifth companion, new field, jet, or valuation test is
implemented. No residue factor is removed by this preflight.

## 1. Recover the exact factor and preserve both ledgers

After f12, the canonical raw residual is monic of degree 594
and includes the separate 24-degree prime-field mass.
Only when joined with the separately verified prime-field
place theorem does it reduce to degree 570. Verify both
exact arrays and their disjoint factorization against the
two pinned receipts. The joined polynomial \(J\) is the
sixth power of the selected monic factor:
\begin{equation}
       f\coloneqq J/\gcd(J,J'),\qquad J=f^6,\qquad \deg f=95 .
\end{equation}
Check every equality rather than inferring multiplicities
from a derivative alone. The independent Frobenius
irreducibility check uses \(T^{19^{95}}=T\bmod f\) and
gcd 1 with the corresponding expressions at indices
\(5,19\), the two proper prime-divisor indices of 95.
The exact raw and joined complements remain 594 and 570,
respectively. The selected factor's multiplicity **six**
is carried into the orbit budget below.

## 2. One ground algebra, no splitting extension

Construct the actual monic septic
\(W_t(X)=[J_7(X)+tJ_6(X)]/6435\) over the coefficient
quotient \(\mathbb F_{19}[T]/f\), from the previously
verified exact integer generator. Each coefficient is
represented by an ordinary ground polynomial of degree
at most 94; no native degree-95 field object is made.
Use monotone monic reduction against \(W_t\) and division-free
pseudo-remainder gcd degrees. The nonzero leading coefficient
in each pseudo-remainder is a unit in the already verified
quotient field, but it is not inverted numerically. Check
the deliberate good-hull hypotheses, degree seven, nonzero
constant and no repeated root.

With \(q=19^{95}\), check \(X^q\bmod W_t\) by binary
power and independently by 95 semilinear 19-power steps
(raise the coefficients to the 19th power modulo \(f\)
and substitute \(X^{19}\bmod W_t\)). Since all coefficients
are fixed by relative \(q\)-Frobenius, successive composition
with this single \(X^q\) remainder gives every
\(X^{q^j}\bmod W_t\) for \(j=1,\ldots,7\). The relative
cycle degrees follow by subtraction of proper divisors
from the gcd-degree sequence. Check the induced complete
relative period as well. This reads the type without
factoring the septic or constructing any of its roots.

## 3. Exact index group returns and possible order shapes

Represent relative Frobenius by a canonical permutation
with the certified cycle lengths. This is only an abstract
index permutation, not a choice or ordering of actual
hull roots. Form the \(140\) groups \((r,\{a,b,u\})\) and
the \(420\) roles \((r,u;\{a,b\})\). For a group of period
\(L\), the \(L\)-th iterate fixes \(r\) and acts on the
early triple. Its early return cycles of lengths \(\ell\)
give the role periods \(L\ell\), one orbit for each such
cycle. Check those derived counts against a wholly
independent partition of the 420 labeled roles.
Absolute parameter conjugation preserves the same type,
so these are the counts at every residue root of \(f\).

The exact sextic multiplicity and the earlier S1 split
give possible formal orders satisfying
\[
  \sum_{\text{vanishing role orbits }O}|O|\mu_O=6,\quad
   \mu_O\ge 1,\quad \sum_{\text{vanishing }O}|O|\ge2 .
\]
Here \(\mu_O\) is the order of the **role determinant as a
function of the formal parameter**. This is not the order
of a diagonal root of a pair. Enumerate all possible
\((|O|,\mu_O)\) multisets within the orbit-period census.
There are at most 108 even allowing ordering and removing
the orbit-count restrictions: by total prices \(n\le6\),
the ordered count obeys \(a(0)=1\) and
\(a(n)=\sum_{j=1}^n d(j)a(n-j)\), where \(d(j)\) counts
the divisors of \(j\), and \(a(6)=108\). Only possibilities
are reported, never observed pair valuations. A 5- or 7-cycle
is inconsistent with the six-order mass because every role
period is then a multiple of 5 or 7 respectively. An empty
shape list or such a type is a consistency diagnostic after
keeping the exact factor and polynomial arrays, not a license
to delete the residue component.

## 4. What the type can enable later, including infinity

For two nonzero **padded homogeneous cubics** the degree of
their projective gcd equals the Sylvester corank: finite gcd
degree plus the common infinity multiplicity
\(\min(3-\deg M,3-\deg F)\). In case exactly one form is zero,
use the other entire cubic and corank three; if both are
identically zero, the Sylvester matrix has rank zero and
the whole projective line remains. By constant row elimination
on formal parameter power series, the corank is only a **lower
bound** on \(\mu_O\), not equality in general. The guard
normalization factors are clock units on the good grid, so
do not change this local order. Neither finite diagonal
integrality nor a reduced diagonal guard enters the lower
bound. A shared projective degree-\(d\) divisor for all three
third choices in a group orbit of length \(L\) would cost at
least \(3Ld\) formal orders. In particular a shared quadratic
can saturate only from a base-fixed group, and a shared linear
divisor in a length-two group would also saturate. These are
possible next tests, not tests done here. Any infinity or
finite guard-zero component belongs in such a later test.

## 5. Strict entry-point scope

One proposed **15-second** process, three actual endpoint pins.
The preflight shares the exact ground coefficient and pseudo-
remainder methods from the verified f12 source, and extracts the exact
integer generator from the directly pinned f11 source. The
product cap is adjusted for the degree-95 case.
One degree-95 ground quotient, one degree-seven monic septic,
at most 1700 bounded residue products, no native extension,
no root finding, no pair or fifth formula and no arithmetic
on another parameter. Index-only orbit bookkeeping has 140
group slots and 420 role slots. No arithmetic from this source
has run.

~~~sh
sha256sum -c SHA256SUMS
bash preflight95.sh
~~~
