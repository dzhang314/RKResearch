# Four base-fixed f95 groups: universal projective pair support

**Source only, unrun.** The [verified f95 ground type](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f95-ground-orbit-preflight/RECEIPT.md)
has relative septic factor degrees \((1,1,2,3)\). This is only
the degree-95 good residue component at 19 in the fixed
earlier-ghost, all-live, first-weighted-fourth real DIRK14
width-20 chart. Assemble **only the four base-fixed groups**
\((r,\tau)\), without reading any other parameter, displaying
a relative splitting field, selecting a root of a quadratic
or cubic, or using the actual fifth companion. This test
does not exclude f95, even if its pair budget saturates.

## 1. Four groups in the base

The pinned degree-95 parameter polynomial is irreducible, and
the exact archival \(W_t\) and \(X^q\bmod W_t\) are read into
that one base field, \(q=19^{95}\). Verify the monic Jacobi
formula for \(W_t\). Composing the pinned Frobenius value gives
\(X^{q^2}\) and \(X^{q^3}\) in its monic quotient. Recover the
monic degree-two product of linear factors as
\(\gcd(W_t,X^q-X)\). Divide it out of
\(\gcd(W_t,X^{q^2}-X)\) to obtain the irreducible quadratic;
the remaining monic factor is the cubic. Check their exact
product, squarefreeness, coprimality and Frobenius degree
certificates. The two fixed clocks are calculated from the
split quadratic of linear factors and verified as distinct
nonzero roots. This does not split either higher factor.
No other field than the degree-95 parameter field is
constructed.

A base-fixed group needs fixed fourth clock \(r\), together
with a Frobenius-invariant three-element early set not containing
\(r\). For either fixed \(r\), the early cubic can be the whole
irreducible cubic, or the product of the other fixed clock's
linear factor and the irreducible quadratic. These are all
four groups. They are disjoint sets of roles, each accounting
for three choices of distinguished third clock within its
unordered early triple. The prior full count is 140 groups
and 420 roles; this test handles only those fixed groups
directly.

## 2. Exact symmetric grouped pair, before choosing the third

Let \(B=k[S]/\tau(S)\) be the formal rank-three early algebra.
For its coordinate \(s\), let \(P_s(X)=\tau(X)/(X-s)\), the
monic synthetic quotient in \(B[X]\). The
[original pair formulas](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md)
give the ordinary \(S_s(D)\), \(V_s(D)\) and first-adjoint
cubic when treating \(u=s\) and the other two early labels as
the roots of \(P_s\). All occurrences of their sum, product
and the quadratic \((rx-a)(rx-b)\) are given by \(P_s\).
Thus the marked cubic is the coefficient
\begin{equation}
  M(D)\coloneqq [Z]\operatorname{Norm}_{B/k}
             (V_s(D)+Z\,s S_s(D)).
\end{equation}
After splitting the formal algebra, the norm is the product
over all three early roots, so the displayed coefficient is
exactly the original marked sum. Compute this coefficient by
a \(3\times3\) multiplication determinant, and verify it
against
\(\operatorname{Tr}(sS_s\operatorname{adj}(V_s))\), where the
adjugate of multiplication by \(V_s\) is multiplication by
\(V_s^2-\operatorname{Tr}(V_s)V_s+
 [\operatorname{Tr}(V_s)^2-\operatorname{Tr}(V_s^2)]/2\).
This is a determinant differential identity even when
\(V_s\) is singular, not division by \(V_s\).

The \(\widehat A_j\) moments are computed directly and checked
against the Jacobi-moment coefficient expression for
\(\int_0^1 x^{j+1}\tau(rx)\,dx\). The selected \(\widehat S_s\)
uses \(\int_0^1 \widehat\ell(x)x(x-1)P_s(rx)\,dx\).
In the same formal basis \(1,s,s^2\) this gives the three
projected original first-adjoint polynomials \(F_0,F_1,F_2\).
Also compute the actual guard \(D\,\widehat\Delta\,S_s
\operatorname{Norm}(V_s)\) in this basis. Reconstruct each
polynomial in \(D\) from samples \(0,\ldots,7\), using the
nominal degree caps 3 for the pair, 6 for the guard, and
check every extra sample. Only fixed integers invertible
at 19 occur in the interpolation and definite integrals.
The diagonal remains formal and all guard-zero and
infinity cases are retained.

## 3. Shared homogeneous support gives only a lower order charge

The universal shared projective gcd is the common divisor
of the four padded binary cubics \(M,F_0,F_1,F_2\).
The formal Vandermonde at the three distinct early roots
proves that this is exactly the divisor common to \(M\)
and all three projected-to-root choices of \(F\). Keep the
finite gcd \(g\) with its multiplicities, and separately the
common infinity multiplicity \(\min(3-\deg H)\) over the
nonzero forms \(H=M,F_0,F_1,F_2\). A zero projected form
does not enter that minimum. If \(M\) were identically zero,
each role in this group would have corank at least three,
costing nine formal orders and violating the exact total six;
that case stops as a consistency diagnostic.

For the finite radical of \(g\), compute the norm of the
actual guard in \(B\) by its multiplication determinant
modulo the radical. Where the norm is a unit, all three guards
are units. A factor where the norm vanishes is recorded as
**possible guard zero in some slot**; do not infer a zero in
every slot and do not drop any such finite point. A possible
common infinity is kept separately, with no evaluation of
an affine guard there.

If the universal projective gcd has degree \(d\), each of
the three roles has a projective divisor of degree **at
least** \(d\). This charges at least \(3d\) in the exact
six-order budget for the formal parameter determinants:
projective gcd degree lower-bounds Sylvester corank from
below in the relevant roles, and corank lower-bounds
determinant order by constant row elimination. Neither
the charge nor an observed degree of shared support is
the full pair valuation in an unsaturated case. A group
with no universal divisor could still contain vanishing
individual pairs. Do not infer any other pair nonvanishing
from an unsaturated partial ledger.

If the sum of the disjoint fixed-group charges reaches six,
then and only then all positively charged groups exhaust the
total. Their shared supports are the full pair supports and
every other pair is nonvanishing by budget, with either one
degree-two group or two degree-one groups. The computation can
stop as soon as it pays six, since further groups cannot then
supply any positive order. It does **not** remove the surviving
projective points, and does not exclude f95. If the charges
do not exhaust six after all four groups, preserve every
untested pair possibility and the exact projected data.

## 4. Bounded source-only ingress

Two exact published parents. One proposed **20-second** process,
one native base field of degree 95, no relative extension,
at most four group checks and eight samples each, no
individual role matrix scan, fifth companion, jet or lift.
The canonical raw support degree 594 and the separately
joined residue degree 570 retain their exact prior hashes and
the selected multiplicity-six factor; no new residue support
is deleted by this test. No arithmetic has run.

~~~sh
sha256sum -c SHA256SUMS
bash fixed95.sh
~~~
