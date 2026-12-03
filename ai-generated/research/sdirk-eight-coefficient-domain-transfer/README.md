# Strict SDIRK8 over rings and in almost all prime characteristics

The minimum order-eight stage count is **11 over the reals**. The
lower bound of 11 also holds in every nonzero characteristic-zero
commutative unital ring, with no unit hypothesis on the common
diagonal. In any characteristic it holds if the common diagonal is a
nonunit. In positive characteristic there are only finitely many
possible exceptional primes for the lower bound; this proof does not
compute them or assert that there are any.

## Reduction to fields

The coefficient maps used here are unital. Lower triangularity, a
common diagonal, and the factorial-cleared tree equations are
preserved by every such map. In particular the limiting diagonal
may vanish without changing the prescribed order.

If the diagonal is a nonunit, take a maximal ideal containing it.
The reduced method is explicit, so the
[universal Lean ERK8 floor](../erk8-universal-native-floor/README.md)
requires at least 11 stages over the residue field. This argument
works also when the common diagonal is zero.

Now let the original ring have characteristic zero. Localizing at
all nonzero integers gives a nonzero ring: otherwise one of those
integers would kill its original unit. Any maximal residue field of
that localization has characteristic zero. If the common diagonal
reduces to zero, use the explicit floor. If it is nonzero, use the
[characteristic-zero strict SDIRK8 exclusion](../sdirk-eight-width-ten-no-positive-diagonal-valuation-at-786433/README.md).
This proves the lower bound even for rings with zero divisors or
integer torsion away from the unit.

## The finite exceptional-characteristic set

Let \(B\) be the quotient of the integer polynomial ring in the
ten-stage strict lower entries, ten output weights and one common
diagonal parameter, by the cleared order conditions through eight.
A method with fewer than ten stages gives a ten-stage one by padding
with uncoupled stages of the same diagonal and zero output weight.
Using the common-diagonal equations rather than adjoining its inverse
does not enlarge the solution set over nonzero rings: the preceding
nonunit argument excludes those solutions at width ten.

By the characteristic-zero lower bound \(B\otimes_{\mathbb Z}\mathbb Q=0\);
otherwise a maximal residue field would give a forbidden tableau.
Consequently \(B\) has finite characteristic. Write \(N\) for the
positive generator of \(\ker(\mathbb Z\to B)\), with \(N=1\) if
\(B\) is zero. Any nonzero ring giving a ten-stage solution has
positive characteristic dividing \(N\). Also \(\gcd(N,8!)=1\),
since the order-eight chain equation makes \(8!\) a unit in \(B\).

Conversely, for any divisor \(d>1\) of \(N\), the ring \(B/dB\) has
characteristic exactly \(d\) and carries the universal tableau.
Indeed, if an integer \(e\) belongs to \(dB\), then \((N/d)e=0\) in
\(B\), so \(N\mid (N/d)e\) and \(d\mid e\). In particular for a prime
\(\ell\mid N\), a maximal quotient of \(B/\ell B\) gives a tableau
over a finite extension of \(\mathbb F_\ell\) by Zariski's lemma.
Thus a prime characteristic admits a ten-stage method over some
field exactly when the prime divides \(N\). This is a
characterization, not a computation of \(N\).

## The eleven-stage upper bound after reduction

The [Lean real witness](../../lean/evidence/reviewed-native-sdirk118-witness-20261125/README.md)
has a [coefficient field](../../upper-bounds/real-algebraic/sdirk11_order8_literal_coefficient_field_20261125.md)
of degree at most 12 over \(\mathbb Q\). Outside the finitely many
primes dividing the denominators of its entries or of its inverse
diagonal, the tableau reduces at any prime of that number field over
\(\ell\). The residue degree is at most 12. Exclude also the finitely
many primes dividing \(N\). The resulting field then has exact minimum
11. The method has **exact order eight**: the diagonal remains a
unit and the [order-nine floor of 13](../../lean/RKCert/SDIRKStageFloor.lean)
over fields rules out order nine. Thus every algebraically closed
field has minimum 11 in characteristic zero and in all but finitely
many positive characteristics.

At an unramified good prime the same coefficients give a witness
over the corresponding unramified local field, its integer ring,
and its prime-power quotients. For the quotients the lower bound and
the failure of order nine already follow by reduction to the residue
field; the local field and its integer ring have the characteristic-zero
lower bound.

There is a set of rational primes of natural density at least \(1/12\)
where the witness already reduces to the prime field. Indeed, for a
coefficient field of degree \(n\le12\), the Galois group of its normal
closure acts transitively on the \(n\) embeddings. The mean number of
fixed embeddings is one, and any element has at most \(n\), so at least
a fraction \(1/n\) of the elements have a fixed point. By Chebotarev
and the correspondence between Frobenius cycles and residue degrees,
outside the finitely many bad primes this gives a degree-one place
and the prime-field and \(\ell\)-adic witnesses. This is a lower bound
on the density supplied by this witness, not a classification of all
prime fields.

These transfers are written mathematics. They use the existing native
explicit lower bound and eleven-stage witness; they do not claim a new
end-to-end Lean proof of the strict SDIRK8 lower bound.
