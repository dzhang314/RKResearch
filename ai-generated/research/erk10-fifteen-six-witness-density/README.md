# Six fixed fifteen-stage ERK10 witnesses: residue-field coverage

Adding the [dyadic literal](../erk10-fifteen-q2/README.md) and the new
[non-origin \(\tau\)-centered literal](../erk10-fifteen-nonorigin-center/README.md)
to the [earlier four fixed tableaux](../erk10-fifteen-prime-density/FOUR-WITNESSES.md)
gives the following **exact natural densities for those six fixed witnesses**.
They are lower bounds for the availability of *arbitrary* fifteen-stage
methods, not densities of unrestricted existence or exclusions outside the
portfolio. There is no change to the real or rational stage intervals.

| Field at rational prime \(p\) | Exact covered density | Approx. |
|:---|:---|---:|
| \(\mathbb F_p\) | \(570418511459699104540537/698074267791076098048000\) | 81.7131554304% |
| \(\mathbb F_{p^2}\) | \(56141571850321/56184274944000\) | 99.9239945808% |
| \(\mathbb F_{p^3}\) | \(42144451477335450637/45598946227126272000\) | 92.4241785488% |
| \(\mathbb F_{p^4}\) | \(1\) | 100% |

We discard a finite bad set before applying the fixed-embedding test, including ramification,
nonintegral coefficients, collisions of embeddings under reduction, and
nonunit next-order defects. The "specified degree" criterion is not the
same as the least usable degree. The exact transcript also gives the least
usable degree distribution, approximately \(81.7131554304\%\),
\(18.2108391504\%\), \(0.0657908962\%\), \(0.0102145229\%\).

## The two new normal closures

For the \(\tau\)-centered witness let \(C\) be its monic cubic,
\(H_i,H_h\) the inner and head discriminants in \(\mathbb Q[\tau]/(C)\),
and \(L\) the splitting field of \(C\). Irreducibility modulo \(13\)
and a nonsquare discriminant give \(S_3\) on the three roots \(\tau_j\).
The normal closure is obtained by adjoining the square roots of
\(H_i(\tau_j)\) and \(H_h(\tau_j)\), for all \(j=1,2,3\).

At \(62057\), the cubic and both radicands have integral coefficients
and the cubic discriminant is a unit. The reduced gcd of \(C\) with
\(H_i\) is the linear polynomial with root \(37768\); that with \(H_h\)
is one. The respective rational norms have valuations \(1,0\).
Thus at a place of the unramified cubic splitting field exactly one
inner conjugate radicand has valuation one, with all five other
radicands units. Conjugating produces each of the three inner
single-coordinate valuation vectors. At \(131\) the same argument
with the roles reversed uses gcd root \(11\), and gives each of the
three head single-coordinate vectors. These exact receipts prove
independence of the six square classes in \(L\). The faithful signed
permutation action then has maximal possible order, giving
\[
 \operatorname{Gal}(M_\tau/\mathbb Q)=(C_2^2)^3\rtimes S_3
\]
in its natural action on the twelve choices of a cubic root and
the two radical signs. The actual tableau clocks recover \(d,e,a\),
hence \(\tau=de\), so they really give this coefficient field.

For the dyadic literal the cubic splitting group is \(S_3\),
and its head discriminant depends only on the chosen cubic root.
In the outer splitting field adjoin its three conjugate square roots.
At the completely split prime \(181\), the cubic roots are
\(103,159,168\) and the three nonzero head discriminants reduce to
\(148,81,88\), exactly one a nonsquare. Thus Frobenius is a single
sign flip over the identity permutation, and transitive conjugation
gives the full sign kernel. The normal group is \(C_2^3\rtimes S_3\),
as for the earlier triadic literal but with a different field.
An embedding selects an ordered pair of distinct outer roots
and one sign over the first root.

## Joint independence

The earlier four normal fields are already jointly disjoint.
For either additional field, the intersection group with a previous
compositum is a quotient of the new solvable normal group.
Any nontrivial finite solvable group has a nontrivial abelianization.
Here that abelianization would be a quotient of the prior product's
elementary abelian \(2\)-abelianization. Thus any nontrivial
intersection would give a common quadratic subfield.

The thirteen quadratic characters, in the order used in the
printed residue rows, are:
the nonic discriminant and its radical norm, the decic radical norm
and decic discriminant, \(3,7\), the triadic cubic discriminant and
head norm, the dyadic cubic discriminant and head norm, and the
\(\tau\) cubic discriminant and its two radical norms.
The exact replay checks thirteen independent Legendre-symbol rows
at unit primes. Hence there is no square-class relation among
them, and the two new normal fields are successively disjoint
from the prior composita.

## Counting and coefficient domains

In the dyadic signed ordered-pair action, the counts of group
elements whose powers \(k=1,\ldots,6\) have a fixed embedding are
\(7,32,15,32,7,48\), out of \(48\).
In the \(\tau\)-centered action the corresponding counts are
\(85,256,117,256,85,384\), out of \(384\).
The two sign bits in each fiber are independent coordinates, not a
cyclic group of order four. The replay computes both actions
explicitly; independence of the normal fields permits multiplying
the no-place probabilities with those of the earlier four witnesses.

Outside the finite bad set, the fixed-embedding test for the
\(k\)-th power of Frobenius is exactly the test for a specialization
over \(\mathbb F_{p^k}\), since the literal clocks recover its
generators. The corresponding place also gives exact tableaux over
the degree-\(k\) unramified extension of \(\mathbb Z_p\) and its
finite quotients. The [Chebotarev theorem](https://msp.org/ant/2019/13-5/ant-v13-n5-p02-s.pdf)
gives the resulting prime densities. For extension residue degree
\(k>1\) this does **not** give coefficients in arbitrary
characteristic-\(p^m\) rings. The arbitrary-ring statements in the
separate explicit prime catalog apply only to the scalar
\(\mathbb F_p\) seed lifts.

## Replay

From this directory, with SymPy installed:

    python3 -B replay.py .. ../erk10-fifteen-nonorigin-center/literal-tau.json ../erk10-fifteen-q2/literal-q2.json | diff -u exact.txt -

The portable scalar Lean file checks the supplied Legendre rows,
binary rank, finite embedding-action counts, and final fractions.
The derivation of the residues from the number fields, the Galois
and Chebotarev steps, and the extension-ring transports are exact
mathematical arguments and are not claimed to be native end-to-end
Lean theorems.
