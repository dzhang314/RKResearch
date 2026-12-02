# Exact order verification by filtered tree spans

For a fixed \(s\)-stage Runge–Kutta tableau over a field in which \(p!\) is a
unit, at most \(1+(s+p)+(s+p)(s+p-1)/2\) candidate expressions suffice to
verify all order conditions through order \(p\). If a condition fails, the
algorithm returns a rooted tree of the smallest failing order. The candidate
trees depend on the tableau; this is not a universal list of order conditions.

## Proof

Use grade \(g=|t|-1\) for a rooted tree \(t\). Compare the actual and exact
Butcher weight vectors in the joint space
\[
V\coloneqq F^s\oplus F[x]/(x^p). \tag{1}
\]
The leaf has evaluation \((\mathbf 1,1)\). Extension \([t]\) acts by \(A\) on
the first component and by the linear map \(x^g\mapsto x^{g+1}/(g+1)\) on the
second, with \(x^{p-1}\mapsto 0\). Rooted sum \(t\#u\) acts by entrywise product
on the first component and polynomial multiplication on the second. Thus
extension adds one to the grade; rooted sum adds the two grades.

For a tree whose root has children \(t_1,\dots,t_k\), the polynomial evaluation
is \(x^{|t|-1}/(t_1!\cdots t_k!)\). Indeed, this formula holds for the leaf,
and integrating a child's polynomial from zero to \(x\) gives
\(x^{|t_i|}/t_i!\). Their product gives the formula at the root. Integration
from zero to one then gives \(1/t!\). The order conditions are precisely
vanishing of the linear functional
\[
(\mathbf v,f)\longmapsto \mathbf b^{\mathsf T}\mathbf v-\int_0^1 f(x)\,dx
\tag{2}
\]
on the joint evaluations in grades \(0,\dots,p-1\).

Process candidates in increasing grade. Retain the leaf, then retain a
candidate exactly when it increases the span of those already retained.
On retention, schedule its extension and its rooted sum with every
nonleaf retained so far, including itself. Omit grades at least \(p\).
The leaf is the identity for rooted sum, so no sums with it are needed.

To prove this suffices, fix a grade \(g<p\) and induct on \(g\). A nonleaf
tree is an extension or is a rooted sum of two nonleaf trees, obtained by
splitting the children at its root. Its input or inputs lie in the retained
spans of their respective lower grades. Substitute these expansions and
use linearity of extension or bilinearity of rooted sum. Every resulting
operation was scheduled at grade at most \(g\), and each discarded result
already belongs to the span at its scheduled grade. This proves that the
retained span through grade \(g\) contains every tree evaluation through
that grade. Testing (2) on the retained vectors is therefore sufficient.
On failure, every strictly smaller grade has already been checked, and
the failing candidate represents an actual tree, not a linear combination.

The space in (1) has dimension \(s+p\). With at most \(s+p\) retained
vectors there are at most that many extensions, and at most
\((s+p-1)(s+p)/2\) unordered pairs of nonleaves with repetition.
This bounds the number of candidate evaluations, not the number of scalar
field operations.

## Exact replay

Run `node replay.js` with Node.js; there are no package dependencies.
The reusable `check(A, b, p, prime)` takes canonical residues for a prime
at most \(2^{26}\), with \(1\le p<\mathrm{prime}\).
Products are reduced before sums can accumulate beyond the integer
precision of JavaScript numbers. `failureTree(result)` returns the failing
tree as a nested array of children, or null on success. The result also
contains the operation references for shared subexpressions.

| Tableau over \(\mathbb F_{193}\) | Through order | Candidate evaluations | Result |
|---|---:|---:|---|
| 13-stage strict SDIRK | 9 | 88 | All 486 conditions |
| Same tableau | 10 | 89 | First failure at 10 |
| 55-stage midpoint-extrapolation DIRK | 20 | 1,134 | All 20,247,374 conditions |
| Same tableau | 21 | 1,135 | First failure at 21 |

The replay independently re-evaluates both failing trees and checks the
rooted-tree census using the child-multiset recurrence. It also compares
against exhaustive enumeration on the smaller examples and on 30
deterministic perturbations. The order-20 census is **not** an exhaustive
order-20 replay; the filtered-span proof is what makes the 1,134 checks
sufficient. This replay demonstrates the method over the stated finite
field, not a real order proof by reduction modulo 193.

Inputs: [finite-field SDIRK9 tableau](../sdirk-nine-thirteen-finite-fields)
and [midpoint-extrapolation construction](../dirk-depth-over-rings).

## Certificate checking and scope

Over a commutative ring with \(p!\) a unit, the same induction applies
with submodule spans. One may supply actual retained tree evaluations
tagged by grade, and an exact expression in the retained vectors of
grade at most \(g\) for every required extension or rooted sum of grade
\(g<p\). Include the leaf and check (2) on all retained vectors.
Checking these identities requires no rank calculation. The field-size
bound on the number retained does not follow from this ring argument.

This is a written proof and a standalone exact replay, not yet a Lean
certificate. For a real algebraic tableau, exact coefficient arithmetic
or separately proved exact relations are required. A small interval
enclosing zero does not certify a linear relation. Existing packets that
promise literal enumeration continue to use it.

The general span-closure idea is standard in multiplicity tree automata;
see [Marušić and Worrell, §3](https://www.jmlr.org/papers/volume16/marusic15a/marusic15a.pdf).
Here the truncation is by RK order and the exact comparison model uses
one monomial per grade. This is a verification result for known tableaux,
not an existence or minimum-stage theorem.
