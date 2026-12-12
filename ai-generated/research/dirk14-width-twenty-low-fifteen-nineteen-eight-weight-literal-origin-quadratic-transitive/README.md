# Degree-two places with five-transitive proper hull

Work in the normalized real width-twenty DIRK14 seven-pair chart with
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight physical ordinary
weights and the literal first class weighted. Let \(K=\mathbb Q(\theta)\)
and \(W_\theta=J_7+\theta J_6\) as in the
[weighted chronology](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md).

**Theorem.** Suppose a place of \(K\) over 19 has integral
\(\theta\) and \(\bar\theta\in\mathbb F_{19^2}\setminus\mathbb F_{19}\).
If the proper splitting-field group of \(W_\theta\) over \(K\)
is five-transitive, no such tableau exists.
At the unique double-root residue class, this condition follows
from irreducibility of \(W_\theta\) over \(K\) provided the
residue field has degree prime to three over \(\mathbb F_{19^2}\).
In particular this last proviso is automatic if \(\theta\) has
degree two over \(\mathbb Q\).

This supplements the [prime-field projective result](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md),
which does not need a group hypothesis. The result does not
exclude every quadratic parameter, any reducible hull by
the transport argument, or change the unrestricted real
DIRK14 \(20\)–\(21\) interval.

## 1. Distinct finite roles suffice for five-transitive transport

Use the true characteristic-zero first-five equations of the
[finite spectrum](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and the single-completion extension and valuation guards of the
[pinned ordinary nineteen proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete/README.md#2-ordinary-residues-secondary-valuation-checks).
These are necessary equations of the original real tableau,
with the actual first-three head case and first-five ordering.
The replay checks one set of five distinct, nonzero residue roots
for the early-dead case and one for the all-live case, permitting
different choices for these cases. It checks all fourth and
completion alternatives at the chosen tuple.

In the specified extension field all the tested hulls have at
least six distinct nonzero roots. The primitive homogeneous
lifting argument of the [projective seventeen proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md#1-transport-the-five-actual-stage-roles)
gives one distinct actual lift for each of five distinct
selected residues, even if an omitted root repeats in residue.
All selected root values, differences, and \(v_r=rJ_6(r)\)
are checked to be units. The finite-field checks are on the
necessary scalar and marked equations, not on a putative
residue tableau preserving ranks.

Extend the given place to the proper splitting field \(S\).
By five-transitivity, some \(g\in\operatorname{Gal}(S/K)\)
sends the five ordered actual role labels to the five chosen
lifts. Use the valuation \(v\circ g\) on \(S\) and extend it
to the field of the original tableau entries. This changes
the **place**, not any actual coefficient, numerical order,
tree order condition, or rank premise. In particular the
earlier real proof of the physical prefix conditions needs
no order preservation by \(g\). The same original equations
now reduce at the chosen labelled point. For a coefficient
extension with transcendence, use a Gauss valuation on a
transcendence basis and then extend over the algebraic part.
The residue contradiction is valid in every extension of
the checked finite field. This proves the claimed obstruction.

## 2. The unique repeated-root residue

Write \(\mathbb F_{19^2}=\mathbb F_{19}[u]/(u^2+18u+2)\).
The \(361-19\) parameters not in the prime field form 171
conjugate pairs. Exactly one pair has a repeated proper
residue root, represented by \(t=2+u\) with
\(t^2+14t+8=0\). At this parameter the exact reduction is
\[
 13(x+9u+6)^2
       \bigl(x^2+(2u+11)x+14\bigr)
       \bigl(x^3+(17u+8)x^2+4ux+4u+13\bigr).
\]
The quadratic and cubic factors are irreducible over
\(\mathbb F_{19^2}\) and the three types of root are disjoint.
The replay also verifies a passing distinct tuple for each
first-three phase at this pair; it does not substitute both
lifts of the repeated root into the ordinary determinant.

At a place of the proper splitting field, each root of the
simple quadratic and cubic factors lifts to exactly one
actual root. The double linear residue has exactly two
distinct actual lifts, by the multiplicity-preserving
factorization under reduction and the actual real
distinctness. The decomposition group acts compatibly with
reduction and projects onto the Galois group of the finite
residue extension. Take a lift of the Frobenius over the
residue field of \(K\). On the simple cubic roots it is a
three-cycle if the residual degree over \(\mathbb F_{19^2}\)
is prime to three. On the two simple quadratic roots and
on the two lifts of the double root it acts with order at
most two. Squaring therefore gives a literal three-cycle
on the seven actual roots. It does not require the chosen
Frobenius lift to fix the double-root lifts separately or
the full extension to be unramified.

If \(W_\theta\) is irreducible over \(K\), its group is
transitive of prime degree seven, hence primitive.
Here is an elementary proof that the literal three-cycle
then gives \(A_7\). The hypergraph of supports of all
conjugates of the cycle is invariant under the group.
Its connected components are blocks, so it is connected.
The three-cycles on a connected collection of these triples
generate the alternating group on their union: start with
one triple. A triple meeting the current union in two
vertices gives, by conjugation by its alternating group,
three-cycles at the new vertex for all unordered pairs of
old vertices; these generate the enlarged alternating group.
If a triple meets in just one vertex, conjugate by an
element moving that vertex to a second old vertex. The
original and conjugated triples share the two new vertices,
giving the alternating group on four vertices. Its triples
now adjoin the two new vertices one at a time by the
previous argument. Iterating proves \(A_7\) is contained
in the proper group. The group is thus five-transitive:
the parity of a permutation with specified images of five
distinct labels can be corrected by interchanging the
two omitted images.

Thus the irreducible collision case falls under §1.
No irreducibility conclusion is inferred merely from the
existence of a quadratic parameter.

## Replay

The verifier checks the exact input manifests and loads the
patched ordinary engine from the pinned nineteen proof.
Both modes enumerate all 171 Frobenius parameter pairs and
test all branch alternatives on a passing five-root tuple
in each phase. The standard residue fibre algorithm and
the direct Buchberger tests are the pinned independent
arithmetics. These are exact residue checks, not a new
Lean-native or no-Galois result.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
