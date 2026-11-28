# Seventeen-stage DIRK12 over Henselian rings and after étale base change

Let $S=\mathbb Z[1/12!]$. The two-residual construction gives an exact
17-stage order-twelve DIRK method over every nonzero Henselian local
$S$-algebra. This includes noncomplete mixed-characteristic rings.
More generally the construction works directly over a nonzero
$S$-algebra $R$ when $(R,14583127R)$ is a Henselian pair, and over every
zero-dimensional nonzero $S$-algebra.

There is also one finitely presented faithfully flat étale $S$-algebra
carrying an exact 17-stage tableau; it can be used after base change to
any coefficient ring. This does **not** descend the tableau to $S$ or
give width 17 over arbitrary coefficient rings themselves. The uniform
bound there is still 18.

## The five étale charts

Put $P=13\cdot17\cdot19\cdot23\cdot151=14583127$. At each prime $p\mid P$,
use the residue seed, adjustable clock pair $(u,v)$, and fixed pivot
choices of the [two-equation construction](README.md#two-scalar-equations-control-the-lifts).
Lift the nonmoving clocks to the same fixed representatives used there,
in particular keeping the three literal copy clocks $1/3,1/2,2/3$.
Every step in the reconstruction is a ring expression or an inversion
of a pivot nonzero at the seed. Thus the two residuals $R_i$ and the
reconstructed literal coefficients are rational expressions in $u,v$
regular on a common principal open neighborhood of the seed. Choices
made by row reduction at the seed are fixed on that neighborhood, not
reselected over the target ring.

Write $R_i=F_i/d_i$ with $F_i,d_i\in S[u,v]$, and invert the product of
the $d_i$ and all other denominator and pivot numerators used by the
reconstruction. At the residue seed $F_1=F_2=0$, so the Jacobian of the
$F_i$ is obtained from the residual Jacobian by multiplying row $i$ by
$d_i$. It is therefore invertible at the seed: the already replayed
residual determinants in increasing prime order are $12,6,18,4,71$.
Let $g$ be the product of those denominator/pivot polynomials, this
Jacobian determinant, and the numerator of the normalized order-13
bush defect. The last factor is also nonzero at each seed. The chart
$$
 B_p=S[u,v,1/g]/(F_1,F_2)
$$
is finitely presented and étale over $S$, by the
[Jacobian criterion](https://stacks.math.columbia.edu/tag/03PC).
Explicitly, one may add an inverse variable with equation $zg-1$;
the square block Jacobian then has determinant $g\det(\partial F_i/
\partial(u,v))$ in the quotient. The seed gives an $S$-algebra map
$B_p\to\mathbb F_p$. All reconstructing identities hold in $B_p$:
the two residuals vanish, their paid pivot operations are defined,
and the [ring-level rooted order argument](LOW-TOP-PROOF.md)
applies to the actual folded tableau. The normalized next bush defect
is a unit, so every unital map from this chart to a nonzero coefficient
ring preserves **exact** order twelve, along with the unequal diagonal
entries.

## Direct coefficients in Henselian local rings and pairs

Let $(R,\mathfrak m)$ be Henselian local. If its residue characteristic
is not among the five exceptional primes, the denominator $D$ of the
[rational tableau](../dirk12-seventeen-rational-boole/README.md)
is a unit in $R$. Otherwise it is one of those primes $p$. The seed
induces a map $B_p\otimes_S R\to R/\mathfrak m$ over $R$ via the
prime field of the residue field. The
[étale lifting property of Henselian pairs](https://stacks.math.columbia.edu/tag/09XI)
lifts it to a map $B_p\otimes_S R\to R$, giving the stated width-17
tableau. This includes, for example, $\mathbb Z_{(p)}^h$ for every
exceptional prime $p$, without using any map from $\mathbb Z_p$.

If $(R,PR)$ is Henselian, split $R/PR$ by the ordinary integer
Chinese remainder idempotents for the five primes. These idempotents
lift to $R$ by the same Henselian-pair criterion. On a nonzero lifted
factor $R_p$, the other four primes are units modulo $PR_p$, and hence
units in $R_p$ because $PR$ is in the Jacobson radical. Thus
$PR_p=pR_p$. The factor pair is again Henselian (the idempotent
criterion is preserved by passing to a direct factor). The seed
$\mathbb F_p\to R_p/pR_p$ lifts through $B_p$ by the same section
argument. Take the tableaux componentwise over the lifted product.
This also handles separated $P$-adically complete rings, which are
Henselian for the completion ideal.

If $R$ instead has dimension zero, its reduced quotient is
[absolutely flat](https://stacks.math.columbia.edu/tag/092F).
Partition its spectrum into the clopen loci where each exceptional
$p$ vanishes and the remaining locus where all five are units. The
five vanishing loci are disjoint by the integer Bézout identities.
The corresponding idempotents
[lift through the nilradical](https://stacks.math.columbia.edu/tag/00J9).
On a factor for $p$, that integer is nilpotent, so the factor has
positive characteristic and the existing prime-power result applies.
On the remaining factor $D$ is a unit, so use the rational tableau.
This argument makes no global characteristic assumption.

## A single faithfully flat coefficient extension

Use the finite product
$$
 B=S[1/D]\times\prod_{p\mid P} B_p .
$$
Its spectrum is the finite disjoint union of the rational open chart
and the five étale charts. It is étale and of finite presentation
over $S$. At the generic point or a good prime, the rational chart has
a point with the same residue field. At a bad prime the displayed
seed does. It is therefore a surjective étale map, hence faithfully
flat, with the
[residue-field lifting property of a Nisnevich cover](https://stacks.math.columbia.edu/tag/0GTH).

Take the coefficient arrays componentwise, retaining all 17 rows
in every factor. For exactness, in the rational component the bush
and a second normalized order-13 defect generate the unit ideal
by their verified Bézout relation. In the five exceptional components
the bush defect alone is a unit. Thus the same two defects generate
the unit ideal in $B$, and continue to do so after any unital map.
For every nonzero $S$-algebra $R$, the nonzero faithfully flat étale
extension $B\otimes_S R$ consequently has an exact 17-stage method.
Faithful flatness is used for the coefficient extension, not to infer
that its particular entries come from $R$.

The residue Jacobians are covered by the existing portable Lean
checks. The [coefficient-map exactness argument](../../lean/RKCert/ReviewedNative/OrderDefectBezout.lean)
is checked on pinned Lean 4.36: a Bézout identity for two next-order
defects preserves exact order after any unital map into a nonzero ring.
The chart construction, Henselian lifting, and gluing above are
mathematical proofs; they are not yet an end-to-end Lean theorem.
