# Actual K2/K3 clock-field floors and the two-tap parameter chart

Two different issues are addressed here: field size forced on an actual
ordered tableau within the weighted-first shapes, and the exact unit guards
for the first normalized Radau row when its dirty clock moves.

## A field floor for every actual tableau in the indicated shapes

Use the existing **normalized characteristic-zero, no-local/no-early,
pointwise-zero, one-physical-dirty, weighted-first DIRK11/13** chart.
K2 and K3 mean exactly two or three intervening unweighted ghosts,
respectively, between the fourth and fifth proper reverse weights.
Let $F$ be a characteristic-zero coefficient field of an actual
ordered tableau in this chart.

1. The [actual two-ghost projection](../dirk11-thirteen-weighted-first-two-ghost-degree360/)
   forces the actual fourth unscaled clock $z$ to satisfy D360.
   Its nonvanishing rational cofactors recover the actual ordinary
   root $a$ (as well as further parameters) in $K=\mathbb Q(z)\subset F$.
   Let $S$ be the monic cubic obtained by dividing the ordinary Jacobi
   quartic by $X-a$. Its three old, distinct ordinary roots are actual
   reversed stage numbers $(1-c_i)/z$, hence all lie in $F$.
2. The [ordinary clock-field proof](../dirk11-thirteen-k3-clock-field/#the-extension-has-degree-12-over-k)
   shows that the splitting field $E$ of this $S$ has Galois group
   $S_3$ over $K$: at 109 it is irreducible, and at 131 its discriminant
   is a nonsquare. It follows that **every K2 or K3 coefficient field
   contains a degree-$2160$ subfield** (the corresponding embedded $E$).
3. In K3 only, the [topology-only two-forward-ghost ingress](../dirk11-thirteen-invisible-weighted-first-three-before-fifth/#1-literal-clean-row-c5-cap-and-the-three-ghost-radau-cut)
   forces $10x^2-12x+3=0$ for an actual clock ratio $x=c_4/c_5$.
   Thus $F$ also contains the Radau quadratic: $(10x-6)^2=6$.
   The same clock-field proof, using the split discriminant character
   at 109, shows $K(\sqrt 6)$ is disjoint from $E$ over $K$.
   Hence **every K3 coefficient field contains a degree-$4320$
   subfield**, the corresponding embedded $L=E(\sqrt6)$.

For finite coefficient fields over $\mathbb Q$, those degrees divide
$[F:\mathbb Q]$. The 4320 floor is **attained** by each tied K3 tableau
over its [clock field](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md).
For any [moving-clock member](../dirk11-thirteen-free-clock-identifiability/#coefficient-field-degree),
the literal coefficient field is exactly $L(T)$ inside the chosen ambient
field. No K2 existence follows, no Radau condition was used for its
2160 floor, and neither restriction concerns a different DIRK11 topology.

## The unit guards are necessary, not implementation choices

Let $R$ be any commutative unital ring, $y$ a unit, and $T$ the normalized
dirty clock. For the two taps $d,\lambda$ of the first Radau row, its
two cleared low primitives read
$$
 2(dy+\lambda T)=y^2,\qquad
 3(dy^2+\lambda T^2)=y^3.
$$
Eliminating $d$ gives $6T(T-y)\lambda=-y^3$, so $6,T,T-y,\lambda$
are all units. Eliminating $\lambda$ and cancelling the unit $y$ gives
$6(T-y)d=y(3T-2y)$. Conversely if $6,T,T-y$ are units, the last two
diagonal equations solve uniquely and imply both original reads. In
particular the unique solutions are
$$
 d=\frac{y(3T-2y)}{6(T-y)},\qquad
 \lambda=-\frac{y^3}{6T(T-y)} .
$$
One need not initially assume $6$ invertible: it is itself forced by
the low reads when $y$ is a unit.
Thus the open parameter locus $T(T-y)$ invertible is the **exact**
locus for this normalized two-tap chart (over the original coefficient
ring, where $6,y$ are units). This includes rings with zero divisors.
It excludes $T=0,y$ over nonzero fields *in the chart*; it does not
rule out other topologies involving equal or zero clocks.

[`DIRK11RadauParameter.lean`](../../lean/RKCert/ReviewedNative/DIRK11RadauParameter.lean)
proves the eliminations, necessary units and `radau_existsUnique_iff`
over every commutative ring. This is a native scalar theorem; the
separate chart-wide degree argument above uses the earlier arithmetic
and actual-tableau ingress proofs. [Kernel-check receipt](verified.txt).

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11RadauParameter
