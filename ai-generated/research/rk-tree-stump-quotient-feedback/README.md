# Quotient feedback without a split algebra

This specializes the [product-feedback theorem](../rk-tree-stump-nilpotent-feedback/)
without assuming the target algebra is a direct product. It does not
improve classical minimum stage counts: the target is an arbitrary
prescribed finite-algebra tree series.

Let $K$ be an infinite perfect field, $B$ a nonzero finite-dimensional
commutative $K$-algebra, and $q:B\to S$ an algebra map. Suppose
$D:B\to B$ and $E:S\to S$ are linear maps satisfying $qD=Eq$.
Write $D=Gq+T$, with $G:S\to B$ and $T:B\to B$ linear.
No multiplicative section of $q$ is assumed. If

$$
J_0=B,\qquad J_H=0,\qquad T(J_i)\subseteq J_{i+1}
$$

for ideals $J_i\subseteq B$, an explicit prefix realization for $E$
with $s$ stages extends to one for $D$ with $s+O_B((H+1)p)$ stages,
uniformly for every linear output. In particular if $S=K^d$ the
width is $O_{B,H,d}(p)$.

**Proof.** Define the linear extension on $S\times B$ by

$$
F(u,v)=(Eu,Gu+Tv).
$$

The graph $v\mapsto(qv,v)$ is an algebra homomorphism intertwining
$D$ and $F$. Thus for every tree its second coordinate weight for
$F$ equals its weight for $D$, by induction on rooted trees.
Apply the existing nilpotent-feedback extension theorem for $F$,
then select the second coordinate. For a split quotient, unroll its
$d$-coordinate operator for $p$ layers. This supplies the upstream
tableau with $dp$ stages. The same proof applied to $D-aI$ gives
a common-diagonal-$a$ tableau for $D$, by simultaneous translation.

If $q$ is surjective, any linear section $L:S\to B$ gives
$G=LE$ and $T=D-LEq$, automatically $T(B)\subseteq\ker q$.
Only the action on the subsequent ideals remains to check.

## Dual numbers: all residue-preserving extensions

Let $B=K[\epsilon]/(\epsilon^2)$ with basis $1,\epsilon$. Suppose

$$
D(1)=\alpha+\beta\epsilon,\qquad D(\epsilon)=\delta\epsilon.
$$

After subtracting $\delta I$, the extension factors through the
scalar residue, with $G(1)=\alpha-\delta+\beta\epsilon$.
One can use a simpler, direct construction here: $p-1$ scalar
chain stages with subdiagonal $\alpha-\delta$, followed by $p$
scalar sample stages of the linear polynomial $G(1)$ in
$\epsilon$, evaluated at $p$ distinct $K$-nodes.
Each of these sample stages reads only the final scalar chain stage.
For every branch of a tree of order at most $p$, the scalar chain
recovers its scalar residue exactly, since its height is at most
$p-2$. The polynomial at the root has degree at most $p-1$, so
interpolation reconstructs both coefficients exactly. Add $\delta I$
to the constructed tableau by the simultaneous-shift identity.

This gives a $2p-1$-stage common-diagonal realization of the whole
prefix for $p\ge2$, including all outputs. For $p=1$ one stage is
sufficient. If $\delta=0$ this is explicit; if $\delta\ne0$ it is
strict SDIRK. The case in which $D(\epsilon)$ has nonzero scalar
part is not covered.

For example when $\alpha,\beta,\delta$ are nonzero, the height-one
ideal of the reachable algebra is already the whole dual-number
algebra: $D(1)$ is a unit. The preceding bounded-height
construction alone would not establish this bound. The weights
of the leaf and two-vertex chain span $B$ when $\beta\ne0$.

## Verification

Lean: RKCert/ReviewedNative/QuotientFeedback.lean proves the graph
identity, quotient-feedback transfer, section decomposition, split
quotient unrolling and both linear-width conclusions. The sharper
dual-number width is a written specialization, checked by the
exact-arithmetic replay. The replay uses rational data, several
choices of shift and coupling signs, and reconstructs both algebra
coordinates for every rooted tree through order 9.
