# One reflected pairing proves the ten-stage affine order

The [existing ten-stage tableau](../sdirk8-linear-order-witness/README.md)
has exact affine-test order eight and ordinary order four. Here the affine
order follows from short words and a reflected pairing instead of
enumerating all 255 binary words. The [reflected Lean proof](WORD-ORDER-REPLAY.md) verifies the complete
word-order implication and the real strict ten-stage minimum on Lean
4.34.1 and 4.36.0. The [separate fork check](src/AuditSDIRK8ExactOrders.lean)
also proves that the same tableau has ordinary order four.

Use the real selector root \(y\) in the [checked bracket](src/AuditSDIRK8SelectorReal.lean).
Set \(z=y/13\), let \(B=zA\) be the normalized lower triangular matrix
with diagonal one, and write \(\mathbf x=B\mathbf1\) and
\(X=\operatorname{diag}(\mathbf x)\). Indices in this proof run from
\(0\) to \(9\); write \(\bar i=9-i\).
The four [actual action profiles](src/AuditSDIRK8JoinedAction.lean) are
\[
 B\mathbf1=\mathbf x,\quad
 B\mathbf x=(\mathbf x^{\odot2}+\mathbf g)/2,\quad
 B\mathbf x^{\odot2}=\mathbf x^{\odot3}/3+(X+3I)\mathbf g/6,\quad
 B\mathbf g=(3I-X)\mathbf g/2 .
\]
Here \(\mathbf g\) is the selected defect column, and
\(b_{\bar i}=b_i,\ x_{\bar i}=z-x_i\) by [literal reflection](src/AuditSDIRK8ReflectionMoments.lean).

## 1. Move operations across a pairing

Compare the physical pairing to the reflected integral pairing on \([0,z]\):
\begin{equation}
 \langle \mathbf u,\mathbf v\rangle_b
   \coloneqq \sum_i b_i u_{\bar i}v_i,\qquad
 \langle f,h\rangle_z\coloneqq z^{-1}\int_0^z f(z-t)h(t)\,dt .
\end{equation}
In the integral model multiplication by \(t\) pulls across as
multiplication by \(z-t\); the primitive \(Jf(t)=\int_0^t f(r)\,dr\)
pulls across as \(J\), by exchanging the two integrals. On the stages,
\(X\) pulls across as \(zI-X\) by reflection. To show that \(B\) pulls
across as \(B\), it suffices to use the four input columns
\(T=(\mathbf1,\mathbf x,\mathbf x^{\odot2},\mathbf g)\).

Indeed, let \(S_{\bar i,i}=b_i\) and set all other entries to zero.
The [literal front and rear blocks](src/RKCert/ReviewedNative/SDIRK8ACWordWitnessConstructCore.lean#L145-L203) give
\[
 S(B-I)=\begin{pmatrix}M&R\\R^{\mathsf T}&0\end{pmatrix},\qquad
 M=V^{\mathsf T}QV .
\]
Here \(V\) is the stored inverse of the five-column head basis;
the [basis identities](src/AuditSDIRK8ActualBasisInverse.lean) give
\(VT_{\rm head}=(I_4;0)\). Thus the skew part of
\(T^{\mathsf T}S(B-I)T\) is the skew part of the leading four-by-four
block of \(Q\). Its remaining row and column agree by construction.
The four action profiles give the integral-model pairings on these
columns: pure moments through degree four, single-defect moments
through degree three, and the constant reflected double-defect moment
suffice. The linear reflected double-defect moment follows by
cancelling the odd centered power under \(i\leftrightarrow\bar i\).
The values are symmetric in the model, so \(Q\), then \(M\), then
\(SB\), are symmetric. This deduction does not assume \(B\) is already
self-adjoint for the reflected pairing.

## 2. Compare two ends of length at most three

Words of length at most three applied to \(\mathbf1\) lie in the
span of the four input columns and \(\mathbf x^{\odot3},X\mathbf g\).
The displayed actions also give their model polynomials, taking the
defect generator to zero. The paired values for these end words,
with no middle operation or only \(X\) in the middle, follow from:
pure moments through degree seven, single-defect moments through
degree five, and the constant and quadratic centered reflected
double-defect moments. Odd centered moments cancel without a
reflection law for \(\mathbf g\). The pure and single-defect moments
are [Lean-checked](ACTUAL-NODAL-MOMENTS-REPLAY.json).

The two double-defect moments use the same four-node cubic. Write
\(w_i=2x_i-z,\ s_i=w_i^2\) on the five head nodes, and
\(V_s(t)=\prod_{i=0}^4(t-s_i)\).
The [nodal reads](src/AuditSDIRK8ActualNodalDefect.lean) give
\(b_i=L_i/D_i,\ g_i=p(x_i)/L_i\), with
\(L_{\bar i}=-L_i,\ D_i=w_i V_s'(s_i)/4^4\) and \(b_{\bar i}=b_i\).
Set \(r_i=p(x_i)p(x_{\bar i})/(w_i L_i)\).
The constant and four times the centered quadratic double-defect
moments are \(-2\cdot4^4\) times the respective sums of \(r_i/V_s'(s_i)\) and
\(s_i r_i/V_s'(s_i)\). The first sum is the degree-four coefficient
of the five-point interpolant. Subtracting \(s_4\) times this sum
from the second gives the degree-three coefficient of the cubic
through the first four nodes, because the factor \(s_i-s_4\) cancels.
Both vanish: the cubic has zero top coefficient and agrees at the
fifth node. The [exact checker](verify-condensed-word-proof.py) uses a
single set of four products for the two tests. It uses the stored
\(a,m,\lambda\) at \(y\) and clears the cubic by
\(K=(17a/6-9)\prod_{i=0}^2(a-x_i)\).

For a middle \(B\) and at least one end in the four-column span,
pull \(B\) to that end and use its known action. For the two remaining
end generators, use the lifted columns
\begin{equation}
 \widehat{\mathbf F}\coloneqq F(\mathbf x)+(17X/6-9I)\mathbf g,\qquad
 \widehat{\mathbf G}\coloneqq (X-aI)\bigl(H(\mathbf x)-5\mathbf g\bigr),
\end{equation}
where \(H(t)=18-15t+2t^2,\ F=JH-H\), and \(G(t)=(t-a)H(t)\) are
the corresponding model polynomials \(F,G\). Modulo the four lower
generators the change of coordinates from \(\mathbf x^{\odot3},X\mathbf g\)
has determinant \(-9\). Both lifts vanish on the first four stages:
\(H(\mathbf x)-5\mathbf g\) vanishes on the first three, and
\(\widehat{\mathbf F}=(B-I)(H(\mathbf x)-5\mathbf g)\); the fourth zero
of \(\widehat{\mathbf G}\) follows from \(x_3=a\).
For any columns with this four-stage vanishing, strict triangularity
of \(B-I\) leaves only the tap \((5,4)\) in their reflected pairing.
Its coefficient is \(b_5(B-I)_{54}=\xi\): the last column of the
stored \(V\) is the last coordinate vector, the last diagonal of
\(Q\) is the literal seed \(\xi\), and the rear weight reciprocal
cancels \(b_5\). Thus the physical middle-\((B-I)\) comparison on
the two lifts is rank one.

The checker verifies that the model gap matrix with entries
\(\langle f,(J-I)h\rangle_z\) for \(f,h\in\{F,G\}\) is exactly
\(\xi(\widehat F_4,\widehat G_4)^{\mathsf T}(\widehat F_4,\widehat G_4)\).
It checks one determinant, one alignment and one nonzero pivot modulo
the actual selector, reusing the same cubic as for the double-defect
moments. Adding the already paid pairing for the identity gives
the middle-\(B\) values in all cases.

## 3. Recover order and distinguish the ordinary fork

Evaluate words as outermost operation first, with the rightmost letter
acting on \(\mathbf1\). Split a word of length at most seven into two
ends of length at most three and at most one middle letter. Move the
left end across the reflected pairing in reverse operator order.
The preceding comparisons give the same value as the model. Its
value on the tree \(t\) of the word is \(z^{|t|-1}/t!\): multiplication
by the clock and taking a primitive give the usual monomial tree
recursion, then the normalized integral supplies the root weight.
Every letter of the corresponding unscaled tableau contributes
\(z^{-1}\), so its elementary weight is \(1/t!\). Since \(z>0\),
\(A=B/z\) is strict SDIRK with common diagonal \(1/z\). The
[unit-diagonal order-nine obstruction](../../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
requires thirteen stages, so the affine-test order is exactly eight.

Up to child permutation, [all rooted trees through order four](../../lean/RKCert/ReviewedNative/ACWordOrderFourCore.lean) are
word trees. The order-five fork with two chain-two children is not
a word tree. Its elementary weight minus \(1/20\) is
\(\sum_i b_i g_i^2/(4z^4)\), by the displayed \(B\mathbf x\) action,
pure degree four and vanishing single-defect degree two. This uses an
*unreflected* square. The checker proves that square sum is a unit
modulo the selector. The [Lean fork proof](src/AuditSDIRK8OrdinaryFork.lean)
uses the vanishing reflected moment to rewrite the unreflected square
sum, then checks nonvanishing via reduction modulo 19. The existing
word-to-rooted theorem supplies ordinary order four.

## Exact replay

Generate the same Data file as described in the [packet instructions](README.md#reproducing-the-inputs).
Then run:

    python -B "$PACKET/verify-condensed-word-proof.py" "$DATA"

The script authenticates the generated bytes and does not build a
tableau or enumerate words. The independent arithmetic replay complements
the Lean checks of the double-defect and rank-one identities.
