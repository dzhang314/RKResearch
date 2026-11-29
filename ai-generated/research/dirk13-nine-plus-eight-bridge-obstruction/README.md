# A nine-old plus eight-new dense DIRK cannot reach real order thirteen with a nonzero grade-six bridge

This is an **all-height architectural exclusion**, not a general lower
bound for 17 stages. No Boole copy ratios, fixed scalar nodes, number
of nonterminal exceptions, sign assumptions on the weights, or
polynomial expression for the bridge are imposed in the main lemma.
The possible degree-13 bridge need not resemble the first example.
The currently established real interval stays 17–18.

## Assumptions and reduction to the actual eight coordinates

Use a nine-stage old bank with dense polynomial decoder D of degree
five, an explicit origin, and three distinct nonzero copy clocks
a,b,d, distinct from the origin. Write B(X)=X B₃(X), with
B₃=(X−a)(X−b)(X−d). The decoder at the origin/copies is exact
coordinate evaluation; their true rows equal J_x D. The only old
rows with nonzero output weight are among these four; any or all
can have zero weight. On the eight new rows at **distinct** clocks,
including the true final clock 1, let E be evaluation, w the physical
weights and N the causal matrix between those rows. The physical
forward map for arbitrary input z is
[
       (Az)_{new}=J(Dz_{old})+v [X^5](Dz_{old})+N Z(z),\qquad
       Z(z)=z_{new}-E Dz_{old}.
]
The old bank decodes every rooted stage vector through size six
and its copy sites are genuinely pure through size seven. Thus
A c⁵−c⁶/6 equals v on the new rows and zero on the old live
rows. Assume this grade-six live bridge is truly nonzero on the
eight sites (the zero-bridge case is not treated here).

Explicit further hypotheses: the new transpose pays D(1),D(2), i.e.
NᵀW₀=W₁, NᵀW₁=W₂/2 with W_j=w(1−x)^j. The **actual** Z-images of
the 48 size-seven stage vectors span the evaluations of
`B,xB,x²B,v` on the new rows. Evaluation need not be injective:
the stated span equality, not four distinct physical modes, is what
is used. These conditions must be checked, not presumed for arbitrary
DIRKs. The two concrete example banks are addressed below.

Under order 13 the scalar quadrature is exact through degree 12, and
the bridge annihilates scalar powers up to degree 6. Direct substitution
of the physical forward map and scalar integration by parts gives
[
  \langle b(1-c)^2,Az\rangle-\langle b(1-c)^3/3,z\rangle
       =G\cdot Z(z),\qquad G=N^T W_2-W_3/3 .
]
All old nonzero-weight terms are real copy evaluations/integrals; the v
term vanishes through scalar degree 6. In the first reverse row (the
terminal), D(1) makes its diagonal zero and G_t=0. At the first proper
reverse row, if its reflected ordinate is y, D(2) forces diagonal y/2
and G_i=w_i y³/6. The nonzero weights and y≠0 at this row are justified
below. This is a genuine cubic error; it is not a new independent variable.

## Exact grades of the two cubic tests

A size-seven elementary vector has forward grade 6. Multiplying by
c^j raises that grade by j. Pairing with the true reverse cubic has
total grade 3+6+j, hence is required through **j=3** at order 13
(total grade at most 12). For any z the difference Z(Cz)−x Z(z)
is the evaluation of `x Dz_old−D(C z_old)`, a polynomial of degree
at most 6 vanishing at 0,a,b,d. It is in B times P₂, even if a new
clock happens to coincide with a copy. Apply the grade-6 band premise
at j=0, then lift successively at j=1,2,3. All correction terms are
lower B powers already annihilated. This proves that on the **seven
proper new stages**, after deleting the zero terminal component,
[
           G B\perp P_5,\qquad G v\perp P_3 .
]
The separate grade-six/ordinary-scalar tests require wv⊥P₆ on the
eight new sites (6+6=12). The old live sites have zero bridge, and
every other old row has weight zero, so no old terms were discarded.

## Barycentric identification and a positive integral

For distinct sites with hull L of degree n, annihilation of P_j is
equivalent to the values a_i L′(x_i) interpolating a polynomial of
degree at most n−j−2. This is the top-coefficient formula for
Lagrange interpolation and the full rank of the Vandermonde matrix.
On all eight new sites, wv⊥P₆ therefore gives a constant κ in
w_i v_i (X−1)D₇′ at a proper site, where D₇ is the seven-proper-site
hull (the full expression is w_i v_i L₈′ at every site). Here κ≠0
if the bridge is visible in the weighted quadrature. More explicitly
the eight new weights are assumed nonzero, or equivalently in this
proof that wv is not identically zero. Thus every w_i and every v_i
on the eight sites is nonzero.

Now GB⊥P₅ gives G_iB_i D₇′(x_i)=m constant. If m=0, G is supported
on zeros of B among the proper sites: at most four including a
possible origin incidence. Gv⊥P₃ makes each such G_i v_i zero by
Vandermonde. This contradicts the first-proper-row cubic above.
Thus m≠0. In particular every proper B_i is nonzero, so a proper
incidence with an old copy cannot have been tacitly divided away.
Similarly Gv⊥P₃ gives G_i v_i D₇′(x_i)=Q(x_i) for a polynomial
Q of degree ≤2. Comparing the three identifications shows
[
       m v_i=B_i Q(x_i),\qquad
       G_i=w_i (x_i-1) Q(x_i)/\kappa .
]
No condition on how v was chosen enters. For deg R≤5, GB⊥P₅ now
has left side (up to κ) equal to the **full quadrature** of
`X(X−1)B₃ Q R`: the terminal vanishes by X−1, all old live
origin/copies vanish by B, and every other old row has zero weight.
The degree is at most 12. Set R=B₃Q; its integral is the negative
of the positive X(1−X)-weighted squared norm of a polynomial of
degree ≤5. It can be zero only if Q=0. But G_i,v_i,D₇′(x_i) are
nonzero at every proper site. Contradiction. This also works over an
ordered field via the six positive rational Gram pivots in the receipt.

## Relation to the actual example banks, and scope

For each of the [original Boole](../dirk13-seventeen-one-exception-bridge/README.md)
and [Jacobi-compatible](../dirk13-jacobi-compatible-nine-old-bank/README.md)
nine-row banks, `check.py` enumerates all size-seven trees and computes
the rank of the four *formal* mode coefficients
`( (αX⁶−DΦ_old)/B coefficients, β )`, where the new size-seven
vector is αx⁶+βv. This is rank 4 over the relevant real field; the
subset with β=0 alone has rank 3. Scaling the old bank by a nonzero
factor acts invertibly on the polynomial part. Thus the stated
band-span premise actually holds for both families, and survives
any change in the profile v. The physical D(1),D(2) assumptions
are verified for the explicit constructed blocks, not deduced for
every possible order-13 RK matrix.

For the earlier *one*-extra-exception chart at order twelve, the weaker
bounds GB⊥P₄ and Gv⊥P₂ put an affine numerator on GB and a cubic on
Gv. For P of degree at most six with P(0)=0, writing p=P/X and using
the six ordinary roots H apart from the exceptional e, compare:
p(X)(A+BX)−C H(X) is divisible by the three-copy polynomial.
At e the mismatch fixes A+Be=−C b_e e H(e) after normalizing the
exception to b_e(v_e−P(e))=1. The two polynomials
`H+b_e eH(e)p` and `(X−e)p` are both orthogonal to P₄ for
weight X(1−X), by quadrature and the reproducing identity for P.
Their required nonzero linear combination vanishing at the three
copy sites is therefore in span{L′₆,L′₇}. The first evaluates to
b_e H(e) v_e≠0 at e, the second to zero. For the original scaled
copies s,3s/2,2s the two 2×2 evaluation determinants have gcd s,
so no such nonzero scale exists in that older ratio chart; other
copy ratios can evade the order-twelve test. The grade-thirteen
no-go above does **not** retain this one-exception hypothesis.

Run `python3 -B check.py` inside the neighboring repository packets
to check the field ranks, smaller pencil gcd, and the six real Gram
pivots. This is an exact mathematical proof with independent arithmetic
replay, not an end-to-end new Lean theorem for `HasOrder`.
