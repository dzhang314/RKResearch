# The exact-eight order-seven prefix has no clock-invariant quartic space

This is a scoped written proof with exact arithmetic replay, not an end-to-end native theorem. We use the [actual width-nine, order-seven tracked prefix](../erk12-eighteen-raw-exact-eight-order-seven-upgrade/PROOF.md) B,w and the established rank E_4(B)=8, original grade-five scalar kernel S and grade-six scalar kernel W=S+XS from the [quadratic-clock reduction](../erk12-eighteen-raw-exact-eight-order-seven-quadratic-clock/PROOF.md) and its predecessors. This prefix comes from the exact-eight wholly raw real width-18 order-12 chart, not from a generic order-seven tableau. The ordinary normalized output row is w, which need not equal the original output b on the retained rows.

We prove that its actual quartic space E_4(B) is not invariant under C=diag(c), c=B1. In particular, whenever the true quadratic defect q=2Bc−c² has a single clock on its physical support, its normalized weighted vector wq is zero at every coordinate. The latter follows because wq annihilates E_4(B) by the paid order-seven product. If wq were nonzero it would span the one-dimensional annihilator and, being supported on a single clock, would be an eigenvector of C. This would make E_4(B) invariant. No sign assumption or new unconditional width bound appears here.

## Three possibilities for an invariant space

Suppose E_4(B) is C-invariant. Every vector in E_4(B) has a unique original scalar model H of degree at most four, including its value at the retained physical origin. Original tracked restriction is injective at grade four and the exact grade-five and grade-six kernels on original vectors identify with scalar S and W; the true original pure corrections transport to their normalized counterparts. Within these grades, advancing by B acts as the scalar primitive J on models (modulo the corresponding pure space); marking by C acts as multiplication by X. These statements follow from the original graded primitive identity, and the actual tracked copy condition on all omitted zero-clock rows through size seven. In particular, each original true grade at most six vector takes the same value on every earlier living zero-clock row as at the physical origin, so normalized causal action on retained coordinates is the actual B action, not a polynomial surrogate. Write ℓ(H)=(JH)(1): the normalized output on a grade-four vector is ℓ(H), by the actual first-receiver primitive identity.

In the first possible S, for G=X³(X−1)², all its elements have degree at most four. But C-invariance puts c⁵=Cc⁴ in E_4(B), so its grade-four model H would have X⁵−H in S, impossible.

In the second S, for G=X⁴(X−1)², all its elements are divisible by X². C-invariance puts the physical indicator of the zero-clock fibre in E_4(B), by applying a nodal Lagrange polynomial in C to the constant vector. Its model H has H(0)=1 at the physical origin. Its C mark is zero, so XH∈S, contradicting its linear coefficient one.

It remains exactly the third S, with
  G=X³(X−1)²(X−4/7),   P=G'',   Q=5XP/8+15G'/8,
  S=span(P,Q),   W=span(P,Q,XP,XQ).
The W formula is the original rank-four kernel, not the kernel of the ordinary weighted normalized row. Exact tracked restriction in grade six is onto all nine physical coordinates: degree-five surjectivity in the all-eight two-plane theorem already establishes it.

## Scalar dual realizes an exact row

Define the scalar functional φ on model polynomials of degree at most six by
  φ(R)=35R_1+14R_2+(63/10)R_3+(14/5)R_4+R_5,
where R_d is the coefficient of X^d. It vanishes on all four displayed basis elements of W. Therefore applying φ to any original grade-six model giving a specified nine-coordinate restriction is independent of the lift. This gives a true row f on the full normalized physical coordinate space, rather than a condition on a narrower polynomial evaluation space.

Every vector in E_4(B) is the sum of its components supported on a single clock z: C-invariance permits the spectral projections given by interpolation at the distinct actual clock values. If the vector v is supported on a clock z, its model H satisfies (X−z)H∈S. For z≠0 that solution space is the one-dimensional line of
  R_z(X)=[P(z)Q(X)−Q(z)P(X)]/(X−z).
Indeed the denominator exactly divides the numerator, ℓ(R_z)=9z/98≠0, and at least one of P(z),Q(z) is nonzero as a consequence; evaluation at z on S has rank one. Normalize R_z by ℓ(R_z) to a model of output one. Exact identities from `RECORD.py` are

| operation on a model normalized by ℓ=1 at z≠0 | φ after operation |
|---|---|
| identity | 42(7−8z) |
| J | 42(z−1)(4z−3) |
| J² | −7(z−1)²(8z−5) |
| XJ | 7(z−1)(16z²−5z−5) |

At z=0, H is in span(P/X,Q/X). The same identities hold after multiplying the displayed right-hand sides by ℓ(H) and substituting z=0, except for the identity row, where the additional correction is −126H(0). The correction equals −126v_0, with v_0 actual physical origin evaluation. These are exact polynomial identities, no interpolation assertion at unknown algebraic physical clocks.

Write h=2wYB−wY² for the second reflected adjoint seed, with Y=I−C and row/diagonal multiplication understood. The saturated reverse capacity p=7,j=4,n=1 gives first seed zero, so wB=wY, and ann(E_4(B))=Kh. The vector h is nonzero since this annihilator has rank one and back_1 is generated by h when first seed is zero. The same native reverse flag bound gives dim back_2≥2. Because the assumed C-invariance makes hC proportional to h and back_2=span(h,hB,hC), we have hB not proportional to h.

By the first line of the table and the zero-clock correction, on the full coordinate space
  f = 42 w(7 I−8C) − 126 e_0^T + κh
for some scalar κ; the difference from the displayed non-h terms annihilates all of E_4(B). Let g_J, g_JJ, g_XJ denote the exact rows obtained by multiplying w componentwise by the corresponding polynomials in the table, including z=0. True tracked operations through grade six and the table give
  (fB−g_J)|E_4(B)=0,   (fB²−g_JJ)|E_4(B)=0,   (fCB−g_XJ)|E_4(B)=0.
The order of operators in fCB is intentional: advance the input once by B, then mark by C, then apply f, giving the scalar XJ.

## Two adjoint row computations contradict reverse rank

The physical origin row of B is zero and c_0=0. Use the actual first seed equation and h definition to write
  wB=wY,     wCB=((I−C²)w−h)/2,
where on the right (I−C²)w denotes componentwise multiplication of the row by its diagonal. Thus
  fB = g_J+168h+κhB.
Its difference from g_J lies in Kh, and hB lies outside this line. Therefore κ=0.

Set k=3wY²B−wY³, the actual third reflected adjoint seed. Then
  wC²B = wY−wY²−h+(wY³+k)/3.
Substituting these formulas and κ=0 into the real rows gives the two exact identities
  fCB = g_XJ+189h−112k,
  fB² = g_JJ−21h+56k+168hB.
In the second line apply B to the already earned identity fB=g_J+168h. By the table, both displayed differences from g rows lie in Kh. The first forces k∈Kh. The second then forces hB∈Kh, contradicting the rank of back_2. This rejects C-invariant E_4(B) in the last S as well.

Together with the [hidden cubic branch exclusion](../erk12-eighteen-raw-exact-eight-order-seven-dependent-hidden/PROOF.md) and the sole quadratic clock theorem, the only remaining real chart has actual componentwise normalized wq=0 but normalized w(Bq)≠0. The theorem does not identify the original weights b with w, nor claim nonexistence of all ERK12 width-18 tableaux.
