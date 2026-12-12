# Unrun CRT phase B: form descent and separately gated projective screen

Source only. This is for the earlier-ghost, first-weighted-fourth real
DIRK14 width-twenty chart used by the
[exact phase-A ingress](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-crt-ingress-a-receipt/README.md).
It uses the degree-4788 *simple-good* residue modulus \(G\)
and exact recovered \(r,u,\sigma,\pi\) from that receipt.
No result is asserted for the entire width-twenty chart
or for the untouched repeated-good and clock-bad factors.

There are two separately authorized commands. **forms** checks
only the three homogeneous forms and their descent, sealing
their ordered coefficient-array digest. It executes no rank
or projective support test. **screen** must be supplied an
independently audited forms digest from that first stage; it
exactly reproduces that digest before any matrix arithmetic.
Both commands are unrun.

## 1. Coefficient algebra and all exact diagnostics

Use \(A=\mathbb F_{19}[T]/G\) and
\[
 B=A[Y]/(Y^2-\sigma Y+\pi)
\]
as a free rank-two \(A\)-algebra. Actual pair inputs are
\(a=Y,\ b=\sigma-Y\); neither is assumed to lie in \(A\).
An element \(x+yY\) is invariant under swap exactly
when \(y=0\), since \(2\) is a unit. Its norm is the
product with the conjugate. An inverse, when needed,
is checked by a full ground-polynomial Bézout certificate
for that norm and an exact multiplication identity.
Monic polynomial division in a formal clock variable
has no coefficient inverse. The input hull is monic, so
the pinned fifth helper's normalization by its leader
divides only by 1. A failed certificate halts the entire
test, with an exact factor or equality diagnostic where
available; a nonunit is **not** an excluded component.

The exact phase-A stream and coordinate checksums
are required, as is their link to the
[unmodified five-polynomial bank](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-reconstruction-receipt/README.md).
Recompute the selected quartic and its monic complementary
cubic over \(B\), requiring their coefficients descend
to \(A\) and match every stored phase-A hash. Check the
four root equations using the free quadratic realization.
The exact original structural norm is decomposed as \(G\)
times the same degree-1572 untouched complement, with both
checksums. These are input diagnostics, not eliminations.

## 2. Exact descent of the necessary forms

Use the original marked and first-adjoint cubic coefficient
formulas \(M,F\) in the original, unnormalized diagonal \(D\).
They are symmetric in the unordered pair. Build the fifth
companion in two ways:
1. Use the exact pinned Hermite-cleared affine fifth
   expressions and the monic complementary-cubic
   multiplication determinant, then remove the cubic power
   of the Hermite clearing scalar
   \(\mathscr D=(abu(a-b)(a-u)(b-u))^3\).
2. Recompute the same fifth determinant using the ordinary
   Hermite affine coefficient at each earlier proper label
   \(s\):
   \[
       \omega_s(D)=r P_s V_s(D)/(s^3\tau'(s)^3).
   \]
   This is the exact un-cleared coefficient formula from
   the two-cubic source. Build these affine coefficients
   separately, with their unit denominators checked
   by quadratic norm.

In the first construction the canonical scalar multiplies
each affine factor once, so the cleared multiplication
determinant scales by \(\mathscr D^3\).
Both descriptions must agree exactly in \(B[D]\).
The polynomial fifth construction uses a monic
clock-factor division before the complementary cubic,
not a relevant reduced-diagonal denominator.
Check that every \(Y\)-coefficient of \(M,F,K\)
is zero. Preserve degree loss by padding to homogeneous
degree three; do not assume any polynomial has a nonzero
leader at an individual residue factor. The
ordered digest includes all three names and all four
padded coefficients (including any zero coefficients)
for each form. It is the only key accepted by the
separate screen command.

## 3. Projective support from the componentwise rank

In the homogeneous degree-five coefficient basis
\(d_0^{5-j}d_1^j\), \(0\le j\le5\), let \(L\) have
the six columns from \(M,F\) times
\(d_0^2,d_0d_1,d_1^2\). Let \(K_5\) have the three
analogous columns for \(K\). There is no affine
choice of diagonal chart. The adjugate is computed
formally in \(A\): with \(C_0=I\), put
\[
  c_i=-\operatorname{tr}(LC_{i-1})/i,\qquad
  C_i=LC_{i-1}+c_iI,\qquad 1\le i\le6.
\]
These are the formal determinant coefficients of
\(\det(I-tL)\); one can obtain the recurrence from its
logarithmic derivative and
\((I-tL)^{-1}=\sum_{i\ge0}t^i L^i\).
The product of the determinant with that inverse is
the polynomial adjugate of \(I-tL\). Its \(t^5\)
coefficient is \(-\operatorname{adj} L\), the \(t^6\)
coefficient is zero, and \(c_6=\det L\) in dimension
six. All scalars \(1,\ldots,6\) are units at 19.
The source independently checks both adjugate
multiplication identities and final zero in the
recurrence. It never picks a possibly nonunit pivot.

Validate \(\det L=0\) in \(A\) and that the gcd of
\(G\) with **all** signed 5-minors (entries of the
adjugate) is 1. This proves rank five at **every**
component, not just rank over a generic parameter.
Failure stops. The known simple role calculation
guarantees the pair has one common linear divisor
at every component. Its degree-five vanishing
hyperplane is exactly the image of \(L\), which
already has dimension five. Because some quadratic
monomial is nonzero at any projective point,
\(K\) vanishes there exactly when all three columns of
\(K_5\) lie in the image. The gcd of \(G\) with the
18 entries of \(\operatorname{adj}L\,K_5\) is precisely
the simple-good survivor polynomial for these
three equations. These entries, up to the chosen
adjugate sign convention, are the column-replacement
determinants. The criterion covers a point at
\(d_0=0\), all degree drops, and an identically zero
\(K\), with no inverse of a diagonal guard.

As an independent scope-matched control, the surviving
polynomial must be coprime with the
[already excluded quintic](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-single-degree-five-fifth/OUTCOME.md),
which is verified to divide \(G\). A mismatch is a
diagnostic, not permission to remove it by hand.
Print the exact survivor polynomial and whole retained
mass, and check that multiplication by the eliminated
simple-good factor reconstructs the exact input norm.
The degree-1572 complementary part is never subjected
to this screen and all its multiplicities are kept.
A survivor gives no real tableau or lifting claim.

There is one fixed **60-second** cap per invocation,
one live arithmetic process, no numerical approval
in this draft. \(A\) has modulus degree 4788, its
quadratic model is free of rank two with small formal
clock/diagonal polynomial degree below 25, and the
source stops above 50,000 quadratic products or eight
quadratic norm inversions. The screen uses a single
\(6\times6\) matrix sequence with fixed length,
36 rank-minor entries and 18 fifth tests. It constructs
no extension fields, factors no residue polynomial,
does no parameter scan, and does not test the
unselected bad or repeated parameter components.

~~~sh
sha256sum -c SHA256SUMS
# Forms/descent only, separate approval:
bash crt_b.sh forms
# Only after the exact form digest is sealed and the screen is approved:
bash crt_b.sh screen <approved-forms-sha256>
~~~
