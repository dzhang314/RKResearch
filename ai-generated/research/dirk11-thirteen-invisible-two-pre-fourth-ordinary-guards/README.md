# Two pre-fourth ghosts: the ordinary rank and affine fourth guards are live

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart with two
h-only ghosts before the fourth proper reverse weight, the
actual ordinary calibration matrix below is nonsingular,
neither of the two ghosts can alias the fourth number,
and the actual affine fourth calibration leader is nonzero.
These are three fully excluded singular possibilities,
not merely a finite projection. Other finite ordinary
fibers are not covered, and no unrestricted stage bound
changes.

## 1. Actual ordinary 3×3 calibration

Use the [two-pre-fourth actual chronology](../dirk11-thirteen-invisible-pointwise-zero-z1-two-pre-fourth-finite/README.md)
and its true grade-six pure/ghost decomposition.
Normalize the fourth proper reverse number to 1
with z its original number, X=(1−c)/z.
The preceding three proper numerical labels have
monic hull S=X³+tX²+uX+v, v≠0. Write R=XS,
I_R=IR (anchored integration of R), J_R=I(XR),
H=XJ₄(zX). Below `I_R/X` and `J_R/X` are actual
polynomials (not quotients by a tableau value zero).
The ordinary sixth barycentric direction L is
normalized by L_i/w_i=H(X_i) at all proper
pure weights; this is the true Jacobi cardinal.

The actual quartic primitive error is K₀(X)G
with deg K₀≤2 and K₀(j)P(j)=−I_R(j) at the
three old weighted numbers. Its two roots are
the distinct pre-fourth ghost numbers q,r.
K₀ is not identically zero (else I_R has a
double zero at zero and each of three old
numbers, contradicting degree five). Thus its
degree is exactly two. The true grade-six
error E=NW(XR)−W(J_R) is Ω(X)G+ε L, from
the five genuine ghost head moments and E h=0.
Both pre-fourth ghosts have E=0, hence their
ratios Ω(q)=Ω(r)=0. Thus
\[
 \Omega(X)=U(X)K_0(X)\quad\text{for an affine }U .
\]
This includes Ω=0, and makes no degree
assumption on the recovered U slope. At
the three old pure weights E/w=−J_R(j),
giving the completely **ordinary** equation
\[
 \varepsilon H(j)-U(j) I_R(j)=-J_R(j).
\]
Divide by the live old j and take coefficient
remainders in their monic S. This yields
the 3×3 system on coefficients of U and ε
with columns
\[
 I=\operatorname{rem}_S(I_R/X),\quad
 XI=\operatorname{rem}_S(XI),\quad
 Q=\operatorname{rem}_S(J_4(zX)),
\]
up to fixed signs. Let Δ be its determinant,
and J=rem_S(J_R/X). This calibration
does not depend on the driver P, choice of
ℓ, or which ghost is first.

If Δ=0, actual solvability forces det(I,XI,J)=0,
even when the first two columns have rank
less than two. The exact symbolic determinant is
\[
 \det(I,XI,J)=v^2(9t^2v-tu^2-18uv)/21600.
\]
Thus the displayed cubic factor and Δ itself
both vanish, with v live. Substitute the ordinary
old coefficients from the full
[complementary quartic](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md#1-exact-parameter-equations-not-a-sampled-tableau-test)
H_z: S is the quotient of H_z by X−a and
the live leader, where a is the fifth proper
weighted number; the polynomial division is
made before imposing H_z(a)=0.
The scaled cleared rows have bidegrees
(5,17) and (10,26) in a,z after removing
only powers of z,J₄(z). Their respective
resultants against H_z(a) give degrees
88 and 140 in z, whose exact gcd is
\[
 \text{nonzero rational scale}\cdot z^{20}J_4(z)^8 .
\]
Both factors are live at any actual proper
ordinary z. Hence **Δ≠0**, with no excluded
rank-loss hypothesis. The determinant calculation
and exact resultant gcd are replayed in
`ordinary_guards.py`.

## 2. The affine U(1)=1 loss is impossible

Let γ=G_b/w_b at the fourth pure row b=1,
and d the actual diagonal. The two true weighted
R and XR rows receive only their diagonal
inputs, since both actual h-only ghosts
have zero weights and no earlier proper
weight has live R. Thus
\[
 dR(1)=I_R(1)+K_0(1)\gamma,\qquad
 dR(1)-J_R(1)=U(1)K_0(1)\gamma+\varepsilon H(1).
\]
The exact affine leader and residual are
\[
 K_0(1)(1-U(1))\gamma=J_R(1)-I_R(1)+\varepsilon H(1).
\]
If the leader vanishes, the actual pure row
forces εH(1)=I_R(1)−J_R(1). Assume first U(1)=1.
Writing U=1+c(X−1), the old pure equation
makes the following two old remainder columns
collinear (there is no assumption they are
independent or live):
\[
 \operatorname{rem}_S((X-1)I_R/X),\quad
 \operatorname{rem}_S
   \left(J_4(z)(J_R-I_R)/X+
          (I_R(1)-J_R(1))J_4(zX)\right).
\]
Use their minors in coefficient rows (0,1),
(0,2). The true complementary root a makes
both minor rows vanish. After monic S substitution
and live common factors removed their bidegrees
are (11,29), (10,28), with resultant degrees
172,164 in z. The exact gcd is
\[
 \text{nonzero rational scale}\cdot
 z^{40}J_4(z)^{16}
   (66z^4-120z^3+72z^2-16z+1)^2 .
\]
The extra quartic is also forbidden: it is the
quotient of J₅(z)−J₄(z) by 2(z−1).
If it vanished at the actual z, the original
ordinary pencil coefficient α in J₅+α J₄
would be −1 (J₄(z) live), placing numerical
endpoint Y=1 among its five proper roots.
All five physical proper numbers are
nonendpoints. Therefore **U(1)≠1**.

## 3. A ghost alias to the fourth number is impossible

The remaining possibility of zero affine leader is
K₀(1)=0, equivalently one of the two pre-fourth
ghosts has numerical clock 1 (distinct from the
actual fourth physical weight).
Again εH(1)=I_R(1)−J_R(1) follows from the
paid fourth. As (H(1)=J_4(z)
e0), eliminate
ε via its exact pure value. The old three
readings give the necessary determinant
\[
 \det\bigl(I,\ XI,\
 \operatorname{rem}_S[J_4(z)J_R/X+
             (I_R(1)-J_R(1))J_4(zX)]\bigr)=0.
\]
The determinant has total degree at most five
in the three old coefficients. Clear by the
fifth power of the known nonzero H_z leader while
substituting its complementary cubic. The
expanded bidegree is (13,49) in a,z; after
removing the live z¹⁴ it is (13,35).
The complementary row H_z(a), after
removing its live z factor, is (4,8).
The exact resultant in a has degree 200
and factors as (z^{52}J_4(z)^{20}) times the
forbidden origin-contact quartic squared and an
irreducible **D₆₀**. All removed factors are
accounted for by the actual ordinary geometry
above, so the actual z must be a root of D₆₀.

To recover a exactly, form the monic ordinary
quartic P₄ in a and reduce the cleared determinant
row modulo P₄ (degree at most three). No root
of either is picked first. Use the five rows
P₄,aP₄ and the remainder multiplied by 1,a,a².
Their degrees are at most five. Use the four
coefficient columns for powers 5,4,3,2,
adding respectively the constant or linear
column. The two five-by-five determinants
d₀,d₁ satisfy d₀+a d₁=0 at every common root
by multilinearity. This is necessary
even at a potential degree/rank loss. The
exact lift below certifies d₁ is a unit
in D₆₀, giving the unique guarded a.
The recovered value satisfies both
ordinary rows as a consistency check.

For the drivers, use the earlier
[true-C amplitude projection](../dirk11-thirteen-invisible-pointwise-zero-z1-foreign-first-amplitude/README.md).
Put μ=ℓq and use its full cubic over the
recovered clock (leader checked live). The
slope can here be recovered with a small
**exact** alternative to the seven-row cofactor.
For the actual F₀,F₁ with degrees 3,6 in ℓ,
the ℓ-pseudo-remainder of F₁ by F₀ has degree
2 and removable content μ²v⁶/4608. Taking its
primitive polynomial R₂, the ℓ-pseudo-remainder
of F₀ by R₂ has degree 1 and removable content
μ²v. The exact pseudo-division identities are
checked before evaluating any z. Removed
contents are live by μ,v≠0, and the argument
does not divide by the R₂ leader. The resulting
linear R₁ is zero at each actual point. Its
linear coefficient is a verified unit in the
full amplitude cubic, giving ℓ. Live ℓ and
λ=1/4−ℓ, and the old P values in the monic S
quotient, are checked. This yields K₀ by the
original genuine remainder −I_R/P.
Finally **K₀(1) is a unit on the entire μ
cubic**, contradicting a fourth-number alias.
This test does not distinguish whether the
first or the second ghost supplies the alias.

The arithmetic uses irreducible D₆₀ over Q, with
verified good residue fields of degrees 3 at
103 and 1 at 227. These are places of the base
clock field, not a selected original embedding.
All upper parameter roots are kept in each full
monic finite-free quotient. The nonzero reduced
multiplication determinant over either good
place proves a characteristic-zero unit in
the corresponding original field/algebra.
No actual tableau coefficient has to be
integral at that place.

Together Sections 1–3 prove the actual
ordinary calibration Δ and the fourth affine
leader K₀(1)(1−U(1)) are **live in this entire
two-pre-fourth chart**. This resolves the
stated three guard-loss possibilities;
no remaining marked-phase fiber is
claimed eliminated by this packet.

## 4. Reproduction and portable Lean

Run **python3 ordinary_guards.py** for the
exact rational ordinary tests, and
**python3 check_alias.py** (also
**--prime 227** for the second place) for
true D₆₀ alias elimination. The latter
runs `alias_b_anchor.py` and the earlier
amplitude `project.py`; isolated replay
may pass its path using `--projection`.

`RKCert/ReviewedNative/DIRK11TwoPreFourthOrdinaryGuards.lean`
checks the actual affine leader identity,
ordinary collinearity at U(1)=1, and the
exact endpoint-contact factor over
commutative rings. The exact characteristic-zero
eliminations and actual rooted payments
are separately proved above.
