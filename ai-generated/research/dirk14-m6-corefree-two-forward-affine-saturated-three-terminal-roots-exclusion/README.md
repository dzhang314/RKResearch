# Real DIRK14 width 19: the three-root affine saturated M6 pole is impossible

**Exact scope.** Real ordinary order 14, width 19 and full E11,
original M6 double gain E7 to E8, k=0,z=2, nonzero numerical
q pools, actual affine reflected d=q(C−ρ), and saturated
f5=4. Here the original terminal polynomials G=xD and
S (deg S<=3) have exactly three distinct common roots.
This case is impossible. The two-root saturated fork, the
genuinely unsaturated f5=3 fork, other core dimensions
and other gain placements are separate. No unrestricted
DIRK14 stage bound is changed.

Use the [three-common-root structural reduction](../dirk14-m6-corefree-two-forward-affine-saturated-three-terminal-roots-reduction/README.md).
It gives fixed distinct proper grid roots a,ρ, and monic
polynomials U=D/[429(x−a)(x−ρ)] and P=(x−ρ)U
=D/[429(x−a)]. On actual q-live rows off ρ, w=U(c),
and there is just one such raw row at each live
off-ρ label. The actual E5 quiet clean contrast R has
scalar P and raw support only at literal origin,
first proper clean a, and literal terminal. Their weights
are the fixed positive Lobatto weights. The pole has
one actual proper clean l later than a, b_l=β_ρ^0>0,
q_l!=0, and all its b support is this one row.
Its pooled Q=Σ_(clock ρ) q_i is nonzero and its
true centroid is Σ q_i w_i=Q U(ρ). The whole physical
pole quotient by its local forward core U_loc has
dimension two, spanned in the dual by its raw q and b
restrictions. Every raw q-silent row other than the
three fixed clean rows is a literal core axis; the
off-pole core axes have actual grade five by saturation.
The actual E8 is B8+R Z with B8=P7(c)+U_f+wP4 and
a literal single coordinate Z at an ordinary-silent
q-live head of clock ρ. All of these are original facts.

## 1. The early pole detector is projective, with an actual late clean tap

Let I be exactly the physical pole rows before the
raw row at a. Consider the restricted quotient of
their physical coordinate space by the traces of
U_loc. This quotient's dimension is at most two:
the full local (1,U_f,w) trace restricts onto I.
Its dual is precisely the covectors on the pole
supported in I and killing U_loc. No rows of the
tableau are folded or removed.

If this early dimension were zero, choose a member
of U_loc to clear *all* early pole values from the
actual contrast U(c)−w, with off-pole literal ghosts
also cleared by using their grade-five axes. Call
the resulting raw input R0. Outside ρ it is clean-only
with scalar U, and before a the only possible
nonzero value outside ρ is the literal origin.
Indeed U has exactly four proper roots and the
remaining possible proper clean with U!=0 is a.
R0 and C R0 both have genuine grade five, since
w,Cw belong to actual F5, deg U=4, and every
localized core correction is already F5 and
C-invariant as a subspace. C²R0 is genuine
grade six. Both anchored inputs C R0, C²R0 have
zero earlier prefix. At the actual row a their
true primitive and the common physical diagonal
would force

    J[x(x−a)U](a)=0 .

This is impossible: (x−a)U is the monic quintic
omitting ρ, and its nonzero fixed T-contact at a
is one of the checked thirty ordered pairs
in the [exact primitive replay](../dirk14-m6-corefree-two-forward-constant-unsaturated-signed-duplicate-exclusion/replay.py).
The actual F6 and F7 models vanish at that clean,
so neither primitive uses an unpaid higher grade.

If the early dimension were two, the entire two
independent plain traces 1,w would be detected
modulo the core before a. The true E7 input
A(CR) has model T(c)+u+wD3, T=J[xP], deg D3<=3.
It vanishes before a because its actual input is
zero there. The two independent pole readings
would give T(ρ)=D3(ρ)=0, contradicting the fixed
nonzero proper T-contact at ρ for the quintic
omitting a. Hence the early dimension is one.

Any nonzero earlier detector must be in the
span of the true raw q and b restrictions to
the whole pole. The coordinate at the later
clean l must be zero, while b there is β_ρ^0.
Thus, up to nonzero scalar, its exact raw form is

    m = q − (q_l/b_l) b    on the pole.

In particular m is supported entirely in I, and
**every other q-live physical pole row precedes a**:
all nonclean ordinary b there are literally zero.
There may be extra b=q-silent literal pole ghost
rows on either side of a. The two actual scalar
reads of this detector are

    m(1)=Q−q_l,       m(w)=Q U(ρ)≠0.

The first one may vanish; we do not divide by it.
The true earlier zero of A(CR) now reads
`(Q−q_l)T(ρ)+Q U(ρ)D3(ρ)=0`. This yields the
correct averaged but actually causal polynomial
sample at the pole:

    (T+U D3)(ρ) = (q_l/Q) T(ρ).

This is not an assignment of the pooled mean
amplitude to either physical row.

## 2. Exact two cuts with the literal E8 surplus

Put S_int(x)=∫_x^1(1-t)P(t)dt. The forward
input CR has actual grade six, and the physical
diagonal δ_a is nonzero because
δ_a aP(a)=T(a)!=0 at the genuine first clean.
The commutator K_A=CA−AC−A² on CR yields pure
grade eight, with actual value −δ_a² aP(a)
at that row and zero on its strict prefix.
In the actual decomposition of E8 the terms
U_f and Z are b-silent pointwise, and b wP4
annihilates scalar P5: its genuine weighted
form b w=qℓ B with ℓ=x−ρ, deg B<=1, gives
degree at most 1+1+4+5=11 in q. A pure F8
vector itself is orthogonal to b P5 by genuine
total grade 13. Consequently its scalar
degree-seven term is orthogonal to P5 and
anchored at 0, so lies on the fixed line
H8=L6+L7 of shifted Legendre polynomials.
The actual nonzero first-clean square pivot
normalizes the commutator to this H8; the
literal Z vanishes at a, at both marked
endpoints, and on every off-ρ head.
No q-annihilation at grade eight is asserted.

There are exactly thirteen numerical q labels.
Write their sharp signed law as `η/(ℓ U_T K_0)'`
with η!=0, U_T the hull of the t present U-root
cleans, and K_0 the hull of the 12−t genuine
regular off-pole heads. Let Ω,Λ be the hulls of
those heads actually before and after a, so
K_0=ΩΛ, j=deg Ω. At a head the literal row a
itself is not counted, even at coincident numeric
clock a. The real earlier zeros of A(CR) and
the normalized commutator give

    T+U D3=Ω A_* ,       H8+U D4=Ω C_* ,
    deg A_*<=7−j,        deg C_*<=8−j.

Here the actual F7 head cap is wP3 and the
actual B8 head cap is wP4. In particular the
second head equation is valid **off ρ** without
claiming a polynomial ratio for Z at the pole.

The true signed advance V=A^T[b(1−C)R] is a
nonzero multiple of the actual row at a,
supported only through that raw row. Pairing
with the genuine E6, integration by parts on
the scalar primitive gives the exact
M7^0 difference V=b S_int+q R5, deg R5<=5.
The true grade is 6+7=13; at the literal
terminal the discrepancy is zero because
S_int(1)=0 and Ae_s=0. Let U_U=U/U_T and
B_1=B/U_T, as in the structural proof
(allow B_1=0). Then at each late regular head,
using b/q=ℓ B_1/U_U, the polynomial

    R_* = ℓ B_1 S_int + U_U R5 = Λ B_*

is zero there by the true reverse tap.
Its degree is at most 9−t; thus deg B_*<=j−3.
For each of the four U-roots r, its exact
value is

    R_*(r) = −β_r^0 P'(r) K_0(r) S_int(r)/η .

At present roots use the true reverse zero
on the actual clean row (after a) and the
ordinary deviation law η B_1/(U K_0) of the
structural reduction. At missing roots
U_U(r)=0 and use the ordinary deficit −β_r^0
in that same residue law. These are only
numerical weights at missing roots, not fake
physical taps.

At ρ the actual late clean l, which is
q-live, gives R5(ρ)=−β_ρ^0 S_int(ρ)/q_l.
The earlier pole detector from §1 gives
`N(ρ)=(q_l/Q)T(ρ)` for `N=T+U D3`.
Using the exact numerical Q=η/[U_T(ρ)K_0(ρ)],
we obtain at the fifth P-root

    N(ρ) R_*(ρ)
       = −β_ρ^0 P'(ρ)K_0(ρ) T(ρ) S_int(ρ)/η .

Thus the product at all five P-roots is fixed:
`η A_* B_*=F_a`, the same nonzero quartic
from the [five-site fixed factors](../dirk14-m6-corefree-fixed-quintic-seven-head-chronology/README.md).
Indeed the product has degree <=4 and its
five samples are exactly the fixed values.
Both leading degree bounds on A_*,B_*
are attained. Put j*=j+2. This is **one
degree notation**, not an assertion that
only two raw pole stages occurred. It gives
5<=j*<=9, degrees 9−j*,j*−5 of A_*,B_*,
and deg C_*<=10−j*. At the four U-roots

    C_*(r) T(r)=A_*(r) H8(r).

## 3. Actual grade-five and grade-six fit tests exclude all counts

For j*=6,7,8, set an input by polynomials
R0 of degree at most six, D2 of degree at
most two, with anchors R0(0)=R0(a)=0 and

    (Q−q_l) R0(ρ) + Q U(ρ) D2(ρ)=0.

The last equation is precisely annihilation
by the one actual early pole detector.
It is an independent scalar equation
because Q U(ρ)!=0. The map (R0,D2)↦R0+U D2
targets P6 and both sides have dimension
seven. Its kernel would have R0=−U D2;
the two anchors force D2(0)=D2(a)=0,
and the pole constraint yields
q_l U(ρ)D2(ρ)=0, so D2 has three distinct
zeros. Thus the map is onto. Set its value
to Ω, whose degree j lies in 4,5,6.

The genuine E6 input R0(c)+w D2(c) has exactly
the prescribed earlier head zeros off ρ.
Clear the literal offpole ghosts by their
actual axes. Clear all early pole coordinates
simultaneously by adding an actual member
of local U_f: annihilation under the unique
earlier detector is exactly the condition
for prefix matching by its core trace.
These grade-five corrections do not alter
the true scalar R0, and no raw matrix is
changed. This input is zero through the
actual row a. Its real grade-seven A-image
therefore has head polynomial J R0+U D3'
divisible by Ω, with cofactor degree <=7−j
and the same early detector relation at
ρ. At the four U-roots its scalar input
is R0=T/A_*, because R0+U D2=Ω.
At ρ the two detector relations give
Ω(ρ)=(q_l/Q)R0(ρ) and N(ρ)=(q_l/Q)T(ρ),
so `R0(ρ)=T(ρ)/A_*(ρ)` too. Similarly the
A-image polynomial at ρ equals `(q_l/Q)J R0(ρ)`.
Thus the five values A_*(r)J R0(r)/T(r)
must have an interpolant of degree at most
7−j=9−j*. These are exactly the fixed cubic,
quadratic and linear factors/primitive
quotient tests of the
[coprime fixed-fit arithmetic](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md);
each is impossible, with the fixed guards
and all factor choices there replayed.
In particular the input paid here is
w P2 at grade six, *not* w P3.

For j*=5, use instead R0∈P5 with R0(0)=0
and D1∈P1 with the same earlier detector
condition. The map R0+U D1 onto P5 now
has both dimensions six; its kernel would
have D1 zero at 0 and ρ by the same two
constraints, hence zero. Take separately
the two targets Ω and xΩ (degrees three and
four). For each target clear actual off-ρ
ghosts and all early pole rows as above,
now at **grade five**: w,Cw and every
localized core vector are true F5.
Each true K_A on this input is pure
grade seven and zero on the actual clean a.
The nonzero first diagonal square therefore
forces its R0(a)=0, in both cases.
Denote their scalar models R_0,R_1.
Since the targets differ by multiplication
by x, R_1−xR_0 = U times a polynomial of
degree at most two. It vanishes at 0,a by
their literal anchors, and at ρ because
at both targets the same identity
target(ρ)=(q_l/Q)R_i(ρ) holds. Since U is
nonzero at these three distinct labels,
R_1=xR_0 and deg R_0<=4. In addition
R_0=T/A_* on all five P-roots, exactly
as before, and A_* is proportional to F_a.
The fixed **constant-forward-factor**
two-anchor guard at degree at most four,
checked in the five-site replay and
[full-fourth endpoint §4](../dirk14-m6-corefree-two-forward-constant-full-fourth-exclusion/README.md),
excludes this fit.

For j*=9, C_* has degree at most one and
A_* is nonzero constant. The four actual
off-pole fixed ratios above would require
H8/T to fit degree at most one on the four
roots of U. Its cubic interpolation
coefficient is nonzero for each of the
thirty pairs (a,ρ), by the
[fixed four-site ratio replay](../dirk14-m6-corefree-affine-reflected-active-single-pole-exclusion/replay.py).
This test does not use any commutator
value at the active pole, only its true
literal E8 basis vector's absence on
those four regular sites.

All effective counts have now failed.
The proof retains both literal endpoint
rows and all actual pole rows; it uses
local core correction only on genuine
grade-five/six input vectors. No sign
of nonclean ordinary weights or signed
pool weights is assumed.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay independently runs the relevant inherited
fixed primitive, quotient and ratio arithmetic at
their pinned source digests; these coefficients are
fixed proper Lobatto functions with the existing
exactness and characteristic-zero guards. It checks
no unknown raw clocks modulo a prime. The grade and
causal reductions above are mathematical, not a new
native Lean tableau theorem.
