# Original real DIRK14 M6: exactly seven heads precede the fixed-quintic clean pivot

**Scope.** Real ordinary order-14 lower triangular RK, width 19,
full E11, original M6 double gain E7 to E8, k=0,z=1, and actual
reflected cubic d proportional to the reverse head q, normalized
to d=q. Use the true f4=2, f5=3 and fixed grade-five quintic
contrast of the preceding three M6 packets. Then the first proper
clean row is **physical row 10**: it follows exactly seven distinct
head debuts, the literal origin and the singleton cubic mask at
physical row 2. At an actual affine pole θ with L dividing P,
one q-live θ head occurs before the pivot and the other real
θ row after it; count the early θ as one of the seven.
No tableau with this remaining seven-head chronology is excluded
here. This is not an unrestricted width result, transfer to a
general coefficient field, or assumption on signs of ordinary taps.

## 1. Original stage profiles and the grade-eight scalar guard

Use the [true M6 low strips](../dirk14-m6-original-low-core-exits/README.md),
[core-free constant-reflected reduction](../dirk14-m6-corefree-constant-reflection-quintic/README.md),
[q-silent clean-class proof](../dirk14-m6-corefree-affine-quintic-clean-exclusion/README.md),
and [unsaturated-fifth consequence](../dirk14-m6-corefree-saturated-quintic-exclusion/README.md).
Keep literal c1=0, c_s=1, Ae_s=0, and the first A-row zero.
The fixed polynomial D=L7'/56 has six distinct proper roots
and leading coefficient 429 (L_j is the shifted Legendre
polynomial). Let P be the monic quintic D/[429(x−a)] for
a fixed proper root a. Normalize the actual grade-four column
v=w L(c) to have qv=qP(c) pointwise, with L constant 1 or
affine (monic if desired). The singleton forward cubic mask
H at τ satisfies qH=bH=wH=0. Both h and Ah are literal:
v is a nonzero multiple of Ah after its mask term is removed.
Every physical head row is q-live. The genuine grade-five

    R=P(c)−v−P(τ)H

is clean-only, equals P(c) there and is supported precisely
on the clean origin, first proper clean a and literal terminal.
Their ordinary b weights are the corresponding positive fixed
Lobatto weights, denoted β^0, and their q values are zero.
No other proper clean has zero q, by the q-silent clean-class
result. As k=0, the full local physical trace (1,H,w)
allows one clean row at any label, and one head per nonpole
label when its nonzero w amplitude is fixed. There are exactly
15 q-live raw rows: the only silent rows are the three just
listed and the mask. This is a raw count, not automatically a
count of distinct numerical pools.

The first nonzero physical clock is τ, by C(2) and the true
cubic h value there. Every earlier zero-clock row has Ah=0,
so cannot be a head since P(0)!=0 and each head is q-live.
Any earlier clean at zero is the unique literal origin.
Thus the mask is physical row 2. No additional zero-state
row can precede a under the same local trace and class count.

The true d=q gives M3=R q, M4=q P1, M5=q P2, M6=q P4
and M7^0=q P5. In particular true E8=B9, not B8;
its numerical direct sum is P7(c)+R H+w P6. True E7
has F7=R H+w P4 and the two genuine q measure budgets
are q scalar through degree eleven and qw through eight.
We do **not** claim w∈F5. The exact ordinary weighted
column bv lies in M4=q P1, while bw belongs to M6=q P4.
Let N_b and B denote their actual scalar multipliers,
bw=q N_b, bv=q B. Comparing on at least seven raw
q-supported labels gives the polynomial identity
L N_b=B (degree at most five on both sides).
Thus N_b is constant when L is affine, and at most affine
when L=1.

For F8, its scalar projection in the direct E8 band is
a multiple of H8=L6+L7. Here is the needed grade audit:
* For affine L the true grade-eight square v² is literally
  w(LP)(c): on head rows v=P, at a pole both sides are zero,
  and all other rows have w=v=0. Its degree-six multiplier
  has nonzero leading coefficient. Together with the true
  clock shift w P5 in F8 this makes the entire head part
  w P6 actual F8.
* For L=1, w=v equals P pointwise on all q-live heads,
  and the F6/M7 headed moments give q P13=0 by comparing
  degrees twelve and thirteen in q(P P8). Even if the
  highest wC⁶ is not separately F8, every head model
  wU6 and mask H pairs to zero with bP5: bw=q B gives
  a q polynomial of degree at most 12, and bH=0.

Thus in either case the F8 scalar polynomial is orthogonal
to P5 under exact ordinary moments; it vanishes at the literal
origin, leaving only H8 from L6,L7. No analogous higher refund
or hidden fifth-grade w² payment is used.

Put T(x)=J[xP](x) and S(x)=∫_x^1 (1−t)P(t)dt. Use both the
actual F=A(CR) in E7 and K_A(CR) in F8, where
K_A=CA−AC−A². They are zero on the whole literal prefix
strictly before i_a, the first proper clean row. At i_a
the former is exactly T(a), so the original diagonal
δ_a=T(a)/(aP(a)) is nonzero. The latter is
−δ_a² aP(a)!=0 at i_a; normalize it by its scalar
coefficient to obtain scalar H8. The finite replay below
checks H8 and the needed fixed T,S values nonzero.
The actual reverse weighted input b(1−C)R gives
an A^T output equal to a nonzero multiple of the raw
row at i_a, because the origin row of A is zero and the
terminal's input coefficient is zero. Its exact error
is in M7^0, so write the output as b S(c)+q R5(c),
deg R5<=5. This is genuine integration by parts
paired with E6, both scalar products of degree at most
13 and literal terminal coordinate zero. In particular
it vanishes on every physical receiver after i_a.

Define the **fixed** quartic F_a by its five values

    F_a(r)=−β_r^0 P'(r) T(r) S(r)       (P(r)=0).

The replay checks degree exactly four and each value nonzero.
The two next sections show how this *same* quartic follows
from either actual pole geometry.

## 2. Constant L or affine coprime L: exact two-cut form

Here no head at a zero of L is possible from qv=qP.
On q-live rows w=P/L at heads and w=0 at any present
P-root clean; the latter agrees with P/L since P=0 there.
Let K be the hull of all head labels, m its degree, and P_T
the hull of present P-root clean labels, t its degree; put
P_U=P/P_T. The full physical trace gives distinct
q-support labels on P_T K, m+t=15; allowed numerical
coincidence with a q-silent clean or mask does not change
this. The nonzero pooled measure q/L is defined only on
q-live rows. Its genuine tests kill L P11 and P P8.
Their dimensions are 12,9 with intersection of dimension 7
and sum P13, because P,L are coprime (including L=1).
Thus the sharp 15-label law gives

    (q/L)_r = η/(P_T K)'(r),          η!=0.

The actual b multiplier bv=q B gives B=P_T B1 because
the present P-root clean q is nonzero and its v is zero.
The exact ordinary numerical deviation from Lobatto has
residues η L B1/(P K)' at the roots of P K. At heads
this follows from the actual b-weight and the displayed
sharp law; any ordinary clean at the same numeric clock
is already accounted for at 0,a,1. The proposed residues
kill scalar degrees through 13 by their small numerator
(deg L B1<=2−t, with zero polynomial allowed) and
degree 20−t denominator. The difference from the true
deviation is supported only at the five P-roots and is
zero by their 5-node scalar interpolation. In particular
ordinary missing-root scores are not assumed to be
weights of imaginary physical receivers.

Split the actual head hull K=ΩΛ across the clean row.
Let j*=deg Ω be the number strictly before it.
Clearing by L on heads gives the genuine cofactor equations

    L T+P U4=Ω A_*,           L H8+P U6=Ω C_*,
    B1 S+P_U R5=Λ B_*.

The first two use exactly the F and normalized commutator
of §1; the last uses the actual reverse row and b/q at
late heads, never a new grade-seven reverse projection.
Hence deg A_*<=9−j*, deg B_*<=j*−5, deg C_*<=11−j*.
At a present P-root r the true later clean reverse zero
is R5(r)=−b_r S(r)/q_r. At a missing one P_U(r)=0,
and the ordinary deviation there is −β_r^0. In both
cases the just-established deviation gives

    (B1 S+P_U R5)(r) = −β_r^0 P'(r) K(r) S(r)/(η L(r)) .

At present r this follows by combining b_r−β_r^0 with
the raw reverse zero, and at missing r directly. No
denominator is zero: L coprime P, K disjoint P, q actual
present clean nonzero. Multiply the forward counterpart
L(r)T(r) to conclude the common identities

    η A_* B_* = F_a,       C_*(r) T(r)=A_*(r) H8(r)   (P(r)=0).   [*]

The product has degree at most four so the five
samples give the literal polynomial identity.

## 3. Affine L dividing P: a single early physical pole and the same product

Write L=x−θ and Q=P/L, a monic quartic divisor of D,
with θ distinct from a and proper fixed. Off θ q(w−Q)
is literally zero. Its true linear moment is zero,
so the signed centered sum also vanishes in the θ block.
At most two offmask physical rows occur there by the full
local trace (1,H,w); if two, their actual w values differ.
If at most one such row is q-live, the signed centered
moment forces w=Q on all q-live rows. Then the genuine
grade-**six** clean contrast Q(c)−w−Q(τ)H has pointwise
zero q product; its actual ordinary moments through
total grade 13 force proper clean classes at both a,θ.
That contradicts the q-silent clean lemma. Thus there
are two q-live θ rows with different amplitudes, and
their q numerical sum is nonzero; otherwise their
centered linear moment would force equality. Neither
amplitude equals Q(θ) by the same two-row equation.
No quadratic w² payment occurs.

Exactly one of these θ rows is physically before i_a.
To see existence, let R_Q=Q(c)−w−Q(τ)H (true grade six,
not asserted clean at θ). We have (C−θ)R_Q=R.
Both C R_Q=R+θ R_Q and C²R_Q=C R+θ C R_Q are true E6.
If neither θ row preceded i_a, these anchored inputs
would be zero on the entire earlier prefix. At a, the
same diagonal ratios and the two exact grade-seven
primitives would then give J[x(x−a)Q](a)=0. This is
the fixed nonzero T-contact for the quintic omitting θ.
On the other hand, if both θ rows preceded i_a, their
distinct actual w values in A(CR)=T+H-component+w U4
would force T(θ)=0. Call the earlier row e and later ℓ.
The earlier row is a head because a is first proper clean,
so its amplitude w_e is nonzero. In particular the
number of early off-θ heads, plus this unique head e,
is the effective count j*.

The genuine centered θ read also implies (qw)_r=Q(r)q_r
for every numerical pool, with the ordinary signs
unrestricted. Thus q scalar moments vanish through 12
from q P11 and q(Q P8). There are exactly 14 distinct
q-support labels by the 15 raw count (only the θ pair
can coincide). Write their hull (x−θ)Q_T K0, where
Q_T hulls present Q-root cleans, t its degree, and K0
hulls off-θ heads (degree 13−t). The sharp law is η
divided by the derivative of this hull; Q_θ hereafter
denotes the raw q sum at θ, not the scalar polynomial Q.

Write bw=γq, using the degree comparison of §1.
* If γ=0, all heads are ordinary-zero. Fixed scalar
  order gives eight positive true clean weights,
  so Q_T=Q, θ late row is its clean w_ℓ=0, b_ℓ=β_θ^0,
  and t=4. Use R_*=R5.
* If γ!=0, all q-live rows must have w!=0. Hence no
  Q-root clean can be present, t=0, and both θ rows
  are heads. At off-θ heads b/q=γ/Q. The ordinary
  deviation from Lobatto equals the residues of
  γη/[Q(x)(x−θ)K0(x)]: agree first at off-θ heads,
  then the difference is only supported at the four Q-roots
  and θ, and both deviations have the required zero
  ordinary moments (denominator degree 18).
  In particular at θ, b_e+b_ℓ−γ Q_θ/Q(θ)=β_θ^0.
  Use R_*=γ S+Q R5.

Write K0=ΩΛ for early/late off-θ heads, deg Ω=j*−1. Define

    T+Q U4=Ω A_*,       H8+Q U6=Ω C_*,       R_*=Λ B_*.

Again the reverse row gives the last divisibility, on
the true late head rows. The degree bounds are exactly
9−j*,11−j*,j*−5 for A_*,C_*,B_* respectively.
At each Q-root r, present or missing, the fixed weight or
ordinary deviation gives R_*(r)=−β_r^0 P'(r)K0(r)S(r)/η,
and (T+Q U4)(r)=T(r). At θ the two actual earlier zeros
give scalar factors 1−Q(θ)/w_e for **both** T and H8.
This factor is nonzero by the signed centroid.
The late θ physical zero gives R5(θ)=−b_ℓ S(θ)/q_ℓ.
In the zero-γ case q_ℓ=Q_θ(1−Q(θ)/w_e); here
Q_θ=η/[Q(θ)K0(θ)]. In the nonzero-γ case use the
two-row centroid and ordinary deviation to obtain

    β_θ^0 = −(γ Q_θ/Q(θ)) (1−Q(θ)/w_e)(1−Q(θ)/w_ℓ).

This follows by substituting b_i=γq_i/w_i and using
q_e w_e+q_ℓ w_ℓ=Q(θ)Q_θ. Now Q_θ=η/K0(θ).
Both cases give the same local product

    (T+Q U4)(θ) R_*(θ) = −β_θ^0 P'(θ)K0(θ)T(θ)S(θ)/η,

because P'(θ)=Q(θ). This proves the identical [*] for
this geometry, without assigning the q-pool to a raw row.

## 4. The genuinely low unsaturated fifth excludes counts five and six

The two-cut product of degree four and its nonzero fixed
values imply 5<=j*<=9 and exact cofactor degrees
deg A_*=9−j*, deg B_*=j*−5. Let K_e be the hull of
**all earlier head clock values**, including θ in §3,
and all no-pole earlier heads in §2. It has degree j*.
At the five roots of P the following single formula
now covers both transfer geometries:

    K_e(r)= L(r) T(r)/A_*(r) .

In §3 the θ sample is literally zero on both sides;
there is no division by L at that point.

Since f5=3 the true F5 equals R H+v P1 by independence
at multiple active head clocks. At every head before
the clean a, v=P(c) literally, **including** the earlier
θ head of §3 where both are zero. For any polynomial
Z=K_e U of degree at most six, form the true grade-five
input with scalar model

    R_Z(x)=Z(x)−P(x)( Z(0)/P(0) + [x^6]Z * x ).

The actual input is R_Z(c)+v times that affine multiplier,
with its H value subtracted. R_Z has degree at most five
and R_Z(0)=0; the input vanishes on the strict entire prefix
before i_a, including any earlier active zero and the
singleton mask. The true K_A on it is F7, so zero at
the clean row. Its first-pivot square and nonzero δ_a
force R_Z(a)=0. No physical degree-six scalar refund
is invented from the graded F5 equality.

If j*=5, use Z=K_e and xK_e. They give jointly
K_e(a)=P(a), K_e(0)=P(0). Thus R_Z=K_e−P for the
first input has degree at most four and zero anchors
at 0,a. At the five P-roots its samples are proportional
to L(r)T(r)/F_a(r), since B_* is constant. Interpolate
these samples with the zero anchors in degree six.
The vanishing coefficients at degrees five and six are
two linear equations on the constant and linear
coefficients of L. Their fixed 2×2 determinant is
nonzero, so L cannot exist.

For j*=6 use Z=K_e. Its scalar R_Z has degree at most
five, zero anchors and samples proportional to
L(r)(r−t) T(r)/F_a(r), because the B_* factor is
linear, with some real root t of F_a. Normalize the
global proportionality away. Let U_j be the degree-six
coefficient of the unique anchored interpolation with
samples r^j T(r)/F_a(r) (degree at most six). In the
constant-L case, the zero degree-six coefficient says
U_1−t U_0=0, coprime to F_a by the finite certificate.
For affine L=x−ρ the degree-six constraint is

    d(t) ρ=n(t),     d(t)=t U_0−U_1,     n(t)=t U_1−U_2.

The same fixed gcd ensures d(t)!=0 whenever F_a(t)=0.
Clear it: define the anchored scalar R^*(x;t) by its
five samples (d(t)r−n(t))(r−t)T(r)/F_a(r).
Its degree-six coefficient is identically zero.

A second independent read is **A of the actual grade-five
prefix input**, hence true E6 with model J R^* and
head cap wP3. It still vanishes on the actual earlier
prefix. In §2, after clearing L, its polynomial
L J R^*+P D3 has degree at most eight and is divisible
by K_e of degree six. At each fixed P-root this gives a
degree-two interpolant of A_*(r) J R^*(r)/T(r).
In §3, the polynomial is J R^*+Q D3, degree at most
seven, divisible by the off-θ Ω of degree five.
At θ the actual earlier zero J R^*(θ)+w_e D3(θ)=0
gives the same correcting factor 1−Q(θ)/w_e used
in the forward cofactor. It cancels, so the same
five-site quadratic interpolation, **including θ**,
is necessary. Only true F6 stage error is used.

Replace A_* by F_a(x)/(x−t) from the cofactor product;
the nonzero global constant does not affect a degree
test. As polynomial in t evaluate the synthetic
quotient (valid at F_a(t)=0), interpolate the five
values, and take coefficients at degrees three and
four, E3(t),E4(t). Both must vanish. The exact simultaneous
gcd of F_a,E3,E4 is one by the guarded tests below.
Thus j*=6 is out, in either chronology. This condition
is different from scalar primitive evaluation at a alone.

## 5. Grade eight excludes counts eight and nine; exact verification

By [*], let h(x) be the degree-at-most-four
interpolant of H8(r)/T(r) at the roots of P.
For j*=9, A_* constant and deg C_*<=2
would force degree of h at most two, but its
degree-four coefficient h4 is nonzero.
For j*=8 normalize A_*=x−t. Its root t is
in F_a, and deg C_*<=3 means the degree-four
coefficient of (x−t)h modulo P vanishes.
Thus t=h3/h4−P4, whose exact F_a value is nonzero.
This leaves exactly j*=7 and the claimed physical
stage count. No different late stage ordering
has been excluded.

The finite replay is self-contained in `replay.py`.
At each of four split primes it constructs all six
choices of omitted proper a, all ordinary fixed
weights by exact Lobatto cardinal integration,
and each needed T,S/diagonal and H8 value. It checks
the quartic leading coefficients, the degree-eight
root exclusion, two-by-two determinant and polynomial
unit conditions, with explicit zero checks.
Independent Fraction specialization before reduction
checks all coefficients of the fixed-knot functions;
modular Euclid and a separate quotient-column
surjectivity computation both check the gcds
(optional FLINT agrees). The latter means that
the columns x^j d or x^j E3,x^j E4 span the entire
four-dimensional quotient by F_a; multiplication
operators need no secondary degree guard.
All actual F_a leading coefficients and fixed
denominators are units at the test place. Over
the fixed algebraic coefficient field, normalize
F_a to be monic and reduce at a splitting place;
the residue ranks lift to characteristic zero.
A real common root in any extension would give a
nonzero evaluation functional annihilating the
whole quotient image, impossible. No unknown
clock, factor root or tableau coefficient is reduced.

**Not an extra gate.** If the grade-six prefix bank
only asks J R(a)=0 for an anchored polynomial
with samples σ(r)T(r)/A_*(r), this is tautological.
Indeed the G-root cardinal ℓ_r (degree six, zero
at 0,a) satisfies

    Jℓ_r(a)=β_r^0 S(r)/[β_a^0(1−a)P(a)] .

This follows by applying scalar Fubini to ℓ_r S and
(1−x)P Jℓ_r and then exact Lobatto degree-13 quadrature,
leaving a single site on each side. The product [*]
turns J R(a) into a barycentric sum of σ B_* over P',
which already vanishes for degree at most three.
The proof above uses the distinct grade-five degree
constraint and the later 5-point A-image, not this
tautology or the one-site diagonal Fubini equality.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

This exact arithmetic is not a native proof of the
entire RK or chronology theory. No compiler was used
for this packet.
