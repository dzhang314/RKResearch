# Real DIRK14 width 19: the affine saturated two-root fixed-quintic case is impossible

**Exact scope.** Real ordinary order 14, width 19, full E11, original
M6 double gain E7 to E8, true k=0,z=2, nonzero numerical q pools,
genuine affine reflected d=q(C−ρ), and f5=4. In the original
terminal e_s=G(c)+u_s+w S(c), G=xD, deg S<=3, suppose
F=gcd(G,S) has degree exactly two. This packet excludes the
case where the reduced quintic f=G/F is **nonzero at the
literal origin 0**. It covers both matching and nonmatching
reflected/forward factors, including matching at 0 or the
omitted proper knot. The reduced quintic with f(0)=0 and
the unsaturated case are separate. No new unrestricted
DIRK14 stage bound is asserted.

## 1. Exact original-grade fit away from the reflected pole

Use the [original M6 flags](../dirk14-m6-original-low-core-exits/README.md)
and §1 of the [affine saturated support proof](../dirk14-m6-corefree-two-forward-affine-saturated-coprime-terminal-exclusion/README.md).
In particular actual F5=U_f+wP1, F6=U_f+wP2, F7=U_f+wP3,
B8=P7(c)+U_f+wP4, M5=qℓ P2, M7^0=qP5, ℓ=x−ρ.
The true d annihilates E10, but q only necessarily kills
E7. The numerical qP11 and qwP7 moments are zero.
At a label the full physical trace is (1,U_f,w).
For a localized u∈U_f, d u and b u are pointwise zero.
Therefore each off-ρ core direction is a literal b=q=0
coordinate ghost; the pole core of dimension r costs
at least r raw-numerical support losses. Separate from
these core losses is the marked terminal q_s=0.
All raw q support is on at most sixteen numerical labels.

Set g=S/F, deg g<=1, with f,g coprime and f nonzero at
both F-roots. The actual dZ with Z=f(c)+g(C)w is supported
at those two labels (outside them use d times the literal
terminal). At the reflected pole d=0, regardless of its
numerical clock. The genuine dZ,d(CZ) give each local
linear pool zero (Z∈E5, CZ∈E6). The two true grade-ten
products d(Zw),d(Z·Cw) give each local companion pool
zero because w,Cw are true F5. Off ρ the d-live rows
are q-live and the trace restricts to (1,w), hence at
most two such rows occur and their actual amplitudes
differ if two. At a common root where g!=0 the two
paid linear equations are equivalent to the first
and second centered Z equations, so force pointwise
Z=0 on all d-live rows. At a common root where g=0,
f!=0, and the same equations give both local d and
dw pools zero; they force no raw d-live row there.
This treats repeated roots of S as well: roots of G
are simple, but a reduced g may vanish at a common
clock. No root is divided before its guard.

Consequently, after the constant sign/head normalization
and rescaling f to monic, write P=f (up to that scale),
so every q-live off-ρ row satisfies g w=P. The true
q linear read on the E5 vector P(c)−g(C)w gives

    g(ρ) W_ρ=P(ρ) Q_ρ

for the actual numerical q,qw pools Q,W. If g(ρ)=0,
coprimality implies P(ρ)!=0; define a **numerical**
λ_ρ=W_ρ/P(ρ) rather than dividing a raw entry there.
Otherwise use Q_ρ/g(ρ). At all other supported labels
use Q_x/g(x), whose denominator is guarded above.
Then Q=gλ and W=Pλ numerically. It is a nonzero
measure on raw-q-supported labels. Coprimality and
dimensions give

    λ(g P11)=λ(P P7)=0  =>  λ(P12)=0:
    dimensions 12,8, intersection 7, top degree 12.

At an off-ρ q-live label, all raw live amplitudes
there equal P/g, so the actual trace allows only
one primitive raw q-live row at that label. Every
w-head in the entire tableau is q-live: bw∈M5, so
q_i=0 at a head would imply b_i=0 and its literal
e_i∈U_f by the
[original literal axis criterion](../dirk14-m6-corefree-two-forward-constant-full-fourth-exclusion/README.md)
§1. That contradicts w being orthogonal to U_f.
This also covers a raw pole head with q=0.

Saturation gives bw=qℓ B and b Cw=qℓ B' with
deg B,deg B'<=2. Comparing pointwise xB=B'
at the at least twelve off-ρ nonzero q support
labels forces the actual B to be affine or
constant. Thus throughout

    b w=qℓ B,     deg B<=1.

By hypothesis P(0)!=0, so its five roots are
proper fixed roots and it omits one proper
fixed a. Thus P=D/[429(x−a)], and the common
hull F is x(x−a). Both P(0),P(a) are nonzero.
The actual E6 contrast ℓ(C)[P(c)−g(C)w] with
off-ρ literal ghost axes cleared is clean-only
and pointwise q-silent everywhere: all real
pole values are erased, and outside ρ this
uses the exact pointwise fit and the fact that
all heads are q-live. Its scalar value on a
clean is ℓP there, and the clean clocks belong
to the fixed Lobatto grid. The ordinary
degree-seven Lobatto cardinal reads cost at
most thirteen and therefore determine each of
the fixed clean weights at 0,a,1 other than
the possibly erased label ρ. It is crucial
that the erased direction need not have raw
q equal to zero.

## 2. Nonmatching denominator, including the endpoint and anchor

Suppose g(ρ)!=0. If g is affine, the measure ν=λ/g
is defined on all support, and the true d(w²)=0 gives
ν(ℓ P²)=0. Here the equality holds at the **whole**
pole: d is zero there, matching the factor ℓ, with
no claim of a pole square fit for q. Meanwhile
ν(g P12)=0. The polynomial ℓ P², of degree eleven,
is coprime to g, so complements gP12 in P13.
If g is constant normalize it to 1, set ν=q
numerically, and use the true d((Cw)²)=0:
its exact numerical model is ν(ℓ x² P²), degree
thirteen, because the d pole value vanishes.
Alongside the base P12 moments, this again gives
ν(P13)=0. In either case Q=g²ν numerically (for
g=1 this means Q=ν), all its denominators are
guarded, and the support of nonzero ν and
nonzero numerical q pools is the same.

At least fifteen labels are required. If ρ is
neither 0 nor a, both those physical clean rows
are q-silent by the paid contrast, independent
of the separate literal terminal/core losses.
Then at most fourteen even raw-supported labels
can occur, contradiction. We are left with
ρ∈{0,a}; the other fixed row still gives one
additional silent loss, so there are exactly
fifteen labels and equality in the support cap.
The actual pole pool Q_ρ must be nonzero.
Indeed if it were zero, W_ρ=0 as well by the
linear fit, and localized raw q annihilates
all of (1,U_f,w) there (q U_f genuine E6);
therefore raw q is identically zero there.
Then all core axes are literal b=q=0 ghosts,
even at ρ; the actual E5 unshifted contrast
P(c)−g(C)w with their values cleared is fully
quiet and clean. Its fixed ordinary reads
supply both 0 and a as separate quiet rows,
reducing the cap back to fourteen. This is
a literal trace argument, not identification
of pooled silence with raw silence.

Write the sharp ν weights as η/(ℓ P_T K_0)'
with η!=0, P_T the hull of its t present P-root
cleans and K_0 the hull of the 14−t regular
off-pole heads. A present P-root is certainly
off ρ since ρ∈{0,a}. The actual w=0 at each
such row gives B=P_T B1 (allow B1=0).
At an offpole head the actual ratio
b/q=ℓ g B1/P_U, P_U=P/P_T; combining it
with q=g²ν gives exactly the ordinary
head residues

    η g³ B1 / (P K_0).

The degree gap is at least fifteen, since
the numerator has degree at most 4−t and
the denominator degree is 19−t. Thus these
residues kill P13. Their difference from
actual ordinary deviation from the fixed
Lobatto rule is confined to the five P-roots
and ρ: at all regular heads the residues
were derived from the actual taps/weights,
and the two fixed clean weights outside ρ
among 0,a,1 are already paid. Existence of
any additional q-silent head is impossible,
and all core weights are b-silent. The
ordinary moments therefore make the
remaining localized difference zero by
scalar Lagrange interpolation. In particular
actual ordinary mass at ρ is the **fixed
positive** Lobatto β_ρ^0, since this rational
deviation has no pole there. If b_i!=0 in
that block, pointwise b w=b U_f=0 implies
the row is clean. By the full trace there
is just one such actual physical clean, and
it is the literal origin if ρ=0.

Equality in the support count now contradicts
that clean. Write r for the dimension of
U_f at ρ and m_ρ for the total number
of raw rows at the pole. It is not the
literal terminal (ρ=0 or a). The pole's
nonzero raw q annihilates its local core,
so m_ρ>=r+1. There are 2−r literal off-pole
ghost coordinates; separately count the
literal terminal and the one already-quiet
off-pole row among 0,a. Thus the fifteen
live numerical labels satisfy

    15 <= 19 − (2−r) − 2 − m_ρ + 1
       = 16 + r − m_ρ <= 15.

Hence m_ρ=r+1 and the **actual** local
kernel of q is exactly U_f there. The
actual centered vector
w−[P(ρ)/g(ρ)]·1 belongs to that kernel by
the true linear centroid. It is nonzero
on the ordinary clean row: w and all core
entries are zero there, but P(ρ)/g(ρ)!=0.
Contradiction. No separate assertion about
the raw q entry of that clean is needed.

## 3. Matching denominator and the correct E8 surplus

Suppose g(ρ)=0. The affine g is proportional
to ℓ; rescale w to take g=ℓ. Formula §1 gives
λ(P12)=0 and W=Pλ, Q=ℓλ. The actual d(w²)
read equals

    0 = λ(P²) − λ_ρ P(ρ)²,

because the off-pole rows fit w=P/ℓ, while all
physical d entries at the pole are really zero.
The first term vanishes (degree ten), so
λ_ρ=0. Then Q_ρ=W_ρ=0 and the full local trace,
including the true q annihilation of local U_f,
gives **raw q=0 at the pole**. No numerical
division of its physical q entries was used.

Thus both forward core axes are literal
b=q=0 ghosts. Indeed b u=0 everywhere,
and once pole q is zero the offpole axis
criterion applies equally to each touched
pole row. The true E5 contrast

    R=P(c)−ℓ(C)w−Σ_i P(τ_i)H_i

using the two actual grade-five ghost axes
is pointwise q-silent, clean-only, with
value P on cleans. It is supported exactly
at literal origin, first proper clean a,
and literal terminal, with their exact
fixed positive weights and separate
physical coordinates. The first-clean
fact is the [quiet clean lemma §1](../dirk14-m6-corefree-affine-quintic-clean-exclusion/README.md),
which uses M7^0=qP5, not d=q. No other
q-silent proper clean can occur, and no
other raw q-silent physical row can exist
besides these three or the two ghosts:
otherwise it is not a head (all heads
q-live), hence is clean or one of those
axes. Each live label is unique by the
actual local trace and equal live w.
Therefore there are exactly fourteen
q-live raw rows and distinct numeric
labels, all off ρ. The sharp λ law
is η/(P_T K)', η!=0, standard from
λ(P12)=0.

A decisive excess-grade payment does **not**
require a grade-four head. Let Z be the
actual numeric vector with entries w_i²,
without assuming it is a pure grade-eight
product. On all physical rows d Z has the
model λ P² (zero at silent rows). Hence
d Z paired with scalar P2 is zero by
λ(P12)=0, and the true annihilator
E8=Ann(qℓ P2) puts **this very vector**
in actual E8. But

    q Z = λ(P²/ℓ) ≠ 0.

Indeed division of P² by ℓ leaves the
nonzero remainder P(ρ)² and a polynomial
of degree nine, already killed by λ.
If λ(1/ℓ)=0, the nonzero measure λ/ℓ
on fourteen labels would kill both
ℓ P12 and 1, hence all P13, impossible.
Thus E8=B8+R Z, with B8=Ann(qP3).
Pointwise b Z=(bw)w=q B P, including
q-silent entries since w=0 there. This
is orthogonal to b-tested scalar P5 by
true q P11 (degree 1+5+5=11). Also
b wP4 gives degree 1+1+4+5=11 in q
and the two ghost axes are b-silent.
Therefore a true pure F8 vector has
degree-seven scalar model orthogonal
to P5 and anchored at zero, since Z,
the ghosts and w vanish at the literal
origin. Its scalar line is exactly
the fixed H8=L6+L7. This is a numeric
annihilator argument, not an assertion
that arbitrary squares of genuine F5
vectors have grade eight or that q
annihilates the whole actual E8.

## 4. Matching two-cut payment in true grades

The actual grade-six shifts CR,(1−C)R
now feed the standard clean pivot:
T=J[xP], S_int(x)=∫_x^1(1-t)P(t)dt,
δ_a aP(a)=T(a)!=0, and actual K_A(CR)
at a is −δ_a² aP(a). Normalize its
scalar to H8 as just paid. Both genuine
forward vectors are zero before that
raw row. At each regular live head
w=P/ℓ, with denominators nonzero.
Let j be the number of head labels
before a, with K=ΩΛ their early/late
hulls. The true E7 head cap wP3 and
the actual E8 model B8+R Z give

    N=ℓ T+P U3=Ω A_*,                   deg N<=8,
    N_K=ℓ² H8+ℓ P U4+κ P²=Ω C_*,       deg N_K<=10.

Indeed Z=w² at those heads and the
second equation multiplies by ℓ².
The same formula permits possible
coincident head or ghost numerical
labels without merging physical rows.

At a present P-root clean q is live
and w=0, so B=P_T B1 (allow zero).
At any head b/q=ℓ² B1/P_U and q=ℓλ,
so the ordinary deviation residues are

    η ℓ³ B1/(P K).

As before they agree on heads, the
ordinary 0,a,1 masses are already
fixed, and their degree gap is at
least fifteen, giving vanishing
ordinary P13 moments. All remaining
discrepancy is confined to the five
P-roots and is zero by Lagrange.
Consequently the usual true reverse
input b(1−C)R gives the actual row a,
with scalar-plus-signed model b S_int
plus q R5, deg R5<=5. This difference
is in M7^0 by pairings with E6 costing
6+7<=13 and the actual terminal-zero
condition. Its late row zeros prove

    R_* = ℓ² B1 S_int + P_U R5 = Λ B_*,
    deg R_*<=10−t,   deg B_*<=j−4.

At P-roots r this exact compensated
value is −β_r^0 P'(r)K(r)S_int(r)/
[η ℓ(r)]: use the actual later clean
tap at present roots, and the ordinary
deficit of the displayed residues at
missing roots. All ℓ(r) are nonzero
by coprimality. Multiplying by N(r)
=ℓ(r)T(r) gives η A_*B_*=F_a after
the five exact interpolation values,
the fixed quartic of the
[five-site analysis](../dirk14-m6-corefree-fixed-quintic-seven-head-chronology/README.md).
Both degree caps attain their maxima.
For j*=j+1, this gives 5<=j*<=9 and
degrees 9−j*,j*−5 for A_*,B_*, while
deg C_*<=11−j*. The actual second
forward relation at all five P-roots
is C_* T=ℓ A_* H8, using N_K(r)=ℓ(r)² H8(r).

For j*=6,7,8, map genuine grade-six
input coefficients R0 (deg<=6 with
anchors 0,a) and D2 (deg<=2) to
ℓ R0+P D2 in P7. Both dimensions are
eight; a kernel implies R0=P J
with deg J<=1 and two distinct
zeros (P(0)P(a)!=0), hence zero.
Set the value to Ω, degree 5,6,7.
The true input R0(c)+w D2(c), with
both actual ghost values cleared at
grade five, is exactly zero through
the raw a; its true E7 A-image gives
a head polynomial ℓ J R0+P D3 of
degree <=8 divisible by Ω. At each
P-root R0=T/A_* and the quotient
must fit A_* J R0/T of degree 9−j*.
These are the exact fixed cubic,
quadratic and linear fit exclusions
of the [coprime scalar proof](../dirk14-m6-corefree-affine-reflected-coprime-dual-exclusion/README.md).
They use the actual wP2 input, not an
unpaid wP3 input.

For j*=5 use degree<=5 scalar R0
with anchor 0 and degree<=1 D1.
The same map is now onto P6 (both
dimensions seven; kernel constant
J and the anchor kill it). Set the
respective targets to Ω and xΩ.
The ghost clearing and actual input
wP1 are genuine grade five; the
true pure grade-seven commutator
vanishes at the actual clean a and
its nonzero square diagonal forces
R0(a)=0 for both inputs. The two
scalars R_0,R_1 then differ by
R_1−xR_0=P J of degree<=6, with
J affine vanishing at 0,a, so
R_1=xR_0 and deg R_0<=4. It equals
T/A_* on the five P-roots, with
A_* proportional to F_a. The fixed
constant-forward-factor two-anchor
test excludes this actual fit.

For j*=9 the actual C_* has degree
at most two, with A_* nonzero constant,
so ℓ H8/T must fit degree at most two
on all five P-roots. The checked
affine-multiplier obstruction in the
coprime scalar proof §5 excludes
this for any real ρ: the degree-four
coefficient forces one fixed ρ, and
then the degree-three coefficient is
nonzero. In particular no restriction
on the sign, size or fixed-grid status
of the matching root has been used.

This completes the matching fork and,
with §2, the entire two-common-root
case having f(0)!=0.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay re-executes the two pinned
fixed arithmetic parents, including
characteristic-zero guards at all four
split places. No moving raw abscissa
is reduced, and no new Lean claim is
made.
