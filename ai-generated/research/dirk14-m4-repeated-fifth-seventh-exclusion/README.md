# DIRK14 width-19 M₄ invariant F₄: no repeated fifth in the one-axis local-marker branch

Use the real width-19 order-14 ordinary DIRK C(2), terminal-one
full-E₁₁ M₄ chart with f₄=2 and f₅=4. This excludes the repeated
proper fifth type of the
[exact five-head linear bank](../dirk14-m4-invariant-fourth-five-head/README.md)
provided its repeated clock has at most two distinct unmasked
head amplitudes. In particular the premise holds throughout
**k=1, d=D₃∈U**, the one-dimensional reverse-core branch where
the actual cubic reverse mark is local. We do not assume that
it holds at every k=2 clock.

To see the premise at k=1 and d∈U, the full local E₉ trace
on unmasked rows is the span of the unit and w; the two
literal mask indicators can be treated separately. A
putative set of three unmasked rows at the same clock
with distinct w has a local one-dimensional annihilator
inside U. Since d spans U and w² is genuine F₁₀
(w∈F₅), this annihilator must also kill w². The local
three-point Vandermonde contradicts that. This argument
does not require the two actual signed b weights at a
repeat to be equal, or either of them nonzero.

## 1. The fixed contact and its signed Jacobi shape

The compressed mask-complement bank first has four distinct
proper active clocks a,b,c,t, then a fifth state at t with
different w (it may be dormant). This is the actual
repeated fifth architecture of the cited bank. The true
terminal e_s=G(c)+u_s+w S(c), G=xD, deg S≤3, gives
G(t)=S(t)=0 by subtracting the two distinct amplitudes.
Both rows are nonterminal (there are at least seven
distinct w labels). Thus t is one of the six interior
D roots. Normalize by t so that this proper repeat is
at x=1; the original Legendre profile, when used below,
is evaluated at t x, not at x.

The signed fourth/fifth contact in the earlier bank
gives a quadrature on the four first proper clocks,
exact for x dx through degree five. Put V₃=(x−a/t)
(x−b/t)(x−c/t), V₄=(x−1)V₃. Testing V₄ against
1,x gives V₃ orthogonal to 1,x with weight x(1−x).
Consequently for some real λ,

    V₃=x³+(λ−3/2)x²+(9/14−λ)x+λ/5−1/14.

Equivalently V₃ is monic J₃+λ J₂ for this Jacobi
weight. Because its roots are distinct and avoid 0
and 1, λ≠±5/14. For a root y of V₃ the paid cofactor
I(y)=∫₀¹ x V₄(x)/(x−y) dx equals

    I(y)=−(140λy−70λ+140y²−140y+27)/840.

The moment coefficient at y is proportional
to I(y)/V₄'(y), and the bank's contact coefficient
is proportional to (y/w_y)/V₄'(y) with the same
global factor at all four sites. A common nonzero
scaling of w therefore gives w_y=y/I(y) at the
three V₃ roots. All those I(y) are nonzero by the
actual nonzero proper head and scalar values.
Nothing here requires positive physical weights.

## 2. Sixth read, and the exact septic over the fixed contact field

Set U_j=J[x^j V₄], j=1,2,3, where J integrates from
0. The degree-five and degree-six anchors xV₄,x²V₄
have zero prefix through the first five retained
rows. If the sixth is a new proper label, the
degree-five commutator cap wP₃ and its four earlier
distinct active labels make it identically zero;
at the new pivot this refunds the diagonal.
If the sixth is a repeat, or zero, the anchors
are already zero there. Thus both numerical
advances vanish through the sixth in all cases.

The primitive errors are w times degree two and
three. Subtracting their two actual readings at
x=1 shows the head polynomials vanish there
(and the scalar U_j(1) is zero for j=1,2).
The remaining affine and quadratic factors are
uniquely prescribed at the three V₃ roots using
w_y=y/I(y). They are

    A₁=(588λ²+560λx−280λ+25)/1764000,
    A₂=(6860λ²x−1372λ²+6720λx²−4760λx+560λ+225x−25)/12348000.

Consequently the next row obeys U_j=(x−1)w A_j,
j=1,2. Direct integration gives U₁=x²(x−1)² P₁,
U₂=x³(x−1)² P₂, with

    P₁=(84λx−42λ+70x²−70x+15)/420,
    P₂=(70λx−28λ+60x²−55x+10)/420.

The reduced quadratics have resultant
(14λ−5)(14λ+5)²/1037232000. A new dormant proper
label could not kill both profiles; nor could an
unequal repeat at one of the V₃ roots, by comparing
the two actual amplitudes there. A third distinct
head at 1 is excluded by the premise. An active
zero would give A₁(0)=A₂(0)=0, and their factored
constant terms force the forbidden λ=5/14.
Therefore the sixth is new proper and active.

The exact cross identity is

    A₂ U₁−A₁ U₂
       = x²(x−1)² V₃(x)(1372λ²+1120λx−560λ+25)/24696000.

At the fresh label this forces λ≠0 and
u=(560λ−1372λ²−25)/(1120λ), the normalized sixth
clock. It is distinct from 0,1 and the three V₃
roots. The exact replay also checks units for
A₁(u) and U₁(u) on all needed algebraic fibres
below. Alternatively A₁(u) is a nonzero multiple
of (14λ−5)(14λ+5) and P₁(u) is a nonzero multiple
of its square over λ². Thus w_u=U₁(u)/[(u−1)A₁(u)].

Write D_t(x)=D(t x)/(x−1), polynomial since D(t)=0.
The common head normalization absorbs the factor t
in the original terminal identity. As S(t)=0, define
Q_t by rewriting its true proper nonterminal relation
as

    x D_t(x)=Q_t(x) w,          x≠1,

where Q_t is a polynomial of degree≤2. At the three
V₃ roots, w=y/I(y) forces Q_t=[D_t I] mod V₃.
Therefore the genuine terminal condition at the
fresh sixth implies

    L₆(u)=0,   L₆=A₁ D_t−x(x−1) P₁ Q_t.

The displayed remainder formula makes V₃ divide
L₆ identically (each V₃ root kills it, equivalently
by direct polynomial division). Let R₃=L₆/V₃.
On the actual fresh label R₃(u)=0. Multiplying
by (1120λ)³ defines a polynomial T(λ,t) of degree
at most seven in λ. The replay computes each t^j
coefficient formally in Q[λ]; its only contribution
to degree seven is exactly −6594932344 t⁶/25.
This is important for coefficient-field transfer.

## 3. The actual seventh and the two paid primitive conditions

The split-place tests below show the following
quantities cannot vanish on T(λ,t)=0 for any
of the six contact roots t:
* V₃(r/t) and u−r/t for every other D root r;
* (A₂−uA₁)(0).

An unequal repeat at any former proper label
except 1 would require that its actual physical
clock be a D root (subtract the terminal relation
at the two w amplitudes, with neither row literal
terminal). The first bullet rules these out.
The repeated 1 already has its two states.
The dormant origin is omitted by the bank.
A putative active zero at the seventh, applied
to the next degree-six anchor below, would give
(A₂−u A₁)(0)=0, with no diagonal assumption.
This is the second excluded bullet. A seventh
state exists and is not terminal: the first six
have only five distinct active w labels. It remains
to exclude a fresh proper seventh, dormant or active.

Let V₅=(x−u)V₄ and anchor xV₅ of degree six.
The actual grade-eight commutator in the
mask-cleared bank can have scalar leakage in
H₈(t x), where H₈ is shifted L₆+L₇, plus w
times a degree-four polynomial. Indeed before
clearing, the grade-eight error lies in the
canonical E₈; scalar degree≤7, origin anchor and
test through degree five give exactly the H₈ line.
The mask corrections lie in F₆ or below for a
two-step commutator because both masks are
genuine F₄; they add no scalar leakage. Same-state
compression preserves both steps in the paid
linear bank. The error vanishes at both repeated
clock-1 reads by causal zero input. Subtract the
two w readings there; H₈(t)≠0, so the scalar leak
vanishes. (This fixed unit is explicitly checked
at both splits.) The head polynomial then
vanishes on the five distinct old active labels.
Thus the commutator is zero and the new proper
seventh has zero actual diagonal in the reduced
bank. This proof refunds only the degree-six
commutator, not a degree-seven one.

The numerical advances of xV₅ and x²V₅ are
therefore zero through the seventh. Their profiles
are J₆=U₂−uU₁ and J₇=U₃−uU₂. The degree-six
primitive has head cap cubic and no scalar leak;
the two equal-clock readings force an x−1
factor. On the old proper active labels away
from 1 its residual is already given by

    J₆=(x−1)w B₂,      B₂=A₂−u A₁.

This is the unique degree-at-most-two factor
in the head error because it is fixed on the
three V₃ roots (and fits u by the sixth reads).
This same equation proves the active-origin
test mentioned above when x=0 is the new state.

The degree-seven primitive has error in F₈,
hence scalar leakage in H₈(t x) and head degree
at most four. The two clock-1 readings leave
the x−1 head factor and determine the scalar
coefficient. Write the corrected primitive

    J̃₇(x)=J₇(x)−J₇(1) H₈(t x)/H₈(t).

It vanishes at both x=0 and x=1. We have
J̃₇=(x−1)w B₃ with B₃ cubic, fixed by its
values at the three V₃ roots and u:

    B_old = [I J̃₇/(x(x−1))] mod V₃,
    B₃ = B_old + (J̃₇(u) A₁(u)/U₁(u)−B_old(u)) V₃/V₃(u).

The symbolic divisions by x,x−1 above are
exact. Every scalar denominator other than
the harmless fixed integers has already
been guarded. The new row need not have
nonzero w for the two stated primitive
equations to hold.

Applying the terminal identity at the
fresh seventh, and eliminating its physical
w by multiplication, gives two necessary
polynomials at its unknown label:

    W₁=Q_t J₆/(x−1)−x D_t B₂,
    W₂=Q_t J̃₇/(x−1)−x D_t B₃.

The **known** factor xV₃(x)(x−u) divides
both, by the anchored origin and the
actual four earlier matching labels.
Their quotients have degrees at most
three and four. Because the seventh has
a fresh nonzero label, these two quotients
must have a common finite root.

## 4. Exact coefficient-field dispatch

Choose p=1237 or 1361, at both of which
D splits simply with leading 429 a unit.
For an actual t, use a place above p; its
reduction must be one of the six recorded
values. The leading −6594932344 t⁶/25 of
T is a unit at every such place. After
making it monic the actual λ is integral
there, and reduces to some root in the
algebraic closure of the residue field.
We do not assume the seven roots are
distinct, or that they belong to F_p.

The replay tests all of the denominator,
prior collision and active-origin gates
as units in F_p[λ]/(T). It constructs
B₂,B₃ and the two fixed quotients by
**monic polynomial division** (so the
characteristic-zero stripping commutes
with reduction). The 7 by 7 Sylvester
determinant of the quotient polynomials
is a unit in this same quotient ring
for all six t choices at both p. The
determinant uses division-free expansion,
and fixed degrees three and four suffice:
a common finite root forces its vanishing
even if specialized degrees fall. The
actual λ may be reduced because its
leading coefficient is paid; we make
no integrality assumption about the
unknown seventh stage clock. This is
a characteristic-zero nonvanishing
certificate, not a search for a tableau
over a finite field.

Together these exclude the repeated
proper fifth in the stated local
amplitude scope, in particular the
entire such type at k=1,d∈U.
The other fifth types and other M₄
branches do not follow from this result.

    python3 -B replay.py
    lean -j1 RepeatedSeventhScalar.lean
    sha256sum -c SHA256SUMS

Standard-library Python checks the
rational scalar identities, exact degree
and split algebraic certificates. Stock
Lean checks the cleared cross polynomial,
the equal-clock difference and terminal
multiplication. The causal grade transfer
and full branch dispatch are mathematical.
