# Real DIRK14 M5 invariant high gamma: cubic divisor, distinct carriers, and no unequal fourth-clock repeat

**Scope.** Consider an original real ordinary order-14 DIRK tableau of
width 19 in the true full-E11 M5 double gain, with core dimensions
(k,z)=(2,2), true invariant F4=Uf, saturated f5=4, nonzero numerical
q pools, and nonzero scalar gamma from the physical relation
bw = gamma q mod Ur. Require the actual terminal multiplier S to have
gcd(G,S) of degree three. This is the simple fixed cubic-divisor slice.
There are exactly eleven head clocks. The proper scalar carriers
cannot all be distinct from their head carriers. If in addition the
original head w is pointwise disjoint from the forward core, the first
five retained forward states cannot contain the unequal-amplitude
repeat of the fourth clock. This does not exclude the active-zero
fourth, actual mask/head overlap, other gcd degrees, unsaturated f5,
or the unrestricted width-19 tableau.

## 1. Four scalar axes from the physical weighted pairing, not a grade-eight square

Use the exact original physical bands, pooled measures B,Q,V and
Cauchy identities of the
[support and residue reduction](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md).
Write P=-G/S. The degree-three gcd means S is a nonzero scalar
multiple of a monic squarefree cubic dividing G, so P is the
complementary quartic; G+SP=0 exactly. No true grade-four head or
square is assumed.

At each root of P, the literal terminal equation (S does not vanish
there) and local orthogonality to Uf imply w=0 on the raw block.
Consequently (bw)_r=gamma Q_r=0 there, and Q_r=0.
Thus the true rational identities are

    C_V = P C_Q,
    C_B = C_L + gamma C_Q/P.

No measured Q pole cancels in the first formula, and none lies at a
P root. Hence n_V=n_Q>=11. Here L is the fixed eight-node Lobatto
quadrature.

For every raw clock r, the actual pooled second moment satisfies

    (b w²)_r = gamma V_r = P(r) (b w)_r.                    (1)

Indeed localize the original covector bw=gamma q+u, u in Ur,
and pair with the local head w. The numerical annihilator D∞=Ann Ur
is clock-invariant and contains w, so every such local pairing
with u is zero. This is not an assertion that w² is in E8,
nor that the amplitudes are all 0 or P(r) at the common roots.
The residue identity then proves (1), including zero pools.

At each of the three S roots, the actual local covector
lambda_r=b|_r*(P(r)1-w) kills w by (1) and kills Uf by the
original bUf⊂Ur pairing. It sees the unit by

    lambda_r(1) = P(r) B_r - (bw)_r = P(r) L_r != 0 .

This holds even when B_r is zero, since L_r is the fixed positive
Lobatto mass, not the physical ordinary sum. Each such block
therefore supplies its own scalar axis independent of all local
head/core axes. The separate literal terminal also supplies a
scalar axis, since G(1)=1 and S(1),P(1) are nonzero.
The exact trace count 17=2+n_w+a_sc, with n_w>=n_V=n_Q>=11 and
a_sc>=4, gives equality throughout. The literal origin always has
an independent unit read, since it has zero pure values. Thus it
must itself be a root of S, not a fifth scalar block. In particular
S has roots 0 and two distinct proper roots a,t of D=L7'/56.
The ordinary masses at all four P roots are zero: at a present
raw block there w=0 and the unit can be represented only by the
core, so its actual b-read is zero. No signs of individual weights
are used.

## 2. The distinct-carrier exit uses only the anchored grades

For each head label r take the actual trace functional t_H=q|_r/Q_r.
Its reads on (1,w,Uf) are (1,P(r),0). At each S root take
t_C=lambda_r/(P(r)L_r), reading (1,0,0). At 0 this is the
first literal forward evaluation; at 1 the literal terminal is
t_C and a head functional there comes from strictly preterminal
physical evaluations (q_s=0). These statements use the
physical pure values and e_s, not separate ordinary pools for
physically repeated 0 or 1.

If both proper S roots have **distinct first chronological
carriers** for t_C and t_H whenever both are present, the
greedy causal replacements of the
[distinct-entrance proof](../dirk14-m5-nonzero-pool-high-head-distinct-entry-exclusion/README.md)
§§1–2 apply to these same trace functionals. In each block
a functional first enters on a raw greedy pivot with nonzero
coefficient; distinct such substitutions preserve every prefix
span. The joint kernel of the 15 calibrated active functionals
in D∞ is exactly Uf by the count above. Erase the remaining two
retained coordinates and reconstruct, giving L0 with L0-I
taking values in Uf, commuting with C and fixing e_s. Define
Theta=L0(P(c)-w). At each active clean receiver it has value
P(c), and all active head and silent reads are zero. In place
of the old actual grade-four v one has the necessary **anchored**
grades directly: w,Cw belong to true F5; C²w belongs to F6;
C³w belongs to F7. Hence C^j Theta belongs to E_(4+j)
for j=1,2,3, with polynomial model x^j P. There is no assertion
Theta belongs to E4.

The six-contact
[terminal-only check](../dirk14-m5-nonzero-pool-high-head-fixed-clean-exclusion/README.md)
§3 now uses exactly these inputs. More explicitly, order the
two proper clean receivers a,t in their actual retained order.
The E5 and E6 commutator inputs C Theta and C(C-a)Theta
force their corresponding calibrated diagonals zero: at the
first pivot the grade-seven error is pure; at the second the
sole grade-eight scalar line H8 is removed by vanishing at
the earlier a where H8(a) is fixed nonzero. The signed lower
triangular calibration commutes with C and all actual advances
through E8, which is contained in D∞; an E9 equality is not used.
Their five clean primitive contacts, and the sixth from

    C(C-a)(C-t)Theta = P(1)(1-a)(1-t)e_s,    Ae_s=0,

are therefore identical to the six independently verified
fixed scalar rows. The displayed equality is literal in the
original tableau: the clean anchors 0,a,t are killed, all other
nonterminal retained values are zero, and the retained last
unit reconstructs the original e_s. The fixed six-by-six matrix
is nonsingular on every ordered pair, contradiction.
This proves the claimed distinct-carrier exclusion **without**
assuming any pointwise disjointness. It does not infer that a
simultaneous carrier requires physical overlap in the current
invariant chart, where amplitudes at an S root need not be 0/P.

## 3. Literal invariant masks and the disjoint forward bank

The original F4=Uf is a coordinatewise algebra. Products of
local grade-four core vectors are genuine terminal-zero F8:
their possible scalar E8 part is only the one H8 line by the
paid moments and anchoring, and evaluating the terminal kills
it. Their head polynomial of degree at most four is killed by
localization at the other (at least ten) head labels. Products
at different clocks are already zero. A finite-dimensional
coordinatewise subalgebra on real coordinates is spanned by
disjoint nonzero class indicators, one per class. For clarity,
choose a linear combination of a basis with different nonzero
values on all distinct nonzero evaluation functionals (avoid
finitely many proper hyperplanes); a polynomial in that vector
with zero constant term gives each corresponding indicator
by Lagrange interpolation, and the zero evaluation class is
discarded. Clock invariance puts each literal class at one
clock. Thus there are exactly two actual masks.

Assume henceforth pointwise disjointness from w. On the literal
mask complement clear scalar polynomial inputs by the two true
grade-four indicators. If T is the actual principal complement
matrix, a scalar p of degree at most six is then advanced as

    T p = Jp + w R_p,
    deg R_p <= 1 (deg p<=4), <=2 (deg p=5), <=3 (deg p=6).

Here J integrates from 0. The actual w,Cw are in F5 and C²w
in F6, and all these inputs vanish on the masks, so their three
advances give w times caps P2,P2,P3. The true commutator
C T - T C - T² on anchored scalar inputs through degree four
lands in w P2, and on anchored scalar inputs through degree
five plus a w times affine input lands in w P3. Applying T
twice is allowed because clearing an intermediate masked output
subtracts only true F4 vectors, whose advance is in F5;
scalar commutation is xJ-Jx=J². These are precisely the
[paid complement hypotheses](../dirk14-m5-zero-pool-invariant-fixed-prefix-exclusion/README.md)
§1 before fixed head placement. They do not use the old
zero-pool conclusion about physical nonterminal clocks.

Apply §§2–5 of the
[invariant five-head lemma](../dirk14-m4-invariant-fourth-five-head/README.md)
to this true graded bank. Dormant origins are removed, equal
nonzero (clock,head amplitude) copies fold only to an earlier
representative, and active origins merge after head scaling,
which preserves the tested first and second steps. This is a
causal compression of linear tests, not of the original
nonlinear tableau. Its prefix alternatives are (i) three
distinct nonzero active labels and then the active zero, or
(ii) four distinct nonzero active labels and an unequal
head-amplitude repeat of the fourth (allowed dormant).
At least eleven distinct head labels occur in this complement.
Even excluding head label zero there are at least ten preceding
nonzero represented states, so the literal terminal cannot be
among the first five. A **preterminal** numerical clock 1 is
not declared absent; if present its active amplitude is governed
by the same nonterminal relation.

## 4. Finite fourth-repeat exit with no fixed assumption on its other three clocks

Take the second type above with four nonzero distinct actual
clocks x_i, t=x_4, active amplitudes w_i, and V4 their monic
hull. The exact unequal-repeat moment lemma (which does not
divide by the repeated row's amplitude) gives

    sum x_i^j (x_i/w_i) / V4'(x_i) = lambda t^(j+2)/(j+2),
        j=0,...,5, lambda != 0.                             (2)

Outside the masks the original terminal equation says
w=P(c) at every nonterminal row with S(c) nonzero. Hence an
unequal-amplitude repeat of nonzero t can only be at an S root.
It is one of the two distinct fixed proper knots; write a for the
other. This justifies the pivot t and no pivot at an origin or
a literal terminal. At the three other debut clocks at most one
is the exceptional label a. At each regular (other) label the
amplitude w_i is exactly P(x_i), including a possible
preterminal clock 1.

Use z_i=x_i/t, z_4=1 and write the normalized quartic
V(z)=(z-1)Q(z). With rho_i=x_i/w_i, (2) says
rho_i/[lambda t^5 V'(z_i)] gives quadrature for z dz on [0,1]
through degree five. Its cubic Q satisfies the degree-one
orthogonality for z(1-z), by applying the quadrature to V(z)
and z V(z). The exact two null columns are

    A3=z³-(3/2)z²+(9/14)z-1/14,
    B2=z²-z+1/5,

so Q=A3+u B2, real u. To see completeness, the P1 Gram has
positive determinant 1/720, giving a single monic quadratic
null direction after the fixed monic cubic.

Let C(z) be the numerator of this normalized rule, namely

    C(y)=integral_0^1 z*(V(z)-V(y))/(z-y) dz.

The divided difference is a polynomial; the degree-three
Lagrange cardinal gives the individual normalized weight
C(z_i)/V'(z_i). Therefore rho_i=lambda t^5 C(z_i).
Define the normalized complementary quartic

    P_t(z)=D(tz)/[429(tz-t)(tz-a)]

by exact polynomial division before evaluation. The original
P(tz) is its nonzero scalar multiple. At each regular debut
point there is one common nonzero scalar nu such that

                         P_t(z_i) C(z_i)=nu z_i.           (3)

* **All three regular.** The second divided difference of
  the linear right side on the three roots of Q is zero. The
  left side is the actual quadrature for (z-1)P_t(z), because
  V'(z_i)=(z_i-1)Q'(z_i) there and the fourth node contributes
  zero. This is degree five, exactly paid by (2). Hence
  integral_0^1 z(z-1)P_t(z) dz=0. The independent fixed-root
  replay gives the opposite for all ordered (t,a).
  In this branch there is no specialization of u.

* **One exceptional at a.** Then z_*=a/t is a root of Q.
  The fixed B2(z_*) is nonzero by the same replay, so
  u=-A3(z_*)/B2(z_*). Let L2=Q/(z-z_*), monic quadratic.
  The remainder of P_t C modulo L2 must equal nu z:
  by (3) their difference is linear and vanishes at its two
  distinct real roots, the two regular debut labels.
  Thus its constant coefficient is zero. The fixed replay
  gives nonzero for all ordered (t,a), contradiction.
  Neither those two remaining roots nor the original stage
  taps are specialized, and no generic-amplitude denominator
  is reduced.

This excludes the unequal fourth-repeat type in the stated
disjoint forward slice. In that slice only the active-zero
fourth and at least one simultaneous proper carrier remain.
Pointwise overlap, if present in the wider invariant cubic
chart, can occur only at a proper S root: outside S, the
terminal relation makes w constant on each nonterminal
mask class, hence zero by its local orthogonality, and the
two mask clocks are nonzero by the first-unmasked-proper
argument of the invariant-five-head note §1 (that part only
uses h,Ah in the core). Moreover h is a true nonzero cubic;
h*w is a true localized (at most two clock blocks)
terminal-zero grade-eight product, thus in Uf by the same
head-zero count as for two masks. Orthogonality and the mask
algebra give h*w=0, so at least one mask is disjoint.
This observation gives at most one possible overlapping
mask; it is not a replacement for the disjoint linear-bank
hypothesis in §3.

## 5. Independent arithmetic and stock checking

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantCubicRepeat.lean
sha256sum -c SHA256SUMS
~~~

For each of four fully split primes the replay verifies the
degree-six fixed polynomial from shifted Legendre, all six
distinct proper roots, the exact Jacobi moments, all 30 ordered
fixed pairs, and three independently computed nonzero numbers:
the regular integrated read, the exceptional quadratic pivot,
and the exceptional constant remainder. Exact rational and
integer lifted synthetic division and direct modular long
division are independently checked, with optional FLINT.
All denominators are units at these primes: the small positive
integration denominators, 429, t, and the checked B2(a/t).
Since the monic fixed D/429 has six simple distinct split
residues, its splitting field specializes at a prime over
each chosen prime (adjoin its integral roots over the localized
integers); all distinct algebraic roots retain distinct image
there. A genuine zero for any real ordered (t,a) would
specialize to a finite zero. This uses no reduction of real
amplitudes, of arbitrary real stage coefficients or of root
locations which are not fixed. Lean checks the arithmetic
products and scalar identities on four stock toolchains.
The grade, causal, and real fixed-root transfer arguments
above are mathematical.
