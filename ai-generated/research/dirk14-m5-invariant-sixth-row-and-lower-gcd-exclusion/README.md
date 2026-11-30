# Real DIRK14 invariant saturated high gamma: a sixth-row obstruction and the remaining lower-gcd exits

**Scope.** Consider an original real ordinary order-14 DIRK width-19
tableau in the true full-E11 M5 gain, with (k,z)=(2,2), saturated
f5=4, F4=Uf, gamma!=0 and nonzero numerical q-pools. This packet
excludes all cases with gcd degree d0=1, and the case d0=2 when no
non-G root of S is an actual head. The latter includes actual
mask/head overlap at the shared proper fixed root. It does not
assume pointwise disjointness. The previously sealed d0=3 and
d0=2 active non-G exits are distinct. No claim about unsaturated
f5, other rank cells, or the unrestricted stage interval is made.

Sections 1–3 are reusable **conditional** linear-bank assertions:
their moment algebra uses characteristic zero and the explicit
nonzero pivots, not reality beyond the chronology and preceding
five-row guards. The applications to original RK data in
Sections 4–6 are real. We do not transfer the underlying
real rank, mask, or signed-moment results to arbitrary fields.

## 1. The exact scalar/head profiles and refunds

Use the genuine mask-cleared linear bank of the
[invariant five-head proof](../dirk14-m4-invariant-fourth-five-head/README.md)
§§1–3, or the true earliest-mask difference version of the
[cubic overlap proof](../dirk14-m5-nonzero-pool-invariant-cubic-actual-overlap-exclusion/README.md)
§2. We detail the changed multiple-clock placements below.
For the following linear arguments every state is of either
ordinary type (scalar profile L(p)_i=p(x_i)) or head-only type
(L(p)_i=0 for every scalar input p). Each genuine head-only
state has nonzero head w_i. Scalar tests are anchored at zero.
The numerical operator C multiplies by the clock even on a
head-only difference row. The head advance caps on w,Cw,C²w
are w times polynomials of degrees 2,2,3. The genuine ordinary
primitive T L(p)=L(Jp)+w times its polynomial error has error
degree at most 1,2,3 for deg p at most 4,5,6, respectively.
Here Jp(X)=integral from 0 to X of p. The commutator
K=C T-T C-T² has w times error degree at most 2 on anchored
scalar inputs through degree four, and degree at most 3 on
anchored scalar through degree five plus w times an affine.
These are the actual grade-six/seven caps. They were paid
by clearing two F4 masks, and consecutive applications of
T remove only F4 directions. No grade-eight scalar leakage
is used. All projection, folding and scaling below commute
with C and preserve these tests and lower triangularity.
These are linear causal banks, not replacement RK tableaux.

When a new sixth state has a new ordinary proper clock u,
the anchored polynomial X times the hull of preceding
nonzero ordinary proper values (at most four) vanishes
on the prior scalar profiles and is nonzero at u. For
a sixth head-only state at a nonzero clock, choose an
anchored polynomial of degree at most four fitting Xw on
all earlier ordinary proper values, and subtract Cw.
This pays the first sixth pivot **if the earlier five have
only ordinary states** (including ordinary active zero).
In the only other fresh head-only refund used here, the
sixth is ordinary active origin and the earlier five contain
a single scalar-zero difference at a nonzero clock r.
Fit (C-r)w on all earlier ordinary proper clocks by an
anchored polynomial of degree at most four and subtract
(C-r)w; the difference row at r reads zero and the
sixth input is nonzero. The earlier proper diagrams
have at most four distinct nonzero ordinary clocks.

In each case the commutator sees no input through
the first five. Its pure multiplier vanishes at their
distinct active head labels. At least four distinct
active labels suffice for its cubic cap, so the
sixth entry is -T_66² times the nonzero pivot input.
Thus the true sixth diagonal is zero. The same refund
for an ordinary unequal-amplitude sixth repeat uses
anchored fit minus Cw: that repeat's proper clock
is nonzero and its normalized actual difference
from the earlier fitted w makes the input nonzero.
For a new ordinary proper row numerically equal
to an earlier head-only row r, with no earlier
ordinary r, use the scalar hull of the genuine
ordinary proper labels only. At the earlier head-only
r this input is zero, and at the new ordinary r
it is nonzero. All these statements apply to the
chronologically compressed **actual** test matrix.
Equal ordinary (clock,head) states and equal
head-only same-clock states fold only to an
earlier representative, preserving all tested
outputs; no later inputs are introduced.

## 2. Five distinct active states and a sixth

Assume the actual five-active-row case of the
[active fifth theorem](../dirk14-m5-nonzero-pool-invariant-cubic-active-zero-active-fifth/README.md)
§1. First three are distinct nonzero ordinary, fourth has
zero scalar profile (active origin or a head-only difference),
fifth is ordinary, head-active and new proper t!=0, with
refunded fifth diagonal. The five numerical clocks are
distinct. All five heads are nonzero. Let D_m denote the
highest divided difference on the first m clocks,
and normalize active coordinates by the head diagonal.
For anchored input X^(j+1) the normalized scalar profile
is X^j rho, where rho=x_i/w_i on ordinary states and zero
on a head-only state. Put M_j=D_5(X^j rho) and
B_j=D_4(X^j rho). The true six paid moments give

    (j+2-sigma) M_(j+1)=(j+2)t M_j,
    (j+2) B_j=sigma M_(j+1),                 j=0,...,5.        (1)

All sigma=0,...,7 are excluded in the real bank,
and M6!=0. Hence M0,...,M6 are all nonzero.
The fourth's numerical value never enters (1),
only its scalar zero and the four nonzero scalar
weights at the other distinct nonzero knots.
See the cited theorem's Hankel and singular
root checks. We use no p=1 scalar probe.

### 2.1 Fresh active sixth

Suppose the sixth is head-active, at a numerical clock
u distinct from the first five, and its diagonal has
been refunded in the true bank. In the normalized
six-active matrix N, D_6 N is supported on the
first five columns and kills 1,X,X² by the head
advance caps. This two-dimensional annihilator is
spanned by D_5 and D_4 (the latter embedded in
the first five; only D_5 reads the fifth).
Write D_6 N=A D_5+B D_4. With
U_j=D_6(X^j rho), the genuine primitives and (1)
give

    U_(j+1)=(j+2)A M_j+sigma B M_(j+1),
    M_j=U_(j+1)-u U_j.

Neither statement requires a nonzero scalar profile
at the sixth, only a nonzero head for similarity.
For ell=j+2 with j=1,2,3, eliminate consecutive
U and divide by the actual M_j!=0. Then

    1=A(1-u/t) ell+A u(1+sigma)/t
           +sigma B(t-u)+sigma² B t/(ell-sigma).

Multiplying by ell-sigma gives a polynomial of
degree at most two vanishing at ell=3,4,5; all
three are legitimate by (1). Its leading
coefficient is A(1-u/t), so A=0 since u!=t.
The remaining affine identity forces B=0
(sigma and t are nonzero) and 1=0, contradiction.
This works even if u=0 or the sixth is head-only.

### 2.2 Dormant ordinary sixth or numerical repeat involving an ordinary scalar

If sixth is ordinary and dormant at a new nonzero
u, the refunded sixth row has first-five columns
only. Normalize its donor columns by the first
five nonzero heads. Its pure advances vanish at
that row, so the same linear functional kills
1,X,X². Its scalar primitive is the ordinary
exact u^(j+2)/(j+2).

If sixth has the same nonzero clock u as an
earlier state i, use instead the cross row

    w_i T_(6,*) - w_6 T_(i,*).

Its pure advances cancel at the common numerical
clock. It is supported on the same first five
columns by the sixth refund. Divide this row
by its nonzero scalar multiplier:
w_i-w_6 for two distinct ordinary head
amplitudes, w_i for old head-only plus new
ordinary, and -w_6 for new head-only plus
old ordinary. Equal ordinary amplitudes fold;
equal-clock pairs of head-only states fold
away after head scaling. There is no division
by a dormant sixth head. The receiver's
remaining scalar primitive is again exactly
u^(j+2)/(j+2).

In either case the first-five normalized row
is A D_5+B D_4. Thus, putting C0=sigma Bt,

    u^ell/M_(ell-2)=ell(A+C0/(ell-sigma))
       for ell=2,...,7.

Compare consecutive ell for ell=2,3,4 using
(1). The following polynomial in ell
vanishes at those three distinct values:

    (ell+1)[A(ell+1-sigma)+C0]
       -(u/t)(ell+1-sigma)[A(ell-sigma)+C0].

If u!=t, its leading coefficient forces A=0,
then its linear coefficient forces C0=0,
contrary to u^ell/M_(ell-2)!=0. If u=t,
the same polynomial simplifies to
A(1+sigma)(ell+1-sigma)+sigma C0.
Hence C0=0 since sigma!=0 and then
sigma=-1 since the nonzero scalar read
requires A!=0. This is the only necessary
exception. No numerical clock has been
perturbed in either mixed comparison.

## 3. Four proper states and a fifth repeat: sixth distinct state is impossible

Suppose the first four states are ordinary, proper,
all w-active, with distinct clocks; their fourth
is t!=0. A fifth unequal ordinary repeat of the
fourth pays the exact four-node moments of the
[invariant five-head proof](../dirk14-m4-invariant-fourth-five-head/README.md)
§5,

    B_j=D_4(X^j rho)=L t^(j+2)/(j+2), L!=0,    j=0,...,5.

The same paid moments hold when the fifth is a
head-only difference at a repeated proper clock:
use the cross row as in §2.2 and its nonzero
scalar multiplier rather than an amplitude
difference. A claimed repeated clock u among
the first four must be the fourth t. Indeed
the true fourth diagonal refund gives
D_4 N=kD_3, and substituting the cross row
moments into that recurrence yields
((j+2)k-1)u=(j+3)kt for two consecutive j.
Thus k!=0 and u=t. The fifth refund at a
head-only repeat uses anchored fit minus Cw,
as already described. No normalization by a
possibly zero ordinary fifth head is used.

For continuing after an ordinary repeat, first
subtract the **earlier actual fourth evaluation**
from that fifth same-clock row and any later
same-clock ordinary copies. Before deleting
rows this is a causal invertible change of
coordinates commuting with C. It transforms
the fifth to a genuine scalar-zero row with
head w_5-w_4!=0. All same-clock zero-profile
head differences, including a mask contrast
there if present later, can fold to this first
head-only representative after scaling.
Identically zero tested rows are discarded.
The earlier four profiles are unchanged;
all scalar and head commutator tests survive
because the full linear bank is conjugated
before harmless folding, and its numerical
profiles are preserved. We have not imposed
new rooted order after nonlinear products.

Take a new sixth head-active state numerical
u distinct from t and the first three clocks,
and refund its diagonal by the §1 scalar
hull or by anchored fit minus (C-t)w for
active origin. Let D be the highest divided
difference on indices 1,2,3,4,6 only.
In the six active normalized bank, D N is
supported on the first five, kills 1,X,X²,
and is therefore a combination of D_4 and
the normalized functional e5-e4 (their clocks
coincide). Call the coefficients A,B.
The fifth scalar rho is zero, while the
fourth is ordinary with rho4!=0. Thus for
U_j=D(X^j rho),

    U_(j+1) = A L t^(j+2) -(j+2) B rho4 t^j,
    B_j = U_(j+1)-u U_j.

Dividing the second equality by t^(j-1)
and using its paid B_j value gives for
j=1,2,3

    L t³/(j+2) =
      A L t²(t-u) -B rho4[(j+2)t-(j+1)u].

The right side is affine in j. Multiplying
by j+2 yields a quadratic identity from
three distinct j, but at j=-2 it would
make L t³ zero. Contradiction. This
does not require sorting the knots and
uses no numerical equality between
ordinary and head-only amplitudes.

## 4. Original saturated geometry and overlap ingress without any pole arithmetic

Use the
[exact support theorem](../dirk14-m5-invariant-high-gamma-exact-support/README.md):
zero is a shared root, the independent scalar axes are
the shared G,S roots plus the literal terminal, and
there are exactly 14-d0 actual head labels. The whole
unit at a complementary fixed G root, if it exists,
belongs to Uf and has w=0 there. At any actual non-G
root of S the terminal identity puts the nonterminal
unit of that clock block in Uf; at numeric 1 it puts
its preterminal indicator there. Thus it has no
unmasked **ordinary** nonterminal rows. At a
nonterminal unmasked nonzero row other than any
shared root, S is nonzero and w is the one fixed
nonzero amplitude of its clock, -G/S. This includes
preterminal numeric 1 when S(1)!=0. Consequently
regular proper repeats fold, and no regular proper
row is dormant.

The invariant F4=Uf has its two literal same-clock
indicator masks. For completeness, the product
of local F4 elements is genuine terminal-zero
grade eight. Its scalar grade-eight line vanishes
at the literal terminal, and its degree-four
head polynomial is zero by localization and the
at least eleven actual head labels. Hence the
products lie in Uf; distinct-clock products
already vanish. A real coordinatewise
finite-dimensional subalgebra has one indicator
per disjoint nonzero character class (by
interpolation on an element separating the finitely
many coordinates), here exactly two. C-invariance
makes each mask a numerical clock class. The same
argument puts h*w in Uf for the actual nonzero
cubic defect h=Ac²-c³/3: it is a terminal-zero
grade-eight product over at most two mask clocks,
with more than four other nonzero head labels.
By ordinary Euclidean orthogonality to Uf and
closure under multiplication by h, h*w=0.
Thus an overlapping mask, if any, is unique
and h is a nonzero constant multiple of the
other mask. At a mask clock with S!=0, the
literal terminal identity makes w constant on
the mask, hence zero by its local orthogonality.
These arguments use genuine F4 and the real
choice of orthogonal head, not sign assumptions
on individual ordinary weights.

Both masks occur at distinct nonzero clocks
before the first unmasked nonzero row. Here
one uses the same original argument as in the
five-head paper: the first physical proper
clock r has h=r³/6 by C2; it is masked. If
the prefix of the first unmasked proper had
only that one numerical proper clock, then
C2 gives the constant r³/6 at every such
previous r and h=0 at every previous zero.
Actual Ah in F4 kills its entire pooled tap
at the unmasked row, leaving inconsistent
diagonals x/2 and x/3 from the first two
primitives. This proves the claimed two
distinct proper mask clocks regardless of
w overlap. In the overlap case write r for
the numerical clock of the overlapping mask.
The other mask carries h, so its tap on the
first unmasked proper row is zero by Ah.
The true h,h4,C2 exact scalar primitives
there give first ordinary proper 2r:
the anchored cubic X(X-r)(X-x) sees only
the killed mask and has integral x³(2r-x)/12
at x. If x=r the first two scalar primitives
already conflict. This pays the half-clock
only in the actual overlap geometry.

Use the causal subtraction of each mask's earliest
physical evaluation before clearing its indicator,
as in the cubic overlap paper §2. All nonzero
same-clock differences of the overlapping mask
fold to one earliest head-only state at r after
head scaling. The other mask has no head and
is erased. On ordinary active origin, anchored
scalar inputs and model outputs already vanish,
so it also folds after head scaling. Every
regular ordinary proper head remains as a
separate numerical label, and there are enough
proper labels for a sixth state after all these
folds, strictly before the literal terminal
(at least ten regular nonzero distinct heads
for d0<=2). No coordinate was reindexed by
sorting its numerical clock.

### Earlier shared-r ordinary copies cannot speed up contrast

Before the first r contrast, at least three
distinct ordinary proper clocks different from
r must have occurred. Suppose at most two
such proper clocks occur. Compare the first
physical r-mask row with the first varying
one as in the known actual overlap proof:
the h and h4 are constant on the mask,
and so is Ah. Thus the differences of pooled
other-mask taps vanish, and the three actual
A c^j moments for j=1,2,3 make the remaining
total differences vanish at each of the at
most three distinct nonzero labels. If there
is no ordinary r, the entire r-mask tap
and the quintic defect g5=Ac⁴-c⁵/5 agree.
Together with Uf and the advances of its
two masks (one already in Uf by Ah),
these generate F5; two pure defects
have minimum grade six, so no product
of two of them is needed in grade five.
Thus the w reads would agree and this
is not the first contrast.

If an ordinary r already occurred, there
are at most three distinct nonzero proper
ordinary labels in the prefix. Let V be
their hull. Every anchored p=XV p0 for
deg p0<=deg V-1 costs at most six and
vanishes on all scalar profiles through
the head-only contrast. Its actual output
there is zero, forcing its head-error
factor to vanish at r. At the earlier
ordinary r receiver the output is also
zero, hence Jp(r)=0. This is impossible
for the full test space: take p0=V/(X-r);
the integral of X(X-r) p0² over [0,r]
is nonzero in the real field, also for
negative r by scaling. This treats the
actual shared r without calculating or
specializing any free zero of s=S/F.
The same low-degree hull argument excludes
an unequal repeat between two earlier
ordinary proper states with at most
three proper labels, using their different
heads to cancel the sole error.

## 5. Full degree-one gcd and the unshared parts at degree two

If d0=1, the only shared clock is origin.
If there is an overlap, it must be at the
unique supported non-G root r of S. There
are **no** ordinary unmasked proper states
at r. This holds for all multiplicities
of S, including other inactive or
nonreal S roots.

Without actual overlap, the five-head
alternatives are already exhaustive
on the ordinary complement. There
are no unequal ordinary proper repeats
or dormant proper states; hence fourth
is active origin, and fifth active proper.
The sixth is a new head-active proper
and the §2.1 contradiction closes this
case without any finite sigma candidates.

For d0=1 with overlap, and for d0=2
overlap at the shared proper a (so r=a),
the first contrast can be fourth, fifth,
or later by the preceding ingress.
If contrast **fifth** after fourth
active origin, take p=X times the
hull of the first three proper labels.
Its affine error vanishes at both
zero and r, two head-active scalar-zero
profiles whose first five inputs are
zero. Thus the primitive is zero at
all three proper labels. Its derivative
is p, zero there and at 0 as well.
The degree-five primitive cannot have
four distinct double roots. This
argument also handles the opposite
order of the two scalar-zero rows.

If contrast fifth after fourth proper
and its r is a new numeric clock,
the actual fourth and fifth diagonals
are both refunded, latter by anchored
fit minus Cw. The nested m=4/m=5
divided-difference contradiction of
the five-head lemma §4 applies unchanged:
the fresh fifth clock r!=0 is distinct,
its head is nonzero, and that proof
requires only some of the first four
scalar weights to be nonzero. Its
M5!=0 follows by backwards recurrence
and Vandermonde on the actual proper
weights, even though the fifth scalar
weight is zero. This excludes new
contrast fifth. The remaining repeat
contrast fifth (only possible at
shared a) is handled in §6.

For contrast **fourth**, the first
three proper ordinary rows are
distinct and off r. If fifth is
active origin the two-head-only
argument just given applies. If
fifth is a proper repeat of an
earlier ordinary label, the early
repeat Gram excludes unequal
amplitudes, or identical states
fold. If r=a and fifth is ordinary
at a, the true grade-four anchored
proper hull pays its diagonal
refund and the three zero primitive
contacts of degrees 4,5,6. Indeed
the input vanishes at all earlier
rows including head-only contrast,
and at the shared numerical a that
contrast cancels the respective
polynomial errors. The fifth
therefore pays each of its literal
J[X^j p](a)=0 for j=0,1,2. Normalized
by a, this gives the monic cubic
Q3=z³-12z²/7+6z/7-4/35 of the
[dormant fifth analysis](../dirk14-m5-nonzero-pool-invariant-cubic-active-zero-dormant-fifth/README.md)
§2, for the three earlier proper
ratios, independent of the fifth
head value. Their real first proper
is 2a, but 35Q3(2)=96!=0.
Thus fifth is a distinct regular
proper, head-active. The sixth is
either a new ordinary proper, new
active origin, or (only for r=a)
ordinary at r matching the previous
head-only. These are precisely the
fresh and mixed §2 cases with u
different from fifth t. Their
diagonals are refunded by the
appropriate §1 inputs and they
are all impossible.

For contrast **after five** in
d0=1, the ordinary first five
have active origin fourth and
new active proper fifth as in
the disjoint branch. Sixth is
either new ordinary proper
or the new nonzero contrast r;
neither can numerically repeat
a scalar row. Section 1 refunds
it and §2.1 excludes it.
This proves all of d0=1,
not just one inactive affine
numerical fibre.

## 6. No active non-G root at degree two, including shared a-mask overlap

The shared roots are 0,a with a
a fixed proper root, and s=S/[X(X-a)]
is affine or constant (real degree
at most one). No other nonzero
ordinary clock is exceptional.
Regular proper ordinary w is
proportional to g(X)/s(X) for
g=D/(X-a), with no equality
imposed at a. Any actual overlap
can only be at a. All remaining
possibilities use the preceding
universal algebra or the two
small field determinants below.

If contrast is fifth at the
earlier ordinary a, then all
four preceding states are proper
(at least three are off a by
ingress). Its fifth head-only
repeat pays the §3 four-node
moments and must repeat the
fourth. Fold later corresponding
a-head differences as there,
and the next distinct proper
head or active origin is the
impossible sixth of §3.
If contrast fourth, §5 already
closed it.

If contrast is after the first
five or there is no overlap,
these first five are ordinary.
The five-head alternatives are
either unequal fourth repeat
at the exceptional a, or active
ordinary origin fourth and new
proper fifth. In the former
case transform and fold the
a block using the actual
earliest fourth scalar carrier
as in §3, including any later
head-only a mask contrast.
The next distinct sixth ordinary
proper or active origin is
impossible by §3. For the
active-origin fourth, consider
the fifth and sixth as follows.

* A dormant fifth must be at
  a. Its zero primitive contacts
  give Q3 above; its three earlier
  proper amplitudes are proportional
  to F3=-3+12z-10z² by the same
  exact true affine error of the
  dormant-fifth theorem §2.
  Their rational terminal profile
  gives g(az) proportional to
  s(az) F3(z) at those three roots.
  Hence the coefficient vector of
  g(az) modulo Q3 lies in the
  span of F3,zF3 modulo Q3.
  The exact field determinant
  below is nonzero.

* If fifth active, its five
  moments are exactly (1).
  A fresh active sixth (ordinary
  or head-only) is excluded
  by §2.1. A dormant ordinary
  sixth or unequal numerical
  repeat at a (ordinary, or
  the a-mask contrast) is
  excluded by §2.2 except
  u=t=a and sigma=-1. For
  this exception the earlier
  three ordinary proper rows
  are regular and all distinct
  off a. The active fifth
  moment shape at sigma=-1 gives

      Q=z³-(3/2)z²+(9/14)z-1/14,
      F=6-30z+30z².

  The same affine primitive
  now gives their amplitudes
  proportional to F. So the
  terminal profile gives
  g(az) in the span of F,zF
  modulo this Q. The second
  fixed determinant is nonzero.
  The possibly nonzero earlier
  fifth at a is not treated
  as a regular amplitude.
  All sixth diagonal refunds
  use §1, including head-only
  a after earlier ordinary a.

The two determinants are at
the original coefficient field
Q(a); no \xi or \sigma
requires specialization. If
Q is its stated monic cubic
and F the corresponding
quadratic, the determinant is
the three coefficient rows
of g(az), F, zF modulo Q
in ascending order. Exact
rational division gives,
in ascending powers of a,

    dormant: [5670,-78750,375375,-800415,783783,-287001]/35,
    sigma=-1: [68040,-850500,3742200,-7484400,6949800,-2432430]/49.

Their rational gcds with D
are both 1, so they cannot
vanish at any real fixed
a. The independent split
prime checks give products
(336,377), (1327,1220),
(175620,149643), and
(147063,8297). The field
nonvanishing alone is also
valid in characteristic
zero; the original mask
and chronology conclusions
were specifically real.
This closes the stated no-
active-non-G degree-two fork.

## Replay

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantSixthRows.lean
sha256sum -c SHA256SUMS
~~~

The Python standard-library
exact coefficient replay
proves both rational gcds
and directly checks all
fixed residue products.
Optional FLINT independently
recomputes monic divisions
and determinants. Stock
Lean checks the ring
recurrences/finite
differences used by the
conditional sixth-row
tests. The physical grade
and real rank reductions
remain mathematical.
