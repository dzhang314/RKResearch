# Real DIRK14 invariant cubic divisor: active fourth zero cannot be followed by a dormant fifth

**Scope.** All original real order-14, ordinary DIRK width-19,
full-E11 M5, (k,z)=(2,2), f5=4, F4=Uf, nonzero numerical
q-pools and gamma≠0 hypotheses of the
[invariant cubic-divisor packet](../dirk14-m5-nonzero-pool-invariant-cubic-divisor-repeated-fourth/README.md)
are retained, including gcd(G,S) of degree three and
**pointwise disjoint** w and Uf for the complementary
bank. The surviving active-zero fourth cannot be followed
by a w-zero fifth. Only a w-active fifth remains in the
disjoint cubic-divisor prefix. Nothing here excludes actual
mask overlap or other ordinary width-19 cells.

## 1. The fifth diagonal is truly zero even when the fourth clock is zero

Use the mask-cleared causal matrix T and cuts of that packet
§3. Denote the first three clocks a1,a2,a3, all distinct nonzero
and active, the fourth active origin, and the fifth clock t.
The true five-head chronology ensures t is new and nonzero;
it is not the literal terminal, though a preterminal clock
numerically equal to 1 is not excluded. The compressed bank
is only the stated linear flag, not a new tableau.

Set V3(x)=(x-a1)(x-a2)(x-a3) and p=x V3, of actual grade
at most four after core clearing. Its input vanishes through
the first four retained rows, including the active zero.
The actual commutator K_T p belongs to w P2 there and at
the fifth row by the same grade-six bound as the parent.
All four earlier outputs are zero by causality, at distinct
active clocks. Therefore the multiplier polynomial is zero,
and its fifth output is -T_55² p(t)=0. Since t is distinct
from 0,a1,a2,a3, p(t) is nonzero, so T_55=0. This deduction
does not divide by w at the fifth row.

Consequently T(x^j p) is actually zero through the fifth,
for j=0,1,2: its previous inputs vanish, and the only
otherwise available fifth diagonal was just refunded.
These tests have degrees at most 4,5,6 respectively and
use the true affine/quadratic/cubic error caps. Suppose
the fifth is dormant (w=0). At that row all three
primitive errors vanish and give the true contacts

    J[x^j p](t) = 0,     j=0,1,2.                        (1)

No grade-nine or nonlinear quotient is used.

## 2. Three fixed shape ratios and a necessary amplitude polynomial

Set z_i=a_i/t. By (1), Q(z)=prod_i(z-z_i) is the unique
monic cubic orthogonal to 1,z,z² for z dz on [0,1]:

    Q(z)=z³-12z²/7+6z/7-4/35.

The change of variable x=tz is valid even if t<0;
the nonzero powers of t divide out. Uniqueness follows
from the positive Gram for z dz on polynomials of
degree at most two. The rational defining contacts
are checked directly in both exact backends.

At the fourth active zero the same true T(p)=0,
its primitive and the nonzero head require the affine
multiplier for T(p)-Jp to have zero constant coefficient.
At the first three proper stages, therefore, their
amplitudes w_i are all proportional to J_z[zQ](z_i)/z_i.
Indeed that ratio has the exact quadratic remainder

    J_z[zQ](z)/z mod Q = (4/1225)(-10z²+12z-3).

If the affine slope were zero this nonzero polynomial
would vanish on the three distinct z_i, impossible.
Thus the proportionality uses a single nonzero scalar.

Let the two fixed proper roots of the original S be a,b.
Use the unscaled polynomials, with an indeterminate T
for the unknown fifth clock,

    Q_T(X)=X³-(12/7)T X²+(6/7)T² X-(4/35)T³,
    F_T(X)=-10X²+12T X-3T²,
    P0(X)=D(X)/[(X-a)(X-b)].

This last division is exact as a polynomial; the
original P=-G/S is a scalar multiple of P0. At each
of the three proper debut clocks other than a,b, w=P
by the original literal terminal relation, including
possible preterminal clock 1. Thus P0(X)=u F_t(X)
at each such regular debut for one common nonzero u.

The three possibilities are exhaustive:

* If all three are regular, write r_0,r_1,r_2 for
  the coefficients of P0 mod Q_T. At T=t the
  two polynomial conditions are
  f01=12T r_0+3T² r_1=0 and f02=-10 r_0+3T² r_2=0.
  These are two necessary minors of proportionality.
* If precisely one is exceptional at a (or b), then
  Q_t(a)=0. The monic quadratic synthetic quotient
  L_T=Q_T div (X-a) specializes to the polynomial of
  the two regular labels. The determinant of the two
  coefficient vectors (P0 mod L_T,F_T mod L_T) must
  vanish at T=t. Use the same conditions with b if
  that was the exception.
* If both are exceptional, Q_t(a)=Q_t(b)=0.

## 3. Exact exclusion of all these univariate fibres

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantDormantFifth.lean
sha256sum -c SHA256SUMS
~~~

At each of the three completely split primes 1237,
202751,202987 the independently implemented modular
long-division and optional FLINT replays find the gcd
equal to a nonzero constant in all four cases at each
of all 30 ordered proper pairs. The six relevant
polynomials (f01,f02,exception-a determinant,
exception-b determinant,Q_T(a),Q_T(b)) have respective
degrees 5,4,5,5,3,3 with nonzero leading residues.
The upper bounds follow directly from the weighted
homogeneity in T and X of Q_T,F_T; for an exceptional
quadratic, X-a division preserves a coefficient bound
of 2-j on its X^j coefficient and hence gives degree
at most 5 for the determinant. In particular f01
and Q_T(a),Q_T(b) have unit leading coefficient in the
corresponding algebraic localization. For the exceptional
and double-exception cases only the degree-three
Q_T(x) leading coefficient is needed.

More explicitly embed the fixed algebraic root field
in the localization at a prime over one such split
prime. The monic D/429 has simple complete split there
and the fixed ordered roots reduce to one of the
enumerated pairs. The displayed leading bounds and checks
give one polynomial with unit leading coefficient in
each hypothesized common zero case; its real root t
would be integral over that localization and could also
be specialized in an extension prime. The other
polynomial would then share a residue root, impossible.
Thus no assumption of bounded t or unearned reduction
of a free real amplitude is used. At 1361 the replay
reports two reversed finite false coincidences; that
prime is not used to prove either exception guard.
The three exact guard enumerations are also kernel
checked on four stock Lean toolchains; the original
causal and localization arguments are mathematical.
