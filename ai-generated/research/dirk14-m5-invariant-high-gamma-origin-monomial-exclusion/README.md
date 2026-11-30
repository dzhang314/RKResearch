# Real DIRK14 invariant saturated high gamma: sole-origin terminal monomials are impossible

**Scope.** Consider an original real ordinary order-14
DIRK width-19 full-E11 actual M5 double gain, (k,z)=(2,2),
saturated f5=4, invariant F4=Uf, nonzero numerical q-pools
and gamma!=0. Then the actual terminal multiplier S cannot
be a nonzero scalar multiple of x, x² or x³. These are the
three possible multiplicities when its **only algebraic
root** is the literal origin. This is a genuine gcd-degree-one
exclusion, not the whole gcd-one cell, not a conclusion
about unsaturated cases or the unrestricted stage bound.

## 1. The genuine prefix has no exceptional proper amplitudes

Set S=κ x^(h+1), h=0,1,2, κ!=0. The
[exact support count](../dirk14-m5-invariant-high-gamma-exact-support/README.md)
gives 13 actual head labels and independent local scalar
axes only at the literal origin and terminal labels.
At a proper D-root, w=0 by the true terminal identity,
and the local unit lies in Uf, so every raw row at that
root belongs to the mask support. This is stronger than
its numerical ordinary mass being zero.

As in §3 of the
[invariant cubic-divisor treatment](../dirk14-m5-nonzero-pool-invariant-cubic-divisor-repeated-fourth/README.md),
the **true** F4=Uf is a two-indicator algebra:
products of two local grade-four vectors have
grade eight, terminal-zero scalar line vanishes,
and their quartic head term vanishes at all other
at least twelve head labels. Both literal mask
clocks are nonzero, by the nonzero cubic h and
genuine Ah∈F4 argument in the
[invariant five-head lemma](../dirk14-m4-invariant-fourth-five-head/README.md)
§1. In particular if a second mask were on clock
zero, its cubic on earlier such rows is zero
by C2 and the only other nonzero mask clock;
then Ah kills all taps to that earlier proper
mask at the first unmasked proper row, making
its diagonal primitive moments inconsistent.

The only possible overlap of w with a mask
would be at an S root: otherwise the terminal
identity makes w constant on that mask (including
only preterminal rows if the numeric clock is
1), hence zero by local orthogonality. Since the
only S root is zero and neither mask is there,
pointwise disjointness is automatic. The true
complement bank and grade-six/seven commutators
of the invariant five-head lemma therefore apply
without requiring cubic divisor or fixed proper
head clocks. The scalar and head grade transfers
are exactly those in the preceding cubic-divisor
packet §3; only the stated 13-label bound is used.
There are sufficient unmasked nonzero head labels
before the literal terminal that it is not one
of the five retained stages.

At any nonzero unmasked nonterminal clock r,
the physical terminal relation gives

    w(r) = -(1/κ) D(r)/r^h.

This is true at preterminal numeric 1 as well.
The value is nonzero: if it vanished, r would
be a D-root requiring the entire block masked.
It is one common amplitude on each such clock,
so an unequal-amplitude repeat of the fourth
proper clock is impossible (same states fold
only into an earlier representative). By the
five-head prefix lemma the fourth state is
then the active zero, its three earlier
distinct nonzero and subsequent new proper
fifth all head-active. Thus its fifth has the
same genuine six-step signed moments as
the
[active fifth packet](../dirk14-m5-nonzero-pool-invariant-cubic-active-zero-active-fifth/README.md)
§§1–2. Those sections only use the prefix
bank, not the old cubic fixed-root hypothesis.

## 2. Actual signed moments and the exact univariate gates

In the notation of the active fifth result,
t is the new fifth clock, nonzero. The three
earlier normalized proper ratios are the
distinct nonzero roots of

    Q(z)= z³ + 12 z²/(sigma-7)
             + 36 z/[(sigma-7)(sigma-6)]
             + 24/[(sigma-7)(sigma-6)(sigma-5)].

The genuine five-row fit forbids **each** of the
eight sigma values 0,...,7, by the rank and real
root tests proved there. Their actual same-scale
head amplitudes are proportional to
F(z)=6+6(sigma-4)z+(sigma-4)(sigma-5)z²
on these first three and E/12 at the fifth,
where E=-sigma(sigma-7)(sigma-2)(sigma-1).
Substituting the physical r^(-h)D(r) read gives

    D(tz) = u z^h F(z) at the three roots of Q,
    D(t)  = u E/12     at the fifth,

with a common nonzero u (the factors t^h and κ
were absorbed, and t!=0). No fifth error gate
has been imposed beyond the actual paid grades.

Set d=(sigma-7)(sigma-6)(sigma-5).
Use the polynomial Qbar=dQ, and reduce D(tz)
and z^h F(z) by integral pseudo-division in z.
Writing R=d^4 rem(D(tz),Q) and V=d^h rem(z^h F,Q),
the three necessary integer polynomial conditions
in sigma,t are the coefficients of

    E d^h R - 12 d^4 D(t) V = 0.

Here pseudo-division has respectively four and
h steps, so nothing is divided by a potential
zero except the already forbidden d. Strip only
exact factors sigma-i for i=0,...,7 from each
polynomial. Each has exact t degree six after
this, with sigma degrees 11,10,10. Take the
three t-resultants at their formal Sylvester
degrees, then again strip only exact factors at
those eight forbidden real values. This yields
necessary common zeros in sigma. The following
ledger gives the resulting exact valuations in
ascending i=0,...,7. The replay independently
checks input valuations as well:

| h | Raw degrees for pairs 01,02,12 | Exact removed powers, by pair | Reduced degrees |
| --- | --- | --- | --- |
| 0 | 108,114,108 | (6,6,6,0,1,6,10,24); (6,6,6,0,1,10,10,24); (6,6,6,0,1,5,10,24) | 49,51,50 |
| 1 | 102,108,102 | (6,6,6,1,0,6,6,24); (6,6,6,1,0,6,6,24); (6,6,6,1,0,4,6,24) | 47,53,49 |
| 2 | 96,102,96 | (6,6,6,0,0,4,5,24); (6,6,6,0,0,5,5,24); (6,6,6,0,0,4,5,24) | 45,50,45 |

Each case retains all reduced degrees modulo
each checked prime 1237,1361,202751,202987 and
the reduced gcd of its three polynomials is 1.
In particular their unit leading coefficients
over the localized integers imply a common real
sigma would be algebraic and integral there.
Specializing at one prime above such a residue
characteristic would yield a common finite root,
contrary to the exact gcd. No real variable t
or original stage coefficient is specialized.
This rules out each stated sole-origin monomial.

## Replay

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
lean -j1 M5InvariantOriginMonomial.lean
sha256sum -c SHA256SUMS
~~~

The coefficients and exact valuation exponents
come from standard-library sparse integer
Sylvester determinants, with optional FLINT
comparison. The finite Euclidean products and
full degrees are independently checked. The
runner matches the exact residual coefficient
lists at 1237 to the stock module, which checks
their gcd and full degree on all four tested
Lean versions. The physical grade, support and
real-to-finite root arguments above are
mathematical.
