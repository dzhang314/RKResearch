# Original real DIRK14 low fifth-debut obstruction with arbitrary earlier regular amplitudes

**Exact algebraic and transfer scope.** This is the additional
primitive guard needed when the actual proper-grid raw head
is not known to have a unique nonzero amplitude at its clock.
It makes no assertion about which original M6 rank cell has
the necessary chronology. It works with the actual causal
cubic-axis quotient and explicitly when its first three
distinct proper debuts contain the one exceptional τ and
two fixed Lobatto roots, and its fourth and fifth distinct
proper debuts are genuinely dirty proper fixed D-roots.
The actual pure bands requested are πF5=rP1 and
πF6=rP2+R·(β 1_τ). All these are hypotheses of the
transfer here; they are not numerical F8 or E9 identities.

## 1. The extra fixed primitive samples

Use the actual units of the restored numerical clock and
a,b,c,d for its first four distinct proper debuts, with
τ one of a,b,c. Write u,v for the other two first
three clocks, distinct proper roots of D; d is a third
distinct proper root. The true third law from the
[causal rank-three quotient](../dirk14-m4-rank-three-fifth-ingress/README.md)
gives the following possibilities.

* If τ is third, it is the rational value
  −u v(u+v)/(u²+v²−4uv), with guarded denominator.
* If τ is one of the first two, let u be the
  other first-pair clock and v the third. Then
  (u+v)τ²+(u²−4uv)τ+u²v=0.

Put p5=x(x−a)(x−b)(x−c)(x−d), W=Jp5.
For each r∈{u,v,d}, set
A_r=J[x²(x−u)(x−v)(x−d)](r) and
B_r=J[x(x−u)(x−v)(x−d)](r).
Thus W(r)=A_r−τ B_r; this simplifies the
true fixed-root calculation to a linear test
in the possible exceptional clock.

In the rational case evaluate this expression
exactly. In the quadratic case its multiplication
norm in the monic quadratic quotient, times the
nonzero leading coefficient u+v, is

    (u+v) A_r²+(u²−4uv) A_r B_r+u²v B_r².

This treats both complex or real algebraic
roots without any sign or clock-order assumption
on τ, and also any repeated algebraic quadratic
root. In particular no denominator depending
on an actual moving root is inverted for this
guard. A common root of the two polynomials
would make the same resultant zero.

The direct stdlib and rational verification
check 30 ordered pairs u,v, two quadratic
chronological placements plus one rational,
and four choices of fourth proper d. This is
360 entries representing 600 individual
fourth assignments, all three sample positions
r=u,v,d. At each of the independent split
primes 1361, 202751, 202987 all values/norms
are nonzero; direct integer and Fraction
specialization agree, with optional independent
FLINT resultants. The prime 1237 is included
only as a diagnostic: two rational residue
values vanish there, and it is **not** used
to lift this guard. The other three split
places each suffice on their own, since the
actual six roots of D/429 are integral and
reduce distinctly and all fixed denominators
are units. The nonzero fixed polynomial
resultants prove the characteristic-zero
quadratic statement. There is no assertion
that a free real stage clock reduces modulo p.

## 2. Exactly where the new nonvanishing pays later repeats

The earlier physical low third-gate proof gives
the three actual nonzero r values and the true
zero third diagonal, under the genuine leading
two scalar mates and rank-one r caps. In applications
below a fixed replay rules out zero third r; it
cannot be removed using a weight positivity claim.
The fixed [clean-chronology guards](../dirk14-m4-zero-pool-clean-chronology/README.md)
give nonzero Jp3 and Jp4 at the three debuts and
L4(0)!=0 where p3=x(x−a)(x−b) and p4=p3(x−c).
As long as no fourth distinct proper label has
appeared, βp4 is zero on the full prefix and its
true primitive β Jp4+r L4 fixes same-clock proper
ratios, including at τ, and excludes an active zero.
Here L4 has degree one and its nonzero value at
each prior proper label is −Jp4/r.

At the actual fourth dirty debut d the old exact
p3 commutator therefore gives its paid fourth
quadratic, with its first true p4 pivot and the
same r_d!=0. The actual p5 primitive has model

    N(β p5)=β W+r L5+η β 1_τ,       deg L5<=2,

with true πF6, and its raw input is zero before
the fifth distinct proper debut. The earlier exact
[fixed fourth/fifth scalar proof §§2–4](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md)
supplies the local nonzero guards L5(0),L5(τ)
at every allowed fourth quadratic root.
We now also get L5(u),L5(v),L5(d)!=0:
at any one of those actual ordinary proper
debut rows the same primitive reads
L5(r)=-W(r)/r_head, and both the numerator
just checked and the true dirty r_head are
nonzero. No repeat is assumed to have the
debut's head amplitude before doing this.

At every actual earlier repeat with nonzero
scalar base, normalize by that scalar base.
The same zero primitive at the repeated
numerical clock now forces the same r
ratio, including at every regular proper
repeat, not just τ. At a zero-base row with
a nonzero head, the same equation would
force the relevant L5 to vanish. The zero
clock likewise cannot have an active r
after this prefix guard. Thus only equal-state
tap sums occur until the fifth; the needed
input and first-advance values genuinely
agree for those sums. This does not identify
the full raw tableau or move physical stages.

Consequently the exact two fifth quadratics
at the new actual dirty proper debut e
in the pinned scalar proof hold unchanged.
Before they are invoked one must still
establish physical existence and chronology
of that fourth and fifth in a given chart;
this proof only repays the arbitrary prior
amplitudes.

~~~sh
RK_DIRK14_STDLIB_ONLY=1 bash replay.sh
# Optional exact independent backend:
RK_DIRK14_REQUIRE_FLINT=1 bash replay.sh
sha256sum -c SHA256SUMS
~~~

No new native Lean result or unrestricted
lower bound is asserted.
