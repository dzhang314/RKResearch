# ERK12 width 18, minimum rank, early numeric zero: two-completion scalar exit

This packet gives an exact written exit from one subcase of the original real
minimum-rank three-unit chart, together with a stand-alone finite arithmetic
certificate. It is not a native Lean width-18 theorem. It assumes the original
strict order-12 tableau and the already identified minimum aligned, delayed,
growing, weighted-visible chart with three unit-clock living rows, its
literal exterior mask bank, and normalized numerator `Q=0`. Its additional
chronological condition is that an exterior numeric-zero clock has occurred
strictly before the first fixed-clock completion. The complementary ordering,
and both nonzero numerator charts, are separate.

Run `python3 -B replay.py` using just the Python standard library. Output is
frozen in `replay.txt`. At two split primes, the program checks all twenty
ordered distinct root pairs and exact determinants by both polynomial
Leibniz expansion and pointwise elimination on six distinct argument values.
Only one of the two exact prime receipts is necessary.

## Actual input, chronology and paid grades

Write `J` for the zero-constant primitive over the base field, and
`D(X)=132X⁵−330X⁴+300X³−120X²+20X−1`. Use original clocks throughout.
The original eight exterior rows (strictly before the late marker and not
the numeric origin row) are fixed roots of D or numeric zero. The already
checked original actual opening chronology (`MinimumQZeroFiveOpenings` and
`MinimumQZeroOpeningChronology`) guarantees that each of the five actual
real roots of D occurs and that all five first representatives occur before
any fixed-clock completion. Each first representative is active raw.
Every exterior repeat has unequal actual `w` values
(`MinimumPrefixExteriorReads`). Raw exterior rows are off-unit h-active:
an h-silent raw coordinate is in the true mask core
(`MinimumLateNonunitFilters`, `MinimumThreeUnitPlacedMasks`).
The original active raw clock distinctness and original off-unit living
clock distinctness therefore give at most two exterior reads of each fixed
root, one of either type. Numeric zero has at most one exterior read and no
exterior living read: the literal physical-origin living row is the only
living off-unit row at zero and is excluded from this bank. In particular
there are at least two distinct completed fixed roots. Call the first two,
by the actual chronology of their second rows, `a,b`; they are distinct,
nonzero, and not one. Fix the nonzero polynomial `P` of degree at most four
interpolating the actual head values `w` at the five first representatives.
Their nonzero original reads follow from the active raw opening
(`MinimumQZeroFiveOpenings`).

For the first completion, take scalar input `f=−XP` and head input `p=X`.
This is an actual grade-five input: below the cut the exterior equations
`f(c)+p(c)w=0` hold on first representatives and at literal numeric zero;
at physical origin the equation is zero regardless of the head. The
original pre-marker U mask clears the remaining rows. This is the same
pointwise mask clearing used in `MinimumPrefixMaskPayment`, or directly
the U indicator times the polynomial on each supported fibre.
Thus the original strict A action on the input has zero output through the
first completion inclusive. The actual grade-six defect has the form
`v+w Ψ(c)` with `v∈U` and `deg Ψ≤2`. On exterior reads the true grade-six
primitive therefore agrees with this head term, after absorbing a sign.
At the prior numeric zero the head is nonzero, so `Ψ(0)=0`.
At the two reads of a, subtract to get `Ψ(a)=0`; the reads differ in w.
Consequently `Ψ=kX(X−a)` for a base-field scalar k, with no leading
coefficient guard. At all five first openings this gives

```
J(XP) ≡ k X(X−a)P   (mod D).                         (1)
```

For the second completion, use the similarly cleared **grade-six** input
`f=−X(X−a)P`, `p=X(X−a)`. The predecessor exterior equations now hold
at all first representatives, at numeric zero, and at both reads of a
(the extra factor kills the first completion). There are no other completed
labels before b. The actual original A output therefore vanishes through
both reads of both a and b. No reduced tableau or reduced order is used.

The actual equality `E₇=E₆+CE₆` from `MinimumVisibleGradeSeven` and the
actual grade-six one-head model imply that this output has a numerical
representation `F(c)+v+w Ψ(c)`, with `deg F≤7`, `v∈U`,
`deg Ψ≤3`. The grade-six input and original primitive-defect payment
show that the purely scalar difference `H=F−J(f)`, when evaluated on
original clocks, lies in the true `F₇`: the other difference terms
lie in `U+wP₃(c)⊆F₇` by original grade lifts. In particular `H(0)=0`
by the strict original origin, and the five true scalar moments of
`XʲH`, `0≤j≤4`, vanish by original order 12 (`7+j+1≤12)).
This is an alias condition, not a claim that the primitive itself is the
scalar part of the numerical output.

The degree-7 space with these anchor and moment conditions has basis
`K₁=(X−1)XD`, `K₂=J(XD)`. The coefficients in degrees 7,6 are respectively
`(132,−462)` and `(132/7,−55)`, determinant 1452. Both basis rows have
the stated moments by direct integration of their rational coefficients
(or by the five defining Jacobi moments). Subtracting their unique linear
combination to cancel degrees 7 and 6 leaves `X L` with `deg L≤4`.
The nondegenerate weighted monomial moment matrix then gives `L=0`.
For example its entries are `1/(i+j+2)`, `0≤i,j≤4`; this is a
nonsingular Cauchy matrix over Q and hence over any characteristic-zero
field. This proves the alias basis without any clock ordering assumption.

The two independent reads at each of a,b imply `F(a)=F(b)=0`, by
subtracting the head traces to get `Ψ(a)=Ψ(b)=0`. Since K₁ dies at both
roots and there is a single `K₂` coefficient, eliminate it without any
division. The sign from f cancels, giving

```
J[X(X−a)P](a) J(XD)(b) − J[X(X−a)P](b) J(XD)(a) = 0. (2)
```

## Finite arithmetic and real specialization

For each `a`, matrix `M(a,k)` represents (1) in the monomial bases through
degree four, by reduction modulo D. Its j-th column (zero-based) is
the coefficient vector of the remainder of
`X^(j+2)/(j+2) − kX(X−a)X^j`. Append the constant-in-k row `N(a,b)`
for (2). The script checks precisely this 6-by-5 matrix: the five row
replacements and the determinant of M are its six maximal minors, up
to unused signs. All vanish if P is nonzero in their joint kernel.

The determinant of M has degree at most four in k at any actual D-root a.
Its degree-five term has all columns divisible by `X−a` modulo D, so its
matrix has a left kernel given by the nonzero functional `eval(a)`.
The other five minors have degree at most four by their constant row.
All the coefficients involved are integral over the p-adic integers at
either listed prime after adjoining a,b: the only denominators in D
reduction and J are products of 132 and integers at most 7.
The five real D-roots are algebraic; more generally the same argument
applies to distinct roots in any characteristic-zero field. For each
prime pick an extension place over it in a splitting number field for D.
The monic D/132 is integral there and has five simple split roots after
reduction, since the replay evaluates all five distinct residue roots.
Hence the five distinct characteristic-zero roots have five distinct
reductions, with any ordered pair remaining an ordered distinct pair.
In particular the checked degree-four leader of `det M(a,k)` reduces
nonzero, and is a unit at this place. The actual k in (1) is a root of
this nonzero determinant polynomial, so k is algebraic over the
number field. Extend the place to the field obtained by adjoining k.
After dividing by the unit leader the determinant is monic integral,
forcing k itself to be integral. The simultaneous zero minors would
now reduce to simultaneous vanishing at this K-residue in an extension
of the prime field. The exact gcd-one check forbids this. This pays the
real specialization without assuming rational unknown clocks, rational k,
or numerical tolerance.

The finite certificate can also be read as an algebraic certificate over
any characteristic-zero field: once (1) forces k algebraic and D forces
a,b algebraic, use their finitely generated number subfield and the same
valuation argument. The original-chart proof uses genuinely real
fixed-root coverage separately; this arithmetic statement does not.
