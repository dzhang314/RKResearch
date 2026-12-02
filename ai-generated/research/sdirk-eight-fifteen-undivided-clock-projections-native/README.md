# From original order eight to fifteen undivided clock projections

Over a characteristic-zero field, let an original tableau have ordinary
order at least eight and at most ten stages, and set $N=A-gI$. If no
eight-edge walk in $N$ leads to an individually nonzero output weight,
then $L(g)\ne0$ and one of fifteen specific integer-arithmetic
determinants at $g$ is zero. The fifteen choices are the increasing
quartets of interior heights $1,\ldots,6$. No individual clock, clock
difference, moving coordinate, cubic slope, or transfer determinant
is divided out. In the strict SDIRK case the edges in question are
precisely the literal strict dependencies. This necessity result does
not establish that a tableau exists at a candidate, nor by itself that
these univariate polynomials are nonzero. It does not change a stage
bound.

## From clock incidences to the determinant

The [five-cut theorem](../sdirk-eight-original-five-cut-covariances-native/README.md)
gives four original finite clocks at genuine singleton heights and
three bilinear and two trilinear incidences among those clocks. Multiply
every genuine scalar word by $8!$. Its integral recurrence retains
a homogeneous marked pair $(X,Z)$ for an operator $ZC-XI$.
The unmarked seven slots use $A-gI$. The two possible monomials in a
mark are its coefficient of $C$ and of $-I$, and the recurrence
is linear separately in each marked pair. Fifty-one literal identities
identify every schedule used by the fifteen height quartets with the
corresponding integral word; they are identities of operator lists
with independent field-valued clock symbols.

Fix the first physical clock $x$. The first two bilinear equations move
$(x,1)$ to pairs for the third and fourth clocks. The transpose of the
third bilinear equation moves that fourth pair back to the second
clock. If a moved pair is $(X,Z)$ and its physical clock is $y$, then
$X=Zy$; this also holds for $(0,0)$. Because each moving pair is linear
in $x$, the remaining two trilinear equations give padded cubics
vanishing at the true value of $x$. The Bezoutian's three rows annihilate
$(1,x,x^2)$. Expanding the first column by cofactors proves its
determinant is zero even over a commutative ring with zero divisors.
The physical input theorem is over characteristic-zero fields; the
projective elimination itself does not need that hypothesis. Leading
degree may fall, both cubics may vanish, and clocks at distinct heights
may agree.

The final theorem is
`RKResearch.Certified.Graded.IntegralWord.true_finite_projection`.
Here “finite” in the declaration name refers to the fifteen *expressions*
and the finite physical clocks, not to a root count. Their original
factorizations and the real root count are a [separate exact arithmetic
result](../sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/README.md);
this native packet makes no claim to have formalized those computations.

## Reproduce

This packet introduces ten native source modules under
`../../lean/RKCert/ReviewedNative/`; `SOURCE-SHA256SUMS` lists them.
The separate, fresh importer checks five public endpoints. The isolated
runner reconstructs the complete 39-source project closure from source,
given only the pinned Lean 4.36.0 and Mathlib environment:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The independent arithmetic control reconstructs original tree factorials
for every applied schedule and checks the homogeneous elimination against
1,200 signed and singular incidences, including finite rings with zero
divisors. These controls are not asserted to be RK tableaux.
