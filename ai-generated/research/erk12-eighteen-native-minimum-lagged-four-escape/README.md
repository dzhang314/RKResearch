# A lagged Hermite exit for any actual fourth primitive reverse flag

For an arbitrary strict actual explicit method with HasOrder p
over a characteristic-zero field, p at least six, the fourth
all-monomial reverse flag cannot be clock invariant if its rank
is exactly one more than that of the third.

Let U denote the fourth flag and N the original transpose.
In the hypothetical stable case only one new N-image is
needed modulo U, since N sends the third flag into U.
The one further monomial residual contributes at most
one more direction. Thus the particular outgoing target
U + N U + span(reflectedStageRow 5) has at most two extra
directions. All actual scalar primitive residuals through
input degree five are paid there, so the original causal
outgoing Hermite theorem demands three. This argument does
not assume U is the full numerical annihilator; the small
target is essential.

The stable rank-six corollary and the general h-band show
five active reflected quadratic labels in that derived case.
The general lagged theorem also applies in nonstable forward
charts with the same proven unit reverse rank step.

Direct public import: ERK12WidthEighteenMinimumLateRanks.
Direct pinned Lean 4.36.0 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 with
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, -j1, 2.162 s wall.
Both statements report only propext, Classical.choice and Quot.sound.
