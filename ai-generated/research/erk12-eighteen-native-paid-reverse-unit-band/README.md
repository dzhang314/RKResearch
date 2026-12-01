# Actual reverse unit-rank band through the fourth adjoint flag

For an arbitrary strict actual explicit tableau over a
characteristic-zero field with ordinary order at least ten,
assume vanishing first reflected seed and exact equality/rank n
of the paired and all-monomial reverse flags for n at most four.
Then the fourth and all earlier actual flags are the weighted
polynomial bands of the literal second residual h. The first,
second, and third flags all escape the original reflected
diagonal. The second and third exits use outgoing gain two;
the first uses the previously checked two-node obstruction
with actual second and third monomial residuals.

No presumption is made about width, localization, nonzero
ordinary weights, or whether the fourth flag fills an entire
annihilator. The original transpose is used as an operator;
ordinary order of a reversed tableau is not assumed.

Direct public import: ERK12WidthEighteenReverseBand.
Single-thread Lean 4.36.0 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, 8.716 s wall.
The theorem has only propext, Classical.choice and Quot.sound.
