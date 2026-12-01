# Original ERK12 delayed numerator: literal block relation and normalized test

The source has two different statements.

- `actual_delayed_original_block_relation` evaluates the actual delayed
  terminal-model relation on each physical prefix fibre. When the literal late
  error vanishes there, the vector `(a * D(a)) * 1 - Q(a) * w` agrees on the
  fibre with the given vector from the anchored raw core. This is an exact
  agreement statement, not an assertion about support or ranks.
- `actual_coprime_normalized_numerator_read` is a local if-and-only-if for an
  anchored test `f(c) + p(c)w` to agree with the core. The cleared identity is
  `Q(a) f(a) + a D(a) p(a) = a num(a)`, including its separate normalized
  origin condition if `Q(0) = 0`. Test the scalar feature at ordinary nonzero
  nonpoles, the actual head feature at a foreign pole, and no feature at zero
  when `Q(0) != 0`. At a root of `Q` that is not a root of `D`, the scalar
  clears, not the head. No same-clock support premise is made.

The coprime premise here is just no common nonzero root of `D` and `Q`
in the field. The subsequent real paid flag and chronology are separate.

Direct public imports: `ERKNativeBlockNumerator`,
`ERK12WidthEighteenQZeroConstantMatching`, `ERKNativeClockBlockEventSet`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.889 s.
Both theorems print only `propext`, `Classical.choice`, `Quot.sound`.
