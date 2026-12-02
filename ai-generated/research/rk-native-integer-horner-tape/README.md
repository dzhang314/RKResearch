# Exact integer coefficient lists with generic Horner evaluation

The executable list operations are addition, multiplication, scaling, negation and trailing-zero trim. Their Horner interpretation respects the respective operations over any commutative ring. This lets checked integer list identities be transported to arbitrary characteristic-zero fields without numerical sampling, axiom-backed computation or any Runge–Kutta-specific hypothesis.

Source/fresh passed Lean 4.36.0 (1.283 s and 0.872 s). The fresh named endpoints depend only on propext and, for multiplication, Quot.sound.
