# Division-free monic quartic arithmetic with common-root semantics

Represent a polynomial modulo a monic quartic by four coefficients. A shift implements multiplication by the indeterminate; it requires no division. Its generic evaluation and determinant semantics transport through every operation-preserving interpretation, including exact integer coefficient lists. A true shared root of the quartic and a reduced cubic annihilates the four shifted evaluation rows and makes the explicit norm determinant zero. No field, leading-coefficient guard beyond monicity, or root multiplicity condition is needed.

Source/fresh passed Lean 4.36.0 (2.382 s and 0.673 s), all three fresh endpoints standard-only.
