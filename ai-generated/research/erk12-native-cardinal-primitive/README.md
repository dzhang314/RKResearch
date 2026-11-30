# Typed cardinal input and primitive on actual fixed model roots

Let D(x) = 132x^5 - 330x^4 + 300x^3 - 120x^2 + 20x - 1 and let Dtilde be its scaled monic polynomial, so Dtilde(132x) = 132^4 D(x). For a fixed g let Q_g be the synthetic factor defined by

    Dtilde(X) - Dtilde(132g) = (X - 132g) Q_g(X).

This packet constructs the literal anchored polynomial f_g(X) = X Q_g(132X) and proves:

- f_g(0) = 0 and deg f_g <= 5.
- f_g(t) = 0 at every other root t != g of D, when D(g) = 0.
- The actual public graded primitive J f_g(t) is nonzero at **every** ordered pair of roots of D, including t = g. The checked normalization is 420 * 132^2 * J f_g(t) = H(132g,132t), for the cleared two-root cardinal primitive H from the exact integer Bézout packet.

The primitive nonvanishing uses a characteristic-zero field. There is no claim of existence of five actual roots over an arbitrary field. No actual-tableau chronology is presumed, and no stage bound follows from these scalar facts alone. The real grid is separate.

Direct source order: the frozen `erk12-native-cardinal-pair-exact-bezout` packet's `ERK12NativeCardinalPairBezout`, then this packet's `ERK12NativeCardinalPrimitive` then `ERK12NativeCardinalDegree`. The first public imports that exact Bézout module and the reviewed `RKCert.ReviewedNative.GradedPrimitives`; the degree adapter only publicly imports Primitive. Source-only replay on pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with a fresh first `LEAN_PATH` entry:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeCardinalPrimitive.olean" ERK12NativeCardinalPrimitive.lean
    lean -j1 -M2200 -o "$FRESH/ERK12NativeCardinalDegree.olean" ERK12NativeCardinalDegree.lean

Checked direct times: 2.273 and 7.712 s respectively. The substantive endpoints and degree theorem report only `propext`, `Classical.choice`, and `Quot.sound`.
