# Grid-independent missing-model quadratic canonical form

A polynomial multiplier of bound r preserving degree <= r on at least r+2 distinct nodes is constant. If it had positive degree e, multiply by X^(r+1-e): the actual product would have degree r+1, too high to be represented on that many nodes by degree r. The generic proof uses exact polynomial separation.

Next, a double-origin-anchored polynomial X^2 U with deg U <=4 whose value and derivative both vanish at nonzero gamma has U=(X-gamma)^2 V with deg V <=2, including the zero case. Consequently for a family of such U attached to each quadratic P, if the values on four distinct active labels have the form (x-a) z(x) P(x) with z(x) nonzero, the residual V is exactly k P for one common nonzero constant k. Indeed the member P=1 acts as a degree-two multiplier of the whole family on those four nodes, hence is constant. This forces (x-a) z(x)=k x^2 (x-gamma)^2 there. No special Jacobi differential identity or denominators at the missing model enter.

The package stops at the canonical representation. A separate derivative rigidity step is needed to turn it into an invariant-space contradiction, and actual order-to-flag ingress is separate.

Source order: ERKNativeFinitePolynomialMultiplier (public Mathlib.LinearAlgebra.Lagrange) → ERK12NativeMissingModelDoubleFactor (also RKCert.NodalPrimitive) → ERK12NativeMissingModelCanonical. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERKNativeFinitePolynomialMultiplier.olean" ERKNativeFinitePolynomialMultiplier.lean
    lean -j1 -M2200 -o "$FRESH/ERK12NativeMissingModelDoubleFactor.olean" ERK12NativeMissingModelDoubleFactor.lean
    lean -j1 -M2200 -o "$FRESH/ERK12NativeMissingModelCanonical.olean" ERK12NativeMissingModelCanonical.lean

Direct 1.374, 1.599 and 1.659 s; all statements use standard axioms only. These three modules themselves work over a field; a particular derivative or primitive inverse application may require characteristic zero.
