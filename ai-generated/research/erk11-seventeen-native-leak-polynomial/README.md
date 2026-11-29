# Actual Jacobi leakage and the ordinary linear cross

The literal G coefficients of the chosen real 17-stage tableau have the exact scaled Jacobi product (X-u)G = s(P6(u)P5-P5(u)P6), where u is raw address 3 and the normalizing scale s is address 105. That scale is not the independently named signed u-pair amplitude at address 6.

- "LeakPolynomialCode.lean" verifies all six stored G coefficient addresses by stock Lean synthetic division.
- "LeakPolynomialReal.lean" transports the same register reads into real polynomials. The synthetic recurrence differs from the claimed product only by a constant. Evaluation at u eliminates that constant, without dividing by a polynomial or assuming a quotient. The origin has actual G(0)=0 by the certified u guard.
- "LeakBetaMoments.lean" verifies the four exact first-Beta moments of both fixed Jacobi polynomials and therefore of (X-u)G. For X^j(X-u)G with j=0,1,2,3, the actual shifted degree-nine payout applies. Each tested degree is at most j+6, not beyond nine.
- "LeakEndCross.lean" proves the actual p mean of endH is zero using the exact signed split. It then proves the shifted p c^j H moments through j=4 by the paid polynomial recurrence, with the terminal p exactly zero. Since b(1-c)=p and bH=0, all ordinary b c^j H for j=0,…,5 vanish, in particular "ERKPhysical.Leak.actualEndLinearCross".

Compile in the listed order under the project’s Lean 4.36.0 and pinned Mathlib. The first module is also independently checked with stock 4.36.0 (no axioms); imports are the frozen "SquarePolynomialCode" and "ClockMeshCode". The following modules depend on the real "SquarePolynomialSemantic", "DecoderSemantics", and "NativeEndpointSquare". All printed real theorems use only propext, Classical.choice, and Quot.sound. No rooted order, small-child primitive, or unrouted adjoint condition is assumed, and the result is not itself a native rooted order theorem.
