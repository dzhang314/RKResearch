# Native arithmetic H-profile and scalar Legendre projection at strict SDIRK7 width eight

This packet connects the [actual native six-border pencil](../strict-sdirk7-native-border-pencil/README.md) to the exact scalar `D₃D₄ + D₄D₃` gate of the [complete arithmetic lower proof](../strict-sdirk7-eight-complete/README.md). It operates on the actual `Fin 8` stage clock and seed and has no nonalignment, cross-bank distinctness, leading-degree, or selected-slope assumption. It is not itself an unrestricted native `HasOrder` obstruction.

## Exact H interpolation

`SDIRKSevenArithmeticProfile.lean` defines the literal scalar polynomial

\[
 H_s(X)=s^2(s-1)-s(s-2)(2s-1)X+\tfrac12(s-2)(s-1)^2 X^2.
\]

A local arithmetic read consists of the scalar identity \(d(s)r=2s(3s-2)\), \(d(s)=-2+s+4s^2-s^3\), and the three actual seed values \((1,\kappa(s),\kappa(2s)+2sr)\), with \(\kappa(s)=1+2s-s^2\). `ArithmeticRead.seed_eq` proves that on \(1,1+s,1+2s\) these are exactly the evaluations of \(H_s/H_s(1)\). The identity at the third site is denominator-free until the separately proved \(H_s(1)\ne0\) is used; that guard follows from the local tap identity and nonzero spacing. This does not divide by the tap \(r\) or the leading quadratic coefficient, so the statement includes genuine linear/constant profiles.

`ArithmeticFace` specifies the two nonzero arithmetic spacings, actual chronological labels \(1+iu\) and reflected physical labels \(z-1-iv\), and the two local arithmetic read records. The rear seed samples are divided by the **actual terminal seed**, as in the native pencil module. `frontProfile_arithmetic` and `rearProfile_arithmetic` identify the observed interpolants uniquely with the coefficient vectors of \(H_u(X)/H_u(1)\) and \(H_v(z-X)/H_v(1)\). The reflected coefficient change is proved by direct evaluation. Both transformed clock variables are the same physical \(X\); the other bank may have a row with exactly the same clock.

## Exact scalar determinant and parity

`SDIRKSevenScalarProjection.lean` proves `rawDet_factor`, a reusable denominator-cleared identity. A sampled determinant with columns \([H_1^2,H_1 H_2,L]\), where \(H_i=\alpha_i q_i\), equals

\[
 \alpha_1^3\alpha_2\left(\prod_i q_1(x_i)\right)
 \det(V(x))\det[q_1,q_2,A_L]
\]

when \(q_1(x_i)A_L(x_i)=L(x_i)\) on the literal bank. This is multiplication by the literal diagonal seed values and the Vandermonde. It does not invert this determinant factor or a projected slope. The normalized Legendre read identity is proved for the **actual** native interpolants in both banks. The rear read factors in its coordinate reversal: its seed columns switch and the Legendre factor contributes \((-1)^j\). The resulting raw front/rear identities give the plus sign in `actual_scalar_projection_zero`.

The exact routine `check-complete.py` uses **doubled** \(H\) in its determinant generator. `certificateD_eq` proves the literal doubled determinant is sixteen times the undoubled one, and `actual_certificate_projection_zero` proves the same exact plus equation under the doubled normalization. Its inputs are reviewed `HasOrder 7 A b`, lower-triangular/nonzero-diagonal hypotheses and actual live weights, the two literal bank guards, and `ArithmeticFace`. It uses the actual native rank result and never assumes any matrix rank. The separate guarded polynomial-content division and later exact elimination/finite-algebra instantiation are not native parts of this packet.

## Actual forward chronology once its arithmetic clocks are known

`SDIRKSevenActualFrontRead.lean` proves `normalized_seed_clock` directly from the reviewed width-eight `cubic_seed_clock` identity under unit-diagonal rescaling. It never assumes ordinary order for the scaled matrix. Its `actual_front_arithmetic_read` then takes only the actual first-three arithmetic clock equalities with nonzero spacing, strict common diagonal, and reviewed `HasOrder`. It derives all three literal forward seed components and the tap law for the actual scaled entry `(z • A) 2 1`. The two-entry-plus-diagonal third-row read is justified by literal triangular support. `actual_certificate_projection_of_rear_read` joins this directly to the exact doubled determinant, without a forward tap/seed premise.

## Remaining composition

The complete mathematical lower proof already proves the all-active A/A chart and scalar phase reads; a native assembly still has to prove the actual arithmetic clock phases, the six nonzero seeds, the remaining local rear read, the paid disjoint-support `Q,P` equations, and the finite arithmetic certificate. The previously checked [native finite-free lift](../strict-sdirk7-finite-free-lift-native/README.md) is available at the other end. The new modules close the gap between actual guarded bank data and precisely the scalar projection used there, including all reflection and normalization factors.

## Replay

Use Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Start with the pinned native objects and the two objects from the [previous actual bank modules](../strict-sdirk7-native-border-pencil/README.md) on `LEAN_PATH`. Compile directly, one thread, with the object directory on the path:

    lean -j1 -M3500 -o "$OBJECTS/SDIRKSevenArithmeticProfile.olean" SDIRKSevenArithmeticProfile.lean
    lean -j1 -M3500 -o "$OBJECTS/SDIRKSevenScalarProjection.olean" SDIRKSevenScalarProjection.lean
    lean -j1 -M3500 SDIRKSevenActualFrontRead.lean

No broad Lake build, data arrays, or `native_decide` are needed for this attachment.
