# Native strict SDIRK7: forward and two-ended chronological phases

The new forward theorem reads the actual eight-stage tableau directly from ordinary `HasOrder 7` and a lower triangular matrix with nonzero common diagonal \(\gamma\). It uses no hypothesis on the output weights, the actual first three clocks, or the ordinary order of a reflected or rescaled tableau. The local phase classification is over a field without a `CharZero` instance. Indices below are zero-based as in Lean.

## 1. The actual forward cubic and third-row factor

Put \(c=A\mathbf1\), \(g=2Ac-c^2\), and \(D_3^+=3A(c^2)-c^3\). Both \(D_3^+\) and \(c\odot g+Ag\) belong to the actual cubic homogeneous defect space. For \(D_3^+\) this is the paid normalized-tree monomial primitive defect; multiplication by the clock and advancement by the original matrix pay one grade on \(g\). The already reviewed width-eight cubic space has dimension two and restriction to literal slots 0 and 1 is injective. Both expressions have identical values at those slots: if \(a=A_{10}\), the common values are \(2\gamma^3\) and \(2\gamma^3+6\gamma^2a-a^3\). Thus
\[
 D_3^+=c\odot g+Ag
\]
on the entire original tableau.

Write \(u=A_{10}/\gamma\), \(w=(c_2-\gamma)/\gamma\), \(r=A_{21}/\gamma\), and \(\kappa(s)=1+2s-s^2\). Actual first-tap nonvanishing gives \(u\ne0\). The first three normalized clocks are \(1,1+u,1+w\); their third-row taps are \(w-r,r\). The normalized seed \(q=g/\gamma^2\) reads
\[
 q_0=1,\qquad q_1=\kappa(u),\qquad q_2=\kappa(w)+2ru.
\]
The new cubic reduces at slot 2 to \(2ru(2u-w)=0\) after the nonzero common scale is canceled. Order seven already pays \(2\ne0\). The earlier native cubic seed-clock law gives
\[
 wq_2=q_1\bigl(w+r(q_1-1)\bigr).
\]
Together these are the actual two scalar chronology equations, not hypotheses on a proposed border chart.

* **A**, \(r\ne0\): \(w=2u\), and the second equation, cancelling only \(u\ne0\), gives \(d(u)r=2u(3u-2)\), with \(d(s)=-2+s+4s^2-s^3\). This is the full literal `ArithmeticRead`.
* **Z**, \(r=0\): the second equation gives \(w(w-u)(2-u-w)=0\). If \(w=0\), actual row 2 clones row 0 on every physical stage tree. If \(w=u\), its only strict old tap is identical to that of row 1, and it clones row 1 on every stage tree. Both are impossible because the actual grade-five space is the whole eight-dimensional coordinate space. Thus \(w=2-u\), \(u\notin\{1,2\}\), and \(q_2=q_1=\kappa(u)\).

## 2. Both ends and the existing arithmetic certificate

The [rear phase packet](../strict-sdirk7-native-rear-phases/README.md) proves the opposing local result at physical slots \(7,6,5\) in reverse chronology without assuming ordinary order of the reverse. The new `actual_two_ended_phases` takes only original \(b_5\ne0\), and `actual_two_ended_phases_of_visible` derives that guard whenever the original weighted quadratic is visible. The latter still does not assume every weight or seed is nonzero.

In either Z phase the actual normalized seed is the restriction of the same division-free scalar function
\[
 Z(X)=1+2(X-1)-(X-1)^2
\]
to the appropriate literal clocks. The forward read is the actual scaled ordinary seed; the reverse read is the raw normalized \(D_2\) profile and does not need a nonzero ordinary terminal seed. In characteristic zero, the kernel verifies \(Z(X)=-2(1-2X+X^2/2)\), exactly the scalar Z quadratic used in the causal algebra.

For two live taps and a visible weighted seed, `actual_arithmetic_face_of_visible_taps` constructs the entire literal A/A face. It infers both arithmetic clock progressions, the two nonzero strides, and both exact tap/seed laws, without assuming all weights or any of the four interior seed guards. When **all** weights and the four interior seed values at original indices \(1,2,5,6\) are live, the earlier interpolation applies. The new `actual_AA_certificate_projection_of_taps` then derives the exact characteristic-zero doubled-\(H\) equation
\[
 D_3(u,v,z)D_4(v,u,z)+D_4(u,v,z)D_3(v,u,z)=0,\qquad z=\gamma^{-1},
\]
with neither arithmetic progression among its hypotheses. It does not assume distinct clocks between the banks, unequal spacings, or a nonalignment/leading-degree guard.

This is not a native zero-tap exclusion or a native stage-floor theorem. The four disjoint-support causal word pairings and the arithmetic lifts for the Z/A, A/Z, and residual A/A cases remain separate. The existing exact [one-zero-tap](../strict-sdirk7-eight-real-one-zero-tap/README.md) and [complete width-eight](../strict-sdirk7-eight-complete/README.md) manuscripts give their mathematical arguments. The generic native `SDIRKSix.Op.expectation_eq` already evaluates any paid ordinary operator word; a future composition must still bind its four particular supported physical words before invoking those scalar contacts.

## Replay

Use the same object cache as [the arithmetic projection](../strict-sdirk7-native-arithmetic-projection/README.md), [the rear read](../strict-sdirk7-native-rear-read/README.md), and [the rear phases](../strict-sdirk7-native-rear-phases/README.md). With their dependencies and the target object directory on LEAN_PATH:

```sh
lean -j1 -M3500 -o "$OBJ/SDIRKSevenFrontPhases.olean" SDIRKSevenFrontPhases.lean
lean -j1 -M3500 -o "$OBJ/SDIRKSevenActualTwoEndedPhases.olean" SDIRKSevenActualTwoEndedPhases.lean
sha256sum -c manifest.sha256
```

The exact pin tested was Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Both module-style native checks were clean with only standard axioms. These are not stock Init-only modules.
