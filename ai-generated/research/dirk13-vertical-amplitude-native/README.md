# The fourth scalar's physical head is unique without splitting on the exceptional discriminant

Use the first genuinely vertical chart and the [native causally-calibrated
fourth row](../dirk13-vertical-prefix-calibration-native/README.md).
Let D=t²−6t+1, V=t²−4t+1, Z=5t²−22t+5, W=Du+2t(t+1),
a=t²(t+1)(u−1), d=D² W G, where G is the TRUE head/scalar ratio at
the proper fourth clock x. Then

    d = −4a(t−3)V

including BOTH roots of Z, without a case split, limit argument or
nonzero assumption on the apparent pivot H. In particular applying a
formula obtained only on a punctured parameter chart is unnecessary.

At the forced proper x, Dx=−2t(t+1). The eight on-shell polynomial
entry evaluations are verified in stock Lean, using only this identity
(`on_shell`). From the genuine hull and first mixed head equations
eliminate the own diagonal to obtain a quadratic. Its three scaled
coefficients and the true GH=C equation give exactly

    (3t−1)d²+2a P d+8a²(t−3)V D²=0,
    Z[d+4a(t−3)V]=0,

where P=7t⁴−56t³+130t²−56t+7. Now P=D²+2(3t−1)(t−3)V and
D²−2(3t−1)(t−3)V=−(t−1)² Z. Complete the square: the linear
cross term is −2a(t−1)² times the second, already-zero expression.
It follows that (3t−1)[d+4a(t−3)V]²=0. Over any field with the stated
nonzero guards this gives the result even if Z=0. No scalar positivity
or conjugation enters. At a valid proper fresh site t,t+1,3t−1 and
the displayed normalization factor are nonzero; the code lists the
exact products it cancels. When D,W≠0 one may divide back for G.

`uniform_head` consumes the three actual physical fourth equations and
the original cleared table, which the preceding native six-read theorem
calibrates. It does not take the quadratic or derivative relation as
input. No new upper/lower stage count is asserted independently here.
After building the signed-normalization, general chronology and
VerticalFourthSquare predecessor olean files into D, run
`LEAN_PATH=D lean -j 1 UniformAmplitude.lean`. The four stock release
kernel transcripts are included.
