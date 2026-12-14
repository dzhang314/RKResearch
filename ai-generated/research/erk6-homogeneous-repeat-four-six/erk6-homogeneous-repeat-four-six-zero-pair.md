# A stage-four to stage-six repeat cannot have zero direct tap

In the six-stage, five-clock chronology \((0,a,b,x,z,x)\) over any characteristic-zero field, scalar time-dependent homogeneous order at least six forces \(A_{64}\ne0\). Equivalently the repeated pair weight \(W_{xx}=b_6A_{64}\) is nonzero. This excludes the entire zero-direct-tap branch of the regular chart; the singular clock geometry was already excluded. It does not decide the remaining nonzero-tap regular chart.

## Eliminate the pair parameters from the repeated-pole transfer

The signed pair has zero aggregate residual on the clock \(x\). Only the edges \(4\to5\) and \(4\to6\) leave the first \(x\) stage. Hence
\[
 W_{xx}+m_z A_{54}=m_x(1-x). \tag{1}
\]
Also \(b_6A_{65}=m_z(1-z)\), since \(z\) is singleton. Thus the bridge in the repeated pole is
\[
 W_{xx}+\frac{1-z}{x-z}\bigl(m_x(1-x)-W_{xx}\bigr)u. \tag{2}
\]
In particular it no longer requires the two pair parameters or the ordering of the early roots. Here \(x,z\ne1\), the five distinct clocks are separated, and both relevant adjacent taps and \(b_6\) are nonzero by the tall equation.

Write \(\Pi(u)=u(u-a)(u-b)(u-x)(u-z)\), \(J_x=\int_0^1\Pi(t)/(t-x)\,dt\), and \(q_i=[u^i]720Q_x(u)\) for the repeated-pole quartic. From the repeated-pole identity, \(q_1=720\Pi'(x)W_{xx}\); the incoming quadratic has constant one. Since \(\Pi'(x)m_x=J_x\), the full identity becomes
\[
 (x-z)\sum_{i=0}^3 q_{i+1}u^i
    =H_4(u)\,[D_0+D_1u],
 \quad
 D_0=(x-z)q_1,\qquad D_1=(1-z)[720(1-x)J_x-q_1]. \tag{3}
\]
This also gives the clock-only bridge divisor in the nonzero-tap branch. In the zero-tap branch, divisibility alone holds automatically. The next amplitude coefficient in (3) forces
\[
 q_1=0,\qquad (x-z)q_2=720(1-z)(1-x)J_x. \tag{4}
\]
Unlike the divisor test, these equations use the required constant-one normalization, not just the location of a root.

## Close the zero-tap locus

Use the two linear clock equations from the preceding (4,6) reduction to substitute \(S=a+b,\ V=ab\) as rational functions of \(x,z\). Their determinant is nonzero on the regular chart. Then (4) has numerator bidegrees \((4,5)\), \((5,6)\), in \((x,z)\). Their resultant in \(z\) is, up to rational constant,
\[
 x^3(x-1)^{11}
 (20x^3+40x^2-63x+18)(50x^3-45x^2+5x+3)
 (30x^4-120x^3+146x^2-66x+9)P_{19}(x), \tag{5}
\]
where \(P_{19}\) is irreducible of degree 19. The first two factors violate separation or the signed-pair guard. In each cubic field the exact common \(z\)-gcd is linear and divides the clock determinant, so those factors lead only to the already excluded singular geometry, not additional regular sheets. In the quartic field the common \(z\)-gcd is \(z-x\), also forbidden.

For \(P_{19}\), use the residue \(x=19\bmod31\), where the \(x\)-degree stays 19 and the root is simple. The two specialized polynomials in \(z\) retain degrees five and six. Their first subresultant has a unit linear coefficient and reduces, after monic normalization, to \(z-15\). Consequently the resultant zero in the characteristic-zero field \(\mathbb Q[x]/P_{19}\) determines a unique \(z\), rational over that field via the subresultant. At the chosen place this \(z\) reduces to \(15\). The clock determinant reduces to \(1\), and the early sum and product to \(30,6\).

In the quadratic algebra of the ordered early clock at this residue, the clock differences are all units. The chronological pivot and the three nonorigin singleton masses used in the old centered-cube calculation have norms \(19,13,13,16\), respectively, all nonzero. The exact quadratic norm of the determinant-scaled centered residual is \(9\bmod31\). Hence that norm is nonzero in the characteristic-zero field; neither early ordering can meet the centered equation. This uses a single place to certify nonvanishing of a definite algebraic expression, not a modular emptiness claim.

Replay `erk6-homogeneous-repeat-four-six-zero-pair-check.py` (SHA-256 `b8dacb11fd540d531dc9ed373f0006333a92f4eab34744fa481074343b34c9c1`, 2,570 bytes) after the tracked singleton-clock-1 helper prefix (before `# Weight singularities (the same J numerators for every chronology).`) and the existing (4,6) checker geometry prefix (before `H0=env['H'].exquo(co)`). Those full sources have SHAs `f902153b9fc3eed7a207b1cd55a8324a113e6e204729719eeb6547d8ff429e26` and `38ad30f44d2e1df3d16f9d2c275691f63dc78a9f17574e50ff65c15218bdb1f2`. The replay uses one degree-43 resultant, three small exact field gcds, and the single place in the remaining number field. No new large fixture or projection is needed.
