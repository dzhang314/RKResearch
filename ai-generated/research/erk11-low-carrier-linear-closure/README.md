# The linear profile in the five-carrier Jacobi chart is impossible

**Result.** The maximal all-live nonhalf \(N=5\) carrier-clock
Jacobi chart has no real tableau with linear carrier profile \(t=2\).
The complete real check covers all 48 chronological scalar fibres;
it does not impose a convenient order on the remaining three clean
clocks. The genuinely quadratic profile is a separate case.
The overall real order-eleven bound remains 17–18 stages.

## 1. Finite width and no contact

Use the [low-carrier Jacobi schedule](../ERK11-LOW-CARRIER-CLEAN-JACOBI-SCHEDULE.md)
and the [two-ended shared residue](../erk11-nonhalf-low-carrier-two-ended/README.md).
The seven clean scalar labels are distinct, including \(0,1\)
and late \(\theta=1-y\). Their clean hull is proportional to
\(X(X-1)(R_5+\lambda R_4)\). The origin is active, and the first
nonzero active clean clock \(r\) satisfies \(I_1(r)=0\) by actual
forward support. At \(t=2\) this is \(r=3/2-y\).
Normalize the linear model to \(Q=X-\alpha\), with
\(\alpha=2r/3\) and \(\theta=r-1/2\).

The nonendpoint Jacobi roots include \(r,\theta\), so
\(R_4(r)R_5(r-1/2)-R_5(r)R_4(r-1/2)=0\).
Its primitive degree-eight polynomial is
\[
 22176r^8-133056r^7+337680r^6-471744r^5+394626r^4
 -200700r^3+59756r^2-9282r+545 .
\]
The exact gcd with the calibration putting \(\alpha=2r/3\)
on that same Jacobi pencil is 1. Since \(\alpha\ne0\), and
\(Q(1)\ne0\) under the tail guards, **no physical clean clock
is at the virtual root**. Thus all five literal prefix clean
rows are active (and \(r\) is their first nonorigin row).
The exact calculation does not discard an inactive-clean branch
without this separate step.

## 2. The two residues in the true linear case

Every carrier label has two opposite ordinary weights.
The actual residuals
\[
 f=A(C^2U)-I_2(C),\qquad g=A^*(C^2U)-J_2(C)
\]
have their five weighted carrier differences proportional to
the same barycentric row after multiplication by the nonzero
carrier defect. For \(f\) this follows from its pure grade-five
flag; for \(g\) it follows from \(g\perp E_5\), paid through
the six-plus-four forward pairing. No reverse-order assumption
or paid \(g\)-square is used.

With monic linear \(Q\), \(P/Q\) for \(\deg P\le5\) has quotient
of degree at most four, so its top coefficient contributes to
the five-label barycentric read. The point residue at \(\alpha\)
is the other term. Consequently the common carrier functional
in the scalar pairings has coordinates
\(([X^5]P,P(\alpha))\), with common direction
\((1,-1/H_C(\alpha))\), up to scale. Ignoring the leading
coefficient would give an incorrect linear-profile gate.

Use the monic clean hull \(H_7\) and its Lagrange weight numerator
\(K(X)=\int_0^1(H_7(Z)-H_7(X))/(Z-X)\,dZ\), so
\(b_iH_7'(x_i)=K(x_i)\).
Since \(f(0)=0\) and \(g(1)=0\), the two front systems have rows
\[
 (1,\, [H_7/(X(X-i))](\alpha)),\quad i=r,s,
 \qquad
 (1,\, [H_7/((X-1)(X-j))](\alpha)),\quad j=\theta,v .
\]
Their right sides are \(K(i)f(i)/i\) and \(K(j)g(j)/(j-1)\).
Here \(s\) is the second nonorigin early clean and \(v\) the last.
The values are the actual chronological reads
\[
 f(r)=-I_2(r),\quad f(s)=r I_1(s)-I_2(s),\qquad
 g(\theta)=J_0(\theta)-J_2(\theta),\quad
 g(v)=(1+\theta)J_1(v)-\theta J_0(v)-J_2(v).
\]
These use only preceding or subsequent clean donors and the
grade-four primitive, not a free interpolation of stage data.
Every tested Lagrange numerator has degree five, paid against
the pure forward or backward residual. The two right-side vectors
must be collinear after multiplication by the respective adjugates,
as their common functional differs only by a scalar factor.
This conclusion does not divide by either two-by-two determinant.

## 3. All real chronological fibres

The exact degree-eight polynomial has eight distinct certified
real roots. For each one, \(R_4(r)\ne0\) is certified, and the
remaining monic clean cubic comes from dividing the Jacobi
pencil by \((X-r)(X-\theta)\).
The replay finds three disjoint rational brackets with strict,
opposite cubic signs at their ends using directed arithmetic on
the *entire* enclosure of \(r\). The intermediate value theorem
and the cubic degree prove that these are all remaining real
roots, without a numerical-root precision assumption.
All six permutations of these three scalar roots into physical
early roles \((s,u,v)\) are tested for each root of \(r\).
The shared-residue adjugate determinant has strictly signed
nonzero enclosure in all 48 cases; the receipt logs each sign.

Run `python replay.py` with `python-flint==0.9.0` and assertions
active. The stock Lean file checks the cleared earliest and
adjugate identities, not the interval proof or the full tableau.
