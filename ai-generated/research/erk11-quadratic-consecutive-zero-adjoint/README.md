# The normalized-adjoint exception is absent from the consecutive-clean chart

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart with seven distinct active clean clocks, the placement
\(u,v\) at physical rows 10,11 is impossible at \(t=3/4\).
The [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md)
gives \(v=c_{12}=1-ty\). The
[consecutive-clean calibration](../erk11-quadratic-consecutive-clean-slope/README.md)
rules out the zero slope and exceptional earliest denominator
already. This packet covers the remaining \(t=3/4\) cases.
It does not rule out the generic live-slope case or change 17–18.

This width is relevant to adjoint tests. Write
\(K=(X-\theta)(X-1)\), \(J_*=\mathcal J(QK)\).
The two weight primitives of the eleventh-row law give
\[
 J_*=\tfrac12(4t-3)J_1+\tfrac12(X-v)W_1
\]
at the tied clock \(v=1-ty\). Indeed \(QK=2(t-2)W_1-yW_2\)
and the crossed primitive identity supplies the formula.
Thus \(J_*(\theta)=J_*(v)=0\) when \(t=3/4\).
The backward residual \(g\) in the seven-clock model then has
\(g(\theta)=g(v)=g(1)=0\), so its degree-two barycentric
numerator vanishes in the effective quotient. A normalized
adjoint argument would not be justified at this value; the proof
below uses only the forward square.

On the live earliest denominator \(t=N/E\) and live slope
\(s=a_1/a_0\) of the earlier packet, impose
\(G=4N-3E=0\) and the paid slope norm
\(A_0=D a_1^2-Sa_1a_0+T a_0^2=0\).
The two exact padded projections have degree 60 with monic
factor forms
\[
 (r-3/4)^8(r^2-8r/3+2)^4 R_{44}(r),\qquad
 (y-3/4)^8 y^8 Y_{44}(y).
\]
The \(r\) quadratic is strictly positive. At \(r=3/4\) the exact
specialized fibre gcd is \(y-3/4\), already forbidden on \(E\ne0\).
The guard \(y\ne0\) is literal. The degree-44 factors are
squarefree and each has four real roots by directed isolation.
With the extra \(y=3/4\) axis box, sixteen of twenty pairs are
strictly rejected by \(G\) or \(A_0\). At each of the four
remaining boxes the actual slope and ordinary hull pivot are
live, \(s=a_1/a_0\) is the only allowed chronological root, and
all nine effective nodes are distinct with live finite weights.
The paid forward square is strictly nonzero over each whole
box. The weighted sum uses the actual \(f(0),f(r),f(s)\)
calibration and does not assume either \(f\) or \(g\) nonzero.

Run `python replay.py` with the consecutive-clean slope packet
as a sibling, with Python FLINT 0.9.0 and assertions enabled.
The previously verified Lean files cover the rooted scalar
identities and factor laws; the new degree-44 projection and
directed real enclosures are exact computational checks, not
claimed native Lean.
