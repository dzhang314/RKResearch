# The large mixed factor has no zero first slope

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic chart with seven distinct active clean clocks at
\(s,u,v\) physical rows 8,9,11, take the larger \((39,38)\)
factor of the [two mixed gates](../erk11-quadratic-s-eight-u-nine-mixed/README.md).
The first mixed gate must have a **nonzero** coefficient of the
chronological \(s\). This excludes the entire zero-slope branch,
even if the affine carrier correction vanishes. It does not
exclude the generic live-slope branch or change the real ERK11
interval 17–18. The earlier
[small-factor collision](../erk11-quadratic-s-eight-u-nine-small-factor/README.md)
and the exceptional earliest width are separate.

Let \(\Gamma_0+\Gamma_1 s\) be the first actual mixed gate,
from \(A^*L\) paired with \(A[U C(C-r)]\).
Here \(L\) is the literal grade-four first-ten input of model
\(W_d\), and the paid first gate is
\(\lambda\int J_d I-\mu\int J_d Q X(X-r)(X-s)=0\)
in the notation of the earlier packet.
It is affine in \(s\), not a polynomial quotient evaluated at
one formally chosen root. If its true slope \(\Gamma_1=0\),
then necessarily \(\Gamma_0=0\) as well. No pivot is assumed
in this branch.

On \(E\ne0\), the replay clears the profile by its known
nonzero scales: use \(Q\) multiplied by \(E/y\),
\(X-v\) multiplied by \(E\), and \(W_d\) multiplied by \(E\).
The product equation changes by a common nonzero factor.
Direct integration gives the two coefficient polynomials
of bidegree \((12,13)\). Pairing the constant coefficient
with the linear coefficient and, separately, the large cross
factor gives two exact padded projections on each axis.
Their monic gcds are
\[
\begin{aligned}
 &(r-3/2)(r-3/4)^{25}(r^2-8r/3+2)^{13}R_{135}(r),\\
 &y^{26}(y-3/4)^{25}Y_{135}(y).
\end{aligned}
\]
Both degree-135 residual factors are squarefree.
The \(r\) quadratic is strictly positive and \(y\ne0\).
At \(r=3/2\) the direct specialized common gcd of both
coefficients and the large factor is 1.
At \(r=3/4\) it is \((y-3/4)^5\), which is forbidden on
\(E\ne0\). These checks do not assume a generic leading degree
at either specialized boundary.

With directed arithmetic at 512 bits the residual factors
each have 11 real roots. Include the possible extra \(y=3/4\)
at other \(r\), giving 132 real pairs. Across the complete
isolating boxes **all 132** pairs have a strictly nonzero
residual of at least one of \(\Gamma_0,\Gamma_1\), the large
cross factor, or the norm of the **second** paid mixed gate.
This last norm is used as a necessary condition with neither
slope assumed nonzero. Even an identically zero second
remainder would have to satisfy that norm, so it is not
silently removed by a division. No approximate guard equality,
case-specific nonzero forward response, or ordinary reverse
order enters the exclusion.

Use `python replay.py`, with Python FLINT 0.9.0 and assertions
active, with the mixed-gate packet as a sibling.
The replay counts which exact condition gives the first
strict exclusion for each pair. The inherited stock Lean
file checks the cleared affine/product identities; no new
native root isolation is asserted here.
