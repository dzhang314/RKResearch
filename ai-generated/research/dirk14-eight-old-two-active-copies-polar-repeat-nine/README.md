# The polar proper repeat pays a genuinely new ninth reverse row

The previous
[polar eight](../dirk14-eight-old-two-active-copies-polar-repeat-eight/README.md)
constructed a literally independent repeated height and a
separate fixed-scale scalar rule. Here the scale moves and
one of its filler sites is the **same actual ninth matrix
row**. Its six scalar and two marked reads are proved by
exact identities and a checked real common root. The other
three physical late rows and the top ordinary-order tests
are unproved. This is not a new upper bound.

## A single genuine compatibility at the ninth row

In normalized reverse scale, the repeated proper label is
\(1\) and the two physical heights there are different.
First solve the six scalar equations on the six distinct
off donor labels (including the new self); put the pooled
tap to label \(1\) on its first physical occurrence.
The remaining extra tap shifts some amount from the first
to the second occurrence. It changes the first true marked
action by that amount times the nonzero height difference,
and changes the second by \(1\) times the same amount.
Thus the exact residual \(g_1-g_0\) must vanish before this
tap is solved. No scalar weight or matrix row is merged.

Use the notation of the
[distinct cap](../dirk14-eight-old-two-active-copies-distinct-cap/README.md),
with the updated interpolant \(H_*\) on the five earlier
distinct off sites (using the first height at \(1\)).
Here we divide all heights by their common nonzero \(\eta\)
and absorb its factor in the scalar operator coefficients.
For the new normalized label \(v\) and height \(s\) at
amplitude one, the actual mark difference is
\[
 (v-1)\left[E_*+sF_*+
       \frac{s-H_*}{C_*}(JC_*+sK(C_*))\right]+b_{0*}+sB_{1*}.
\]
This is the genuine height correction on the new distinct
self; the within-repeat tap has canceled.
At the literal polar \(p=1/8\) the expression is exactly
\[
 \frac{v-1}{12v(2v-1)(7v^2-7v+1)}
 \left[s^2+2v(56v^4-112v^3+73v^2-17v+1)s
      +4v^4(v-1)^2(7v^2-7v+2)\right].
\]
The prefactor is live on the certified branches. The exact
symbolic replay proves this identity and the discriminant
factor after substituting the previous contact update.
Call the monic quadratic in brackets \(G(v,s)\).

## Exact moving scalar pencil

Let \(\rho\) be the physical scale and \(X=\rho Y\).
The three earlier prescribed nonrepeated proper labels are
the roots of \(L_0=(2Y-1)(7Y^2-7Y+1)/14\), with heights
\(Y(1-5Y+5Y^2)\) at amplitude one. Their physical hull
is \(L\). Use
\(W'=X(1-X)(X-\rho)(X-2\rho)(X-3\rho)\).
The remaining four distinct labels are roots of the monic
\(Q_4\) with \(\Omega=-W'LQ_4\).
The three prescribed cardinal numerators and the two
ordinary hull moments give a five-by-five polynomial
linear system for the lower coefficients and \(u=U/\rho\).
The three symmetric sums are exactly \(70,35,21\):
polynomial inversion of \(1-5Y+5Y^2\) modulo \(L_0\)
and taking degree-two coefficients gives these cardinal
sums without radical rounding.

The replay verifies all five Cramer identities over
\(\mathbb Q[\rho]\). Write \(D\) for the determinant,
\(T=DQ_4\) for the Cramer polynomial, and \(N_u=Du\).
For a root \(x\) of \(Q_4\), its true scalar numerator
\(\kappa\) is \(K(\rho,x)/D\), where \(K\) is the integral
of \(-W'L\) times the synthetic quotient \(T/(X-x)\).
This gives its eligible height exactly as
\[
           s=x\,\rho N_u/K(\rho,x),\qquad v=x/\rho .
\]
Consequently the two genuine equations are
\(Q_4(\rho,x)=0\) and \(G(x/\rho,s)=0\).

## Rigorous real ingress and literal checks

Both equations have a common real solution in the rational
box centered at the exact decimal strings in replay.py,
near \((.20486210457198745,-.01239038734251310)\),
with each coordinate radius \(10^{-54}\).
The checker bounds all true rational derivatives on the
box with outward arithmetic. Its fixed rational
preconditioner is nonsingular, the infinity norm of the
derivative of the associated fixed-point map is below
\(1/10\), and the center shift is smaller than \(1/10\)
of the radius. Thus the map takes the closed box into
itself and its real Banach fixed point gives the exact
common zero. This proves existence; no equality is
inferred from a small numerical residual.

The other three simple physical filler roots are separately
bracketed uniformly on the scale box. All twelve scalar
sites, cardinals, required diffuse heights, and old
restoration divisor have strict nonzero guards. Both shared
old/late weights remain live. The two physical copies of
the proper repeated label have live weights from the
two-by-two split at the **new** scale, not the earlier
fixed-scale split. Both hull moments and all exact
degree-thirteen scalar requirements are rechecked.

At the common real root, take the unique scalar cardinal
row on the six off donor labels. Shift its repeat tap by
the first marked residual divided by the **true height
difference**; the matching second is paid by \(G=0\).
The actual independent repeated tap is strictly nonzero.
This gives a real ninth causal row satisfying both original
marked actions, the true local-height action, and all six
scalar actions. The definitions and theorem establish the
equalities; the outward evaluations are independent guards
and read checks. No later row is claimed.

## Replay

Requires SymPy and python-flint.
In this directory run python3 -B geometry.py followed by
python3 -B replay.py and compare with expected.txt.
Run sha256sum -c SHA256SUMS for the frozen sources.
