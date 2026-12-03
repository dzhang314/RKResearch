# A literal rank-three F13 two-Jacobi forward head

This gives thirteen strict real forward rows and a **genuinely
rank-three old primitive-response frame**, not an ordinary
order claim. Two independent actual lower modes survive;
the first delayed column is in their span, while the
other delayed column gives a nonzero separate \(h\)-entry.
No raw rows are supplied. The rank drop required by the
[paired-rank necessity](../erk12-f13-real-paired-rank-three-necessity)
is hence physically attainable by itself.

Use the same normalized free-\(\sigma\) F9 opening and
literal two new corrected integrations as in the
[first enforced-Jacobi F13 construction](../erk12-f13-true-jacobi-delayed-ten),
at \(\Theta=5/2\), now with a different old real root.
In its two-dimensional actual size-six source write
\(H=(H_0,H_1)\) and \(F(t)=I_tH\) in the unscaled variable.
Let \(h=1/2\), \(J_5\) be monic for \(X(1-X)\), and
\(j(t)=-tJ_5(\rho t)\). Choose \(y\) by the same
ratio that forces \(I_eK_6=0\) after physical dilation
by \(\rho\), with \(K_6\) the true six-site nodal polynomial.

The two actual early means at \(1,\sigma\) are
independent. Define the coefficient vector \(a\) by
\[
 F(1)a=j(1),\qquad F(\sigma)a=j(\sigma).
\]
The literal later tap is
\(\kappa=(F(y)a-j(y))/(H(x)a)\), exactly paying the
same target at \(y\). The first defining equation pays
\(F(x)a=j(x)\). Thus after the argument change, a true
linear combination of the two original lower physical
columns is \(-sJ_5(s)\) on all seven evaluation coordinates.

Define the unscaled polynomial
\[
 P=K_5(X)(X-u),\qquad
 u=I_{h/\rho}(XK_5)/I_{h/\rho}K_5,\qquad
 K_5=X(X-1)(X-\sigma)(X-x)(X-y).
\]
Let \(m\) solve
\(F(1)m=I_1P,\ F(\sigma)m=I_\sigma P\) using the same
live two-by-two minor. The next two defining equations
are
\[
 F(x)m=I_xP,\qquad
 [F(y)-\kappa H(x)]m=I_yP .
\]
The last defining equation is \(J_5(e)=0\), isolated
in \((.2655,.2656)\). All four original equations are
evaluated by a single outward rational-preconditioned
contraction. The certified radius is \(10^{-65}\),
with center displacement below \(10^{-148}\) and
contraction coefficient below \(10^{-47}\).
The explicit old denominator and clock-separation
guards in the checker have magnitudes above \(3\cdot10^{-7}\).
No captured or projected least-squares zero is used.

Append the strict actual rows \(I_h D_{11},I_eD_{12}\)
and use the literal degree-six correction polynomials
\(P/P(h/\rho)\) with dilation, and \(K_6/K_6(e)\)
respectively. The identities \(I_hP=0\) in physical
coordinates and \(I_eK_6=0\) hold by the defining
ratios. At the old evaluation sites, the third physical
column \(\mu^3\) equals the true primitive of the first
of these correction polynomials where it is nonzero.
The two defining \(m\)-equations prove equality with
the corresponding combination of the old lower
columns, including the actual \(y\)-tap, after the
change to the physical cardinal basis \(H(x),H(y)\).
At the other three sites \(\mu^3=0\) as are both lower
columns. The physical rank is exactly three: the
first two are independent, and the fourth, with
nonzero residue at \(h\), cannot be in their span.

The original row replay checks thirteen distinct strict
rows and all seven arbitrary-column coordinate
evaluations and primitive discrepancies. Both independent
rooted recursions check all 37 true dense-six inputs,
physical cumulative ranks 8/11/13, two independent
delay reads on the 28 actual safe size-seven trees,
and nonzero safe size-eight source among 47 actual
trees. The old cumulative eligible sources through
sizes seven/eight have ranks 2/5 in this sample.
The upper bound 5 here also follows because both
old lower responses are supported on four sites,
and the degree-seven interpolation kernel has at most
one dimension. The rank-three result is about actual
primitive coefficients, not a claim that the old
eligible space has rank three.

## Replays

Python 3 and python-flint. Set RK_RESEARCH_DIR to
the canonical research directory for out-of-tree replay.
The optional discovery/refinement script is not needed
by the certificate.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B bound.py | cmp - bound.log
    python3 -B physical.py | cmp - physical.log
    python3 -B profiles.py | cmp - profiles.log
