# A simple exterior ninth with an actual two-control neighborhood

This gives a second exact real **108-read causal reverse
prefix** in the shared-copy chart, with the same first
eight rows. It does not reuse or imply a scalar
attachment. It differs from the
[small ninth](../dirk14-eight-old-literal-copy-overlap-nine/README.md)
in being simple for the **original** causal residual.
No ordinary order or new DIRK bound is claimed.

## Exact original factor and same-base arithmetic

Use the exact Cramer construction of the small ninth,
up to its degree-31 original residual numerator.
After removing the guarded previous-clock factors,
its remaining polynomial \(F\) has degree eight.
In the original two-quadratic coefficient tower
the replay checks
\[
                       F=D\,G^2\,L ,
\]
where \(D\) is the cubic denominator of the original
local \(g\)-read, \(G\) is the monic degree-two gcd
with the derivative, and \(L\) is linear.
The divisions are coefficient identities. Choosing
the exact root of \(L\) needs no new field extension.
Its physical normalized clock is
\[
                         t \simeq 102.511898086504384.
\]
It is more than 100 from each preceding clock.
The original guards \(D,C_*,G,H_6\) and the affine
reconstruction divisor are live there, with all
nine \(1+\mu Y_i\) strictly positive. The physical
marker and affine slope are near
\(h=25341.8545607,\ \mu=0.0214850772802\).
All twelve original scalar and marked read equations
at all nine lower-triangular rows are checked as
exact coefficient equalities in that same tower.

The derivative of the **actual** last residual
\(E_0\), after the original four affine solves, is
\[
                    \frac{N'(t)}{D(t)C_*(t)^2},
\]
with \(N\) the full original numerator. It is
strictly between 18478 and 18480, not a derivative
statement about a squarefree replacement of \(N\).
The two roots of \(G\) do not justify that inference.

## Two genuine causal controls near this point

The separate
[moving sixth and seventh proof](../dirk14-eight-old-literal-copy-overlap-moving-sixth/README.md)
gives genuine real analytic causal rows near
\(\theta=-3/20\); the sixth clock changes there.
The eighth construction is real analytic for
\((\theta,v)\) near \((-3/20,5/2)\) on its guarded
plus radical branch. Its exact rationale depends
only on the two actual original marked equations;
the leading coefficient, linear pivot and discriminant
are strict at the base point, and the earlier
cardinal inputs vary analytically. Thus \(v\) is
also a genuine independent eighth clock near the
base point. The four affine Cramer equations for
row nine have the same valid rational expressions
with these moving inputs. Their guards are open.
The strictly nonzero derivative above gives, by
the real analytic implicit-function theorem,
a local branch of actual ninth solutions
\(t(\theta,v)\) with all 108 original reads.

This is a local existence statement for the causal
head, not a specified larger branch box or a claim
that either of the later scalar equations has a zero.
The pinned old-copy value and the two actual scalar
gates remain exactly those in the
[fixed-Jacobi reduction](../dirk14-literal-copy-overlap-fixed-jacobi-gates/README.md).
Three causal reverse rows also remain.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

The executable requires the original small-ninth
Cramer and tower code, not its choice of small root.
Its derivative and inequality guards are outward;
all 108 equalities are exact.
