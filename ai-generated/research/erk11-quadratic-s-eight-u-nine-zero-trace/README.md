# The row-eight/nine/eleven adjusted adjoint has nonzero carrier trace

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
quadratic chart with seven distinct active clean clocks, take
\(s,u,v\) at physical rows 8,9,11. The affine correction
\(\ell\) in the [two paid mixed gates](../erk11-quadratic-s-eight-u-nine-mixed/README.md)
**cannot be identically zero**. This result does not assume either
mixed slope is nonzero, does not use a forward residual as a guard,
and leaves a nonzero-trace, live-slope large-factor case open.
The real ERK11 interval remains 17–18.

## Actual adjoint support and paid moments

Use the earlier notation \(v=c_{12}=1-ty\), \(\theta=1-y\),
\(H=X(X-r)\), \(L=R_\dagger/b\) of grade four, and
\(J_d=\mathcal J W_d\). The literal support of \(A^*L\) is
contained in the first nine physical rows. Its entire carrier
trace equals the trace of \(\ell(C)L\), so if \(\ell=0\), all its
literal carrier coordinates vanish. Its only possible nonzero
actual clean coordinates have clocks \(0,r,s,u\); none of
\(v,\theta,1\) has occurred yet. This is stronger than a
statement about the model's signed virtual weights.

The ordinary two-charge determinant \(D\ne0\) remains a physical
guard. For its reconstruction use
\[\phi(X)=(X-s)(X-u)=X^2-(S/D)X+T/D.\]
The test polynomials \(H\phi\) and \(XH\phi\) annihilate all the
possible actual support just listed. For a nominal polynomial
\(P\) of degree at most five, the identity
\(\langle A^*L,P(C)\mathbf1\rangle_b=\int J_dP\)
is paid by transposing against \(A P(C)\mathbf1\) at grades
\(4+(\deg P+1)\le10\). Thus with \(m_j=\int J_d H X^j\), the
zero-trace branch requires both
\[
 Dm_2-Sm_1+Tm_0=0,\qquad Dm_3-Sm_2+Tm_1=0 .
\]
The first paid mixed-norm numerator is a third necessary test,
without any mixed-slope guard.

## Exact finite guard matching

The earlier exceptional earliest \(E=0\) stratum is already
excluded. On \(E\ne0\), use the nonzero scales for \(Q,X-v,W_d\)
from the earlier packet. The three numerators above have
bidegrees \((13,14),(13,14),(34,36)\). The two exact padded
projections from the first numerator against each other
numerator have degrees 288,732 in \(r\) and 287,730 in \(y\).
Their respective monic gcds have the precise forms
\[
 (r-3/2)(r-1)(r-3/4)^{25}(r^2-8r/3+2)^{23}P_{89}(r),\qquad
 y^{52}(y-1)(y-3/4)^{25}Q_{89}(y),
\]
with squarefree degree-89 residual factors. The stated quadratic
has no real root. The distinct physical clean clocks forbid
\(r=1\) and \(y=0,1\); direct \(r=3/2\) specialization gives gcd
1, and \(r=3/4\) requires \(y=3/4\), contrary to \(E\ne0\).

Independently construct the two small guard polynomials
\(D,a_0T-a_1S\), with \(a_j=\int J_d Q H X^j\) in the same
cleared scales. This pair is an **auxiliary system**, not an
assumption that the row-ten chronological law holds in this
row-nine chart. Its exact guard projections both have degree
238; the \(r\) projection contains \(P_{89}\) and the leading
\(y\)-coefficient of \(D\) is coprime to \(P_{89}\). Every
\(P_{89}\) root therefore has an actual finite common complex
\(y\) of this guard pair. The opposite guard projection contains
\(Q_{89}\) as an exact factor; its full catalog is three linear
factors and degree-89 and degree-99 factors.

At 512 directed bits, there are 191 disjoint complex boxes in
that catalog, with 18 real possible physical boxes (17 from
\(Q_{89}\), plus \(y=3/4\)). For each of 17 real \(P_{89}\) roots,
the exact guard system excludes all but one of the **full** 191
boxes, and the three physical test numerators independently
leave only the identical real box. With finite existence and
exact factor identity this is an exact joint guard match, not
an overlap of independently projected floating-point values.
All 17 matches require \(D=0\) and are forbidden; the other 289
real pairs are strictly rejected by directed evaluation.

Run `python replay.py` with Python FLINT 0.9.0, assertions on,
and the mixed-gate packet as a sibling. The original cleared
grade-four scalar identities stay in the inherited Lean file;
the exact bivariate and directed box checks are in this replay.
