# The weighted literal-origin hull has no prime-field place at nineteen

Consider the normalized real width-twenty DIRK14 seven-pair chart with
\((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight physical ordinary
weights and the literal first class weighted. Let its proper
weighted-node hull be \(W_\theta=J_7+\theta J_6\).

**Theorem.** There is no tableau in this chart if a valuation on
\(K=\mathbb Q(\theta)\) extending the \(19\)-adic valuation has
projective residue \([1:\theta]\) in
\(\mathbb P^1(\mathbb F_{19})\).
For an integral \(\theta\) this condition is
\(\bar\theta\in\mathbb F_{19}\); a nonintegral \(\theta\)
has the projective infinity residue. The
condition is on the image of the parameter, not on the
entire residue field or on the tableau coefficients.

In particular **no rational parameter** is possible in
this chart. The conclusion is not an exclusion of arbitrary
algebraic parameters whose residues lie outside the
prime field at every suitable place. No other rank
chart and no unrestricted real \(20\)–\(21\) bound is
changed.

## 1. The projective dispatch

At a specified place, extend the valuation to the hull
splitting field and then to the actual coefficient field.
For the integral parameter use the primitive affine
polynomial \(J_7+tJ_6\), \(t=\bar\theta\). At infinity
use the degree-seven homogenization with finite
part \(J_6\). The
[homogeneous lift and omitted-role argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-seventeen/README.md)
gives the exact finite root lifts, with the projective
root at infinity retained in the degree count.
Here the arithmetic verifies all role tuples, not a
single tuple transported by an assumed Galois group.

* For \(t\in\mathbb F_{19}\setminus\{12,-1\}\) the
  residue hull has seven distinct nonzero roots.
  The ordinary replay excludes all \(1260\) early-dead
  and \(420\) all-live roles at each such residue.
* At \(t=12=8/7\) in \(\mathbb F_{19}\), there are
  six distinct nonzero residue roots and one simple
  zero. The ordinary replay first excludes the
  \(360/120\) early/all-live roles omitting the
  zero lift. The extra \(900/300\) roles containing it
  are treated by the exact near-zero changes of
  scale, with one valuation-guard repair below.
* At infinity, the ordinary replay similarly treats
  \(360/120\) roles omitting the sole nonintegral
  proper root. Its inclusion is then dispatched
  among first three, fourth, and fifth, by the
  exact infinity methods with their field checks
  replayed at nineteen.
* At \(t=-1\), for \(\theta\ne-1\) use the pinned
  [nearby Lobatto exclusion at nineteen](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-nearby-lobatto-nineteen/README.md).
  For \(\theta=-1\) exactly use the separate
  [exact Lobatto exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-exact-lobatto/README.md).
  The latter does not rely on dividing by the
  parameter plus one.

Thus every prime-field projective residue is covered.

## 2. Ordinary residues: secondary valuation checks

The characteristic-zero hypotheses and normalizations
are those of the
[finite-spectrum equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md)
and the
[all-role scalar and single-completion proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-rational-reducibility/README.md).
The following checks repair actual failures of the
first-pass residue guards at nineteen; they are not
assumed from the seventeen computation.

### Early-dead repair at residues \(6,14\)

Use the true early scalar probes \(\phi,\psi\) and the
marked polynomial \(p_0\) on the first three. Let \(z\)
be the ratio of the two nonzero heads, and \(D,N\)
the scalar fourth minors as in the early proof.
The two projective guards test the fourth cubic and
the cancelled scalar fifth linear polynomial. If
their first test has a common root, the leading
coefficient of the actual fourth cubic is a unit,
so \(z\) is integral; the common residue factors
are linear. In these residual roles \(z\), the
normalized first scalar multiplier \(U_\phi(d)/z\),
\(\phi(d)\) and the early cut coefficient \(\ell_0\)
are all units. The unscaled scalar and marked
fourth equations give
\[
 \bigl[\mathcal J\phi(d)-h_dU_\phi(d)/z\bigr]
        [p_0(d)+h_d]-\phi(d)\mathcal J p_0(d)=0 .
\tag{1}
\]
Its leading coefficient is a unit, so \(h_d\)
is integral. Check the residual roots of (1)
with both *unscaled* scalar fifth determinants
eliminated against their fifth head. When \(D\)
is a unit also impose \(h_d=zN/D\), but never
use that division at a reduced zero of \(D\).
The surviving fourth-head factors are linear.

For any surviving residue point, pivot in the
actual tableau with
\(\Xi=\psi-\psi(d)\phi/\phi(d)\) and
\(\widetilde p=p_0-Y\phi\), with
\(Y=(p_0(d)+h_d)/\phi(d)\).
Both inputs, adding the head to the latter,
are zero through the fourth after compensation.
The \(\phi\) head multiplier is \(w_\phi(x)=U_\phi(x)/z\);
the \(\Xi\) multiplier \(w(x)\) is affine.
It is not identically zero: the true early cut
primitive map is injective on the two live
evaluations, and \(\ell_0\ne0\) makes the two scalar
probes independent.
Any completion before the fifth satisfies
\(w_1\sigma=-w_0\) for \(w=w_0+w_1x\).
The pair's diagonal is \(Y w_\phi(\sigma)\),
by the physical completed-pair difference.
Use the fifth bank with these multipliers,
clearing the appended row by \(w_1^2\) if there
is a completion. The numerator for its last
entry uses
\(Y[w_1w_\phi(0)-w_0(w_\phi(1)-w_\phi(0))]\).
The scalar and marked feedback equations
are homogeneous in the unknown fifth head
as before. No unit assumption on that head
or on the residue of \(w_1\) is needed.
Both fifth alternatives fail.

### All-live singular and pole repairs

When the fourth diagonal is integral but \(\bar L=0\),
also \(\bar I=0\), and the first heads lie on the
usual fixed projective line. At the residual failures
(residues \(0,2\)), the monic fourth quadratic and
the scalar fifth cross-product leave linear
fourth-head factors, with \(\bar F=\overline{\phi(d)}
\ne0\).
Use the actual \(\phi(d)\) pivot:
\[
       \sigma_*=\psi(d)/\phi(d),\qquad
                   Y_*=(p_0(d)+h_d)/\phi(d).
\tag{2}
\]
They are integral and \(\bar\sigma_*=d\).
The same formulas apply in the two small-first
singular roles of the zero-lift chart; there the
adapted head and physical-row scalings are kept
exactly as in its proof. Use
\(\Xi=\psi-\sigma_*\phi\) and
\(\widetilde p=p_0-Y_*\phi\).
Their multipliers are \(x-\sigma_*\) and the
negative constant \(-Y_*\).
With a completion its clock is \(\sigma_*\)
and its diagonal is \(Y_*\).
The regular-style fifth banks therefore apply
even though \(L\) was not a valuation unit.
They exclude the exceptional singular line.
If a guard is checked with \(\bar F=0\) in this
integral-diagonal case, the first scalar fourth
equation instead gives
\(\bar h_d=\overline{\mathcal J\phi(d)}\), and
the scalar fifth check is used there.

At the remaining fourth pole roles (residue \(6\)),
the usual pole normalization has
\(\bar F=\bar L=0\) and \(\bar h_d=-\bar p_0(d)\).
Define the actual integral numerators
\[
 U_4=\mathcal J\phi(d)-h_d,\qquad
 V_4=\mathcal J\psi(d)-d h_d,\qquad
 Y_4=\mathcal Jp_0(d).
\tag{3}
\]
The test earns \(\bar U_4\ne0\).
The fourth equations identify
\(U_4=\delta_d\phi(d)\), \(V_4=\delta_d\psi(d)\),
and \(Y_4=\delta_d(p_0(d)+h_d)\).
Thus the two ratios in (2) are now
\(V_4/U_4,Y_4/U_4\), which are integral despite the
pole of the actual diagonal.
The same \(\Xi,\widetilde p\) banks, evaluating
at these ratios rather than assuming any regular
fourth normalization, exclude both fifth cases.
No scalar value is assumed to be a unit at
a place before its role guard verifies it.

## 3. The two projective boundary computations

The zero lift uses the exact scalings and phase
dispatch in the
[near-zero proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-near-zero/README.md):
all early-dead positions, then small fifth, small
fourth, and small first-three roles in the
all-live branch. The two small-first singular
role exceptions are handled by (2) above.
Every one of the \(900/300\) roles containing
the zero lift is checked.

For a nonintegral proper root, use the exact
[first-three](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-infinity-complete/README.md),
[fourth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fourth/README.md),
and [fifth](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-far-fifth/README.md)
phase calculations. The characteristic-zero
identities and role positions are unchanged;
the guard units, projective head conditions,
and sixth-row checks are all tested afresh over
the finite splitting field at nineteen.
This covers the \(180+360+180\) first-three
roles, \(180+60\) fourth roles, and \(180+60\)
fifth roles. Together with the omitted-root
case it exhausts infinity.

## Replay

The wrapper applies the small nineteen source
patches to the pinned role engines and checks
the exact patched source hashes.
Its ordinary transcript gives, for each residue,
the splitting degree, number of usable roots,
and the orbit/role/failure counts for early-dead
and all-live branches separately.
The boundary transcripts give the role and
Frobenius-orbit counts.
The standard and direct modes use the
independent residue fibre and polynomial/quotient
arithmetic of the corresponding pinned checks.
The two Lobatto assertions at the remaining
residue are pinned results, not extrapolations
from another prime.
This is a written proof with exact arithmetic,
not a Lean-native or unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
