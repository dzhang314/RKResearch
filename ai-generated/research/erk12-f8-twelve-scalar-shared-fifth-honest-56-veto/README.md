# The honest fifth and honest sixth each fail the shared missing-rank fifth

This closes the two exceptional actual chronological
placements left open by the
[nonzero-six and early honest dispatcher](../erk12-f8-twelve-scalar-shared-fifth-honest-dispatch).
The same physical topology, genuine scalar \(H P_2\)
through four, actual pure old correction \(Z_4\), and
shared fifth scalar outputs \(H P_3\) are assumed.
Writing \(H_i=D(Y_i)/\gamma_i\) with affine nonzero
\(D\), its sole possible honest scalar \(H=0\) is
considered in each of the two remaining positions.
These are value equations at that scalar, not a
normalized cofactor quotient at it.

No scalar geometry, abscissa signs, or nonzero old/late
weight signs are assumed. Combined with the regular
dispatcher this excludes the shared fifth in this chart
for every possible affine \(D\) placement. The same
dispatcher verifies the actual \(P_4\) fifth bound
from ordinary order twelve in the guarded canonical
and full-size-six forward branches; leaving shared
\(D P_3\) then gives full scalar \(P_4\), already
excluded by the
[terminal contact result](../erk12-f8-twelve-scalar-terminal-contact-veto)
with the genuine old correction \(Z_4\) available
through five. This does not exclude other 20-stage
tableaux or the separate order-ten control.

## Actual linear comparisons used in either case

All nonconstant nominal inputs in \(Y P_3\) through
length four are genuine clock powers and their linear
combinations. For a set of *dirty* actual sites with
\(H_i\ne0\), use its true leading functional with
coefficients \(1/(H_i E'(Y_i))\).
On four such sites, a nominal input \(P\in YP_3\)
can be matched there by the genuine \(H P_2\) if
and only if its leading functional is zero.
On five dirty sites this is exactly the two
conditions for \(P\) and \(Y P\), since those
are the two highest coefficient tests for the
quadratic interpolant of \(P(Y_i)/H_i\).
Consecutive dirty-set leading sums differ by
multiplying by the new actual node factor.

After subtracting the matching actual \(H P_2\),
adjust the raw earlier old nonorigin value using
\(Z_4\); that correction is exactly zero on genuine
scalar sites. All inputs vanish at the old origin,
so its possible transmission does not spoil these
zeros. If an honest site at \(r\ne0\) is itself a
donor, the additional true input condition there
is \(P(r)=0\), since \(H(r)=0\).
If an honest site is the current **receiver** with
zero actual history, the primitive value condition
is exactly \(I_rP=0\), since its permitted scalar
defect is zero. No honest value is divided.

## Honest actual fifth

Let \(M\) be the leading functional on the first
four dirty actual scalars, let \(r\) be the actual
honest fifth, and let \(w\) be the actual sixth.
The latter is dirty. The genuine comparison just
proved gives \(I_rP=0\) whenever \(M(P)=0\) on
\(Y P_3\). The functional \(I_r\) is nonzero there
because \(I_rY=r^2/2\ne0\). Thus \(M\) is nonzero,
and \(M(P)=c I_rP\) for some \(c\ne0\).

Let \(N\) be the leading functional on the five
dirty actual scalars obtained by adding \(w\) to
the first four. If \(P(r)=0\) and \(I_rP=0\),
the true history can be erased on the four dirty
donors, the honest fifth and the older raw donor.
The original primitive is zero on all first five
dirty output sites, including \(w\).
Its \(H\)-normalized cofactor has degree at most
three, so \(N(I_Y P)=0\).
By containment of kernels, there are real \(b,d\)
with
\[
       N(Q)=bQ(r)+dQ'(r), \qquad Q\in Y^2P_3 .
\]
This includes any dependence or zero among the two
functional restrictions. Put \(n_j=N(Y^j)\).
The exact relationship
\(M(P)=N((Y-w)P)\) gives
\(n_{j+1}-w n_j=c r^{j+1}/(j+1)\).
For \(j=2,3,4\) substitute
\(n_j=b r^j+d j r^{j-1}\)
and the analogous value at \(j+1\).
Clearing the live factors yields
\[
  (j+1)\,[\,b r(r-w)+d(r+j(r-w))\,]=c r^2 .
\]
A degree-at-most-two polynomial vanishes at the
three distinct values \(j=2,3,4\), so it is an
identity. Its value at \(j=-1\) contradicts
\(c r^2\ne0\). This does not divide by \(b,d\)
or by any dirty moment.

## Honest actual sixth

Now the first five actual scalars are dirty.
Let \(N\) be their leading functional, \(w\ne0\)
the actual fifth, and \(r\ne0\) the distinct
actual honest sixth. The first comparison law is
\[
    N(Q)=\eta N((Y-w)Q'),\qquad Q\in Y^2P_3 ,
\]
from the first four to first five true dirty rows.
At the actual honest receiver, the original zero
history given by the two matching moments instead
imposes
\[
   Q(r)=\kappa N(Q')+\lambda N(YQ'),\qquad Q\in Y^2P_3 .
\]
Existence of all three real coefficients follows
without dividing any moment by containment of
kernels on the stated finite-dimensional space.

With \(n_j=N(Y^j)\), if \(\eta=0\) then
\(n_2,n_3,n_4,n_5=0\), and the second equation on
\(Y^3\) contradicts \(r^3\ne0\).
Otherwise let \(c=1/\eta\ne0\), so
\((j-c)n_j=jw n_{j-1}\), \(j=2,3,4,5\).
Set \(\alpha=\kappa/w+\lambda\) and
\(\beta=-\kappa c/w\).
The honest equation gives
\(r^j=(\alpha j+\beta)n_j\), \(j=2,3,4,5\).
All those \(n_j\) and affine factors are live,
including if some \(j-c=0\) or \(n_1=0\).
Use consecutive equalities and the recurrence,
multiplying without dividing by \(j-c\):
\[
   r(j+1-c)(\alpha j+\beta)
       =(j+1)w(\alpha(j+1)+\beta),\qquad j=2,3,4 .
\]
Again this is a quadratic identity. At \(j=-1\)
it forces \(\beta=\alpha\), since \(cr\ne0\).
If \(\alpha=0\) then both vanish, contradicting
the genuine \(r^j\ne0\).
Thus divide the identity by the nonzero
polynomial \(\alpha(j+1)\). The result
\(r(j+1-c)=w(j+2)\) has incompatible slopes
\(r\ne w\). All honest-sixth cases are excluded.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
The compact symbolic check covers the exact polynomial
identities and evaluations at minus one; the original
causal conditions and rank arguments are above.
