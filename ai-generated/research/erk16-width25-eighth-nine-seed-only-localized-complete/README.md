# The localized seed-only eccentric row is impossible at fifteen or more labels

Let a strictly explicit 25-stage Runge–Kutta tableau have
ordinary rooted order sixteen over a field \(K\) of
characteristic zero or \(103\). Use rooted grades equal
to size minus one. Write \(s=Nb-yb\), \(d=2N(yb)-y^2b\),
where \(N=A^{\mathsf T}\) and \(y=1-A\mathbf 1\).
Assume \(f_8=\dim F_8=9,\ s=0\), and the true quadratic
seed \(d\) is nonzero on physical rows at at least fifteen
distinct numerical \(y\)-labels. Suppose that the full
original annihilator \(E_8^\perp\) has a presentation
\[
 E_8^\perp=d K[Y]_{\le5}(y)+K\ell
\]
with \(\ell\ne0\) supported inside a single physical
quadratic-seed fibre. Then the tableau is impossible.
The presentation allows an initial extra row to be
adjusted by the degree-five seed band before taking
its localized representative.

Indeed at exactly fifteen numerical labels the
[fifteen-label seed-only theorem](../erk16-width25-eighth-nine-seed-only-fifteen-labels-complete/README.md)
already applies. In its proof the localized representative
has a fibre of at least three actual seed rows; the
opposite pair used by the two scalar gates is extracted
from that fibre, not assumed.

At sixteen or more numerical labels the
[localized transfer](../erk16-width25-eighth-nine-seed-only-localized-sixteen-labels/README.md)
applies directly to the presentation above. There are
exactly seventeen physical seed rows by the common
localized structural reduction. At seventeen numerical
labels the localized row would have at most one
physical coordinate, contradicting its constant
moment. At sixteen it is supported on the unique
actual two-member seed fibre. Its opposite coefficients,
the opposite \(d\)-coefficients and the original pair
ports are earned by that transfer; the proof does not
use the third physical row of the fifteen-label case.

This is the localized arm only, not a proof for the
polynomial or unshared divided presentations. No zero
condition on the unadjusted signed \(d\)-pools is
assumed, and no arithmetic transfer beyond the two
stated characteristic domains is used.
