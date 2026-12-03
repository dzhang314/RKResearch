# An exact late-row repair criterion for two physical first-seed pairs

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Use rooted grades equal to size minus one, \(f_8=9\),
\(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), and the true
first seed \(s=Nb-yb\). Assume there are exactly two numerical
first-seed labels and exactly four physical first-seed sites.
Use labels \(a,z\) for the two fibres, with \(a\) the first
to finish in original physical order. The
[two-label physical census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md)
gives
\[
               Ns_a=h,\qquad Ns_z=-h+\kappa s_a,
\]
where \(h\ne0\) is supported strictly before either
fibre's finishing row, and \(h\in E_{12}^\perp\).
This statement gives a necessary late-row restriction
on the original four-site chart, not its full exclusion.

## 1. The exact strict crop and its two top residuals

Both fibres are physical pairs with opposite signed
entries. Each signed row kills \(E_{13}\), so stage
reads through rooted size fourteen are equal within
each pair. Let \(j\) be the finishing row of the
\(z\)-pair and \(\tau=s_j\ne0\).
The original \(b_j\) is nonzero. Otherwise reconstruct
that latest physical \(s\)-site by \(s^\top v=0\)
from strictly earlier sites. This copies \(E_{14}\),
hence every child needed for a size-sixteen output;
the removed output term has weight zero.
This would be a strict order-sixteen width-24 crop,
contrary to the [arbitrary-ring floor](../erk16-arbitrary-ring-floor25/README.md).

Set \(\lambda=b_j/\tau\ne0\), shift the original
weights by \(\widetilde b=b-\lambda s\), and now
delete \(j\) using the **same-clock** reconstruction
\(R\) that copies its earlier \(z\)-mate.
Write \(\Pi\) for restriction to the retained
physical rows. The actual strict reconstructed
tableau is
\[
                   \widehat A=\Pi A R,\qquad
                   \widehat b=\Pi\widetilde b .
\]
The omitted shifted weight is zero.
The reconstruction identity is
\(R\Pi v=v-e_j(s_z^\top v)/\tau\).
It is exact on \(E_{13}\); therefore
the new retained stage vectors through
size fifteen are original restrictions.
The shifted order-fifteen outputs are
also exact by \(s\in E_{14}^\perp\).
The clock commutes with same-clock
reconstruction. In particular the actual
new first seed is
\[
          \widehat s=\widehat A^{\mathsf T}\widehat b
                            -\widehat Y\widehat b
                 = \sigma s_a,\qquad
          \sigma=1+\lambda(a-\kappa),
\]
where rows on the right are restricted.
Indeed before applying \(R^{\mathsf T}\)
the shift changes the first row by
\(-\lambda Ns+\lambda Ys\), and
\(R^{\mathsf T}s_z=0\).
This does not posit a vanishing first
seed on the reconstructed tableau.

At size sixteen there are exactly two
possible residual families. In each
display below \(\phi\) is the actual
retained stage vector of the size-fourteen
child; \(h\) has no deleted coordinate.

* For a nonunary root only a size-fourteen
  child plus one leaf can change the output.
  All other nonunary roots have child unary
  factors uniform on each original pair, so
  the shifted \(s\)-read is zero; their
  retained profiles are unchanged.
  For the exceptional shape,
  \(N(Cs)=(1-z)\kappa s_a+(z-a)h\).
  Pairing the size-fourteen child kills the
  \(s_a\)-term. The new output minus the
  original output is
  \(-\lambda(z-a)h^\top\phi\).
* For a unary root with size-fifteen
  child vector \(v\), its actual redirected
  entry contributes
  \(-(N\widetilde b)_j s_z^\top v/\tau\).
  The shifted output contributes
  \(-\lambda Ns^\top v=-\lambda\kappa s_a^\top v\).
  Since \(s^\top v=0\) and
  \((N\widetilde b)_j=(Nb)_j=z b_j+s_j\),
  their sum is
  \([1+\lambda(z-\kappa)]s_a^\top v\).
  The row \(s_a\) kills this child unless
  it is itself unary: otherwise its
  children give factors uniform on the
  pair through grade thirteen.
  For the double unary shape
  \(s_a^\top v=h^\top\phi\).
  This is the other residual family.

These computations use the true original
pair chronology, not just an equality of
numerical output pools.

## 2. A strict supported correction and its consequence

Let \(T\) be the retained physical sites
strictly after the last nonzero site of
\(h\). Try \(\widehat A+u h^\top\), with
\(u\) supported in \(T\). This is strictly
explicit and preserves the clocks because
\(h^\top\mathbf1=0\).
Since \(h\) kills the reconstructed
\(E_{12}\), it does not change any profile
through size fourteen. At size fifteen
a unary output gains
\(\widehat b^\top u\,h^\top\phi\).
If \(\widehat b^\top u=0\), it leaves
all order-fifteen outputs unchanged.
At size sixteen the only remaining
changes are \(\widehat b^\top C u\,
h^\top\phi\) for the leaf-plus-child
family, and \(\widehat b^\top\widehat A u\,
h^\top\phi\) for the double unary family.
Indeed the direct unary correction and
its possible quadratic propagation both
have coefficient \(\widehat b^\top u\);
they vanish under the stipulated zero.
Thus the repair is sufficient if
\[
 \widehat b^\top u=0,\qquad
 \widehat b^\top C u=\lambda(z-a),\qquad
 \widehat b^\top\widehat A u=-[1+\lambda(z-\kappa)] .
\]
By the actual prefix first seed identity,
the last condition under the first two is
exactly \(\sigma(1+s_a^\top u)=0\).

Any such \(u\) would make the reconstructed
width-24 method have genuine ordinary order
sixteen, contradicting the existing floor.
Consequently:

* If \(\sigma=0\), two distinct numerical
  clocks of physically live \(\widehat b\)
  sites in \(T\) already give the required
  two independent coefficients and are
  impossible.
* If \(\sigma\ne0\), first put \(u\) at the
  actual finishing \(s_a\)-site with
  \(s_a^\top u=-1\), which is possible
  because that site lies in \(T\).
  Two physically live \(\widehat b\)-sites
  in \(T\) outside the support of \(s_a\)
  at different clocks would then allow
  independent correction of the other two
  coefficients. Thus such a pair of late
  live labels is impossible.

This is a supported repair criterion and
its necessary late-liveness consequence.
It does not assume the criterion is
always soluble, and does not extend to
a three- or four-member first-seed fibre.
