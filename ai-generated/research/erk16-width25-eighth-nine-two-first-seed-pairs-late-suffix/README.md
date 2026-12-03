# Physical completion and the literal late suffix for two first-seed pairs

Assume the genuine original width-25 explicit ordinary
order-sixteen chart with \(f_8=9\), exactly two numerical
first-seed labels, and exactly four physical first-seed
sites, over a field with \(16!\ne0\).
Use rooted grades equal to size minus one and the notation
\(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb,\ d=2N(yb)-y^2b\).
As in the
[two-label census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md),
let \(a,z\) be the two labels, with the \(a\)-pair
finishing earlier, and let \(j_a<j_z\) be their
physical finishing positions (numbered from one).
Then \(h=Ns_a\) is supported strictly before \(j_a\)
and \(Ns_z=-h+\kappa s_a\).
The following consequences do not assert that the
four-physical-site chart is impossible.

* With unrestricted original terminal, \(j_a\ge13\).
  If there is a nonzero signed numerical \(h\)-pool,
  then \(j_a\ge15\).
* If the original terminal is literal, \(j_a\ge15\),
  and \(j_a\ge17\) if all signed numerical \(h\)-pools
  vanish. All original physically live sites outside
  the two first-seed pairs and after the last support
  of \(h\) have reflected clock zero. Moreover a
  first-seed pair at a nonzero label whose earlier
  mate is after the last \(h\)-support has zero
  signed original output pool.
* With literal original terminal, after either
  exact order-fifteen pair crop, if the surviving
  first-seed fibre has reflected clock zero or the
  shifted first seed is zero, the genuine shifted
  quadratic seed is a **nonzero multiple of \(h\)**
  on the reconstructed prefix.

## 1. Count physical head sites, not just quotient components

The true \(h\in L_2\) kills \(E_{12}\), so its signed
numerical pools have zero moments through degree twelve.
Its class modulo \(K s_a+K s_z\) has at least six nonzero
numerical components by the cyclic census; each
requires some actual physical \(h\)-site. If \(h\)
has at most thirteen distinct numerical labels,
their individual pools are zero by paid interpolation,
hence each must have at least two physical sites.
This gives at least twelve sites strictly before
\(j_a\). If some pool is nonzero, interpolation
instead forces at least fourteen **nonzero pools**;
the corresponding actual sites also precede
\(j_a\). In particular when fourteen or more
numerical labels occur, one cannot assume their
pools vanish: all-zero pools would already need
at least twenty-eight physical sites.

For a literal original terminal \(t\), the paid
midpoint jump gives \(f_5,f_6,f_7=5,6,7\).
Also \(b_t\ne0,\ s_t=0,\ y_t=0\), so all original
reverse flags vanish at \(t\). The
[live endpoint exclusion](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
makes evaluation at \(t\) nontrivial on
\(E_6^\perp,E_5^\perp\). Thus the exact terminal
debit gives \(\dim L_8\le11,\ \dim L_9\le13\).
If the class of \(h\) had just six numerical
components, their completed marks together with
the invariant two-dimensional \(s\)-space would
give an invariant rank-eight subspace of \(L_7\).
Its paid outgoing gain of four contradicts the
\(L_8\) cap. At just seven components the
invariant rank-nine subspace of \(L_8\) would
gain five, contradicting the \(L_9\) cap.
Hence at least eight actual quotient components
are required. In the all-zero pool case this
costs at least sixteen physical sites before
\(j_a\); in the nonzero case the fourteen-pool
count above still applies. This gives the
claimed two literal timing bounds.

## 2. The two genuine shifted suffixes when the terminal is literal

Use the
[later-fibre repair](../erk16-width25-eighth-nine-two-first-seed-pairs-repair/README.md)
and [earlier-fibre repair](../erk16-width25-eighth-nine-two-first-seed-pairs-early-repair/README.md).
In each, write \(T\) for retained physical sites
strictly after the last \(h\)-site. The original
literal \(t\) is not in the first-seed bank,
so survives either crop with its unchanged
nonzero output weight and reflected clock zero.
It belongs to \(T\) and is outside the surviving
first-seed fibre. The repair restriction therefore
forces all shifted live weights on \(T\)
outside the surviving fibre to have reflected
clock zero. If the shifted first seed is zero,
all shifted live weights on \(T\) have clock
zero. The literal terminal is used here as
an actual paid live clock, not as a separate
dimension inferred from the shifted tableau.

Both shifts leave weights outside the two
old first-seed fibres unchanged. Hence the
conclusion on the original live off-bank rows
follows. If the earlier member of a pair
lies after \(h\), consider the crop deleting
its later mate. The shifted output on the
retained earlier mate is the sum of the two
original weights, by the opposite \(s\)-entries
and the exact scalar shift killing the mate.
It is outside the surviving first-seed fibre.
If its label is nonzero it cannot be shifted
live in \(T\), so the original pair's signed
output pool is zero.

Finally write the original quadratic seed
\(d=\mu_a s_a+\mu_z s_z\), since it is
in the original \(L_1\). For either crop
let \(\lambda\) be the actual weight-to-seed
ratio at the deleted finishing site. Before
same-clock reconstruction the shift
\(b\mapsto b-\lambda s\) changes the
true quadratic seed to
\[
 (\mu_a+\lambda a^2-2\lambda z\kappa)s_a
       +(\mu_z+\lambda z^2)s_z
       +2\lambda(z-a)h .
\]
The reconstructed seed is the transpose
reconstruction applied to this row: the
modified output vanishes at the deleted
coordinate, and same-clock reconstruction
commutes with the diagonal clock.
It kills the deleted fibre row and
leaves the surviving row and \(h\) as
their retained restrictions.

If the surviving fibre has reflected
clock zero, or the shifted first seed is
zero, Section 2 gives \(y\widehat b=0\)
on all of \(T\). Strictness then forces
the actual shifted quadratic seed to
vanish on \(T\) too. The surviving fibre
has a nonzero finishing read in \(T\)
where \(h=0\); consequently its scalar
coefficient in the displayed expression
is zero. The shifted quadratic seed
is thus \(2\lambda(z-a)h\), and is
nonzero by the ordinary first reflected
moment: otherwise its first reversed
nonzero \(y\widehat b\)-row would have
quadratic seed \(-y_i^2\widehat b_i\ne0\).
In particular this forces
\(\lambda\ne0\) in this suffix case,
even for the earlier crop, where that
fact was not assumed.
