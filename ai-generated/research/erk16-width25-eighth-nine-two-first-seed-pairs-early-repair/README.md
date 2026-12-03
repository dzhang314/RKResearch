# The alternative early-fibre crop has a second exact late-row repair test

Assume the original two-label, four-physical-site chart
of the [two-pair repair](../erk16-width25-eighth-nine-two-first-seed-pairs-repair/README.md):
a strictly explicit width-25 ordinary order-sixteen
tableau over a field with \(16!\ne0\), \(f_8=9\),
and two physical first-seed pairs, with \(a\) finishing
before \(z\). Use the same actual
\(Ns_a=h,\ Ns_z=-h+\kappa s_a\), and physical clocks.
This time delete the **earlier** finishing site \(i\),
the last member of the \(a\)-fibre. Its original output
weight is **allowed to be zero**.

Put \(\lambda=b_i/s_i\), shift the original output
by \(-\lambda s\), and reconstruct the removed
read at \(i\) by its earlier physical \(a\)-mate.
Call the actual strict width-24 tableau
\(\widehat A,\widehat b\), with the same retained
clocks. Let \(T\) be the retained physical positions
strictly after the last nonzero \(h\)-site.
Its true order is at least fifteen. A strictly
supported correction \(u h^{\mathsf T}\) to
\(\widehat A\) would make it order sixteen if
\[
 \widehat b^{\mathsf T}u=0,\qquad
 \widehat b^{\mathsf T}C u=\lambda(z-a),\qquad
             (1+\lambda z)(s_z^{\mathsf T}u-1)=0,
                         \qquad \operatorname{supp}u\subseteq T .
\]
Thus no such correction exists in a real or other
paid original tableau satisfying the hypotheses.
This is a conditional repair test, not an
unconditional exclusion of the two pairs.

## 1. True prefix data and the two top errors

Write \(R,\Pi\) for the same-clock reconstruction
and restriction. The reconstruction identity
is \(R\Pi v=v-e_i(s_a^\top v)/s_i\).
It is the identity on \(E_{13}\) because the
two actual seed pairs have uniform stage reads
through that grade. Thus retained rooted vectors
through size fifteen are unchanged, and their
shifted outputs are still exact since
\(s\in E_{14}^\perp\).
The removed shifted weight is zero even when
\(\lambda=0\). Same-clock reconstruction commutes
with the clock mark. Therefore the true first row
on the cropped tableau is
\[
              \widehat s=(1+\lambda z)s_z
\]
on the retained coordinates. Indeed before applying
\(R^\top\) the shift replaces \(s\) by
\(s-\lambda Ns+\lambda Ys\), and \(R^\top s_a=0\).

The top nonunary residual is unchanged from
the later-fibre crop. Only a leaf plus child
of size fourteen can change its order-sixteen
output: all other nonunary child factors are
uniform in the original pairs, and all the
retained nonunary top profiles are copied
exactly. For the exceptional shape,
\[
             N(Cs)=(1-z)\kappa s_a+(z-a)h ;
\]
its \(s_a\) term kills the size-fourteen
child. Thus the actual output error is
\(-\lambda(z-a)h^\top\phi\), where \(\phi\)
is that child's retained stage vector.

For a top unary with child \(v\) of size
fifteen, the redirected contribution is
\[
       -\frac{(N(b-\lambda s))_i}{s_i}\,s_a^\top v,
       \qquad
       (N(b-\lambda s))_i/s_i=1+\lambda(a-\kappa).
\]
The direct shift adds \(-\lambda\kappa s_a^\top v\)
because \(Ns=\kappa s_a\).
The sum is \(-(1+\lambda a)s_a^\top v\).
As before, this row vanishes on the child
unless it is itself unary; for the double unary
shape it equals \(h^\top\phi\). Hence these
are exactly the two possible top families.
No coefficient was divided by \(\lambda\).

## 2. Genuine liveness consequences, including zero removed weight

As in the late-fibre repair, the update \(u h^\top\)
is strict for \(u\) on \(T\), and preserves the
clock since \(h^\top\mathbf1=0\).
It leaves all profiles through size fourteen
unchanged. The single lower output adjustment
is \(\widehat b^\top u\,h^\top\phi\)
at a size-fifteen unary; set it zero.
The two remaining size-sixteen adjustments
are \(\widehat b^\top C u\,h^\top\phi\) and
\(\widehat b^\top\widehat A u\,h^\top\phi\).
Thus the last coefficient must be
\(1+\lambda a\). Using the actual shifted
first seed and the two other required reads,
this is exactly
\((1+\lambda z)(s_z^\top u-1)=0\).
If soluble, this would yield a genuine
order-sixteen width-24 tableau, contradicting
the [existing floor](../erk16-arbitrary-ring-floor25/README.md).

In particular if \(1+\lambda z=0\), there
cannot be two physically live shifted weights
in \(T\) at different clocks. Otherwise the
finishing \(z\)-site is in \(T\) and can
supply \(s_z^\top u=1\); there cannot be
two physically live shifted weights in \(T\)
at distinct labels outside the \(z\)-pair.

If the original removed weight \(b_i=0\),
then \(\lambda=0\) and the retained ordinary
weights are unchanged. Any original \(z\)-site
in \(T\) of zero output weight would alone give
\(s_z^\top u=1\) and both other reads zero,
which is impossible. Moreover, if both
\(z\)-sites are in \(T\), their original
signed \(b\)-pool must vanish. Otherwise the
ordinary \(b\)-row on that two-site fibre
is not proportional to the opposite signed
\(s_z\)-row, so there exists a vector on the
pair with \(b^\top u=0,\ s_z^\top u=1\).
Its two sites have the same clock, giving
\(b^\top C u=0\) automatically and the
forbidden full repair. Thus when both late
sites occur and the removed weight was zero,
both individual \(z\)-weights are nonzero
and sum to zero. This last argument involves
no limiting case or cancellation of \(\lambda\).
