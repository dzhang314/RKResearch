# The certified multi-radius scalar kernel fails the actual third-last cubic contact

At the exact real root in the
[three-radius scalar kernel packet](../dirk14-seven-old-separated-zero-pair-multiradius/README.md),
no order-twelve method in the same retained restored
fold can have the three ordinary tail pairs as adjacent
reflected pairs, in **any** of their orders or orientations.
The fixed front remains two raw zero helpers, the earlier
co-site active copy, two first reflected ordinary arms and
the ordinary center. The physical final row is the other
co-site copy. We use the same retained scalar \(P_{13}\),
actual \(D_0=0\), local \(d=D_1\), and \(D_j\) long reads
on \(Z_7\). This is a scoped failure at that exact scalar
point, not an exclusion at moved inputs or arbitrary
tail interleavings.

## The original high marker before any raw fitting

The true one-leaf budget, uniformly verified original
\(Z_7\) and shallow \(Z_8\) spans, and decoder correction
are as in the
[padded rank proof](../dirk14-seven-old-separated-zero-pair-second-radius-padded-cap/README.md).
The two genuine \(c^8\) gates of an order-twelve method
force \(h,D_2\) to have pooled cofactors of degree at most
two, after their existing shallow \(Z_8\) placements.
The true actions impose the same two \(\mathcal F\)
equations of rank two on quadratics at the certified root.
The last column contacts therefore **derive** \(D_2=\lambda
h+\eta d\) as in the earlier cofactor proof, with no
imposed tie. An alternative choice of which reflected
radius sits last already fails the corresponding
normalized two-contact determinant unless it is \(\delta\).

Now consider \(D_3\). At order twelve, for each
\(|t|\le8\) the actual weight-\(c^j\) reads of \(A\Phi_t\),
\(j\le3\), and the integrated padded outputs have order
at most twelve. Expansion in \(1-c\) gives
\(D_3^\top z_t=0\). From shallow \(Z_8\), \(D_3\) thus
has a pooled cubic cofactor \(R_3\), vanishing at
the helper outputs in the dual vector as well. The
true unary case forces \(N^\top D_3\perp Z_7\), since
the decoder correction lies in \(c(c-1)P_3\).
Hence \(\mathcal F(R_3)=0\). As the same functionals
already kill both \(R_h\) and \(U R_h\), whose
coefficients are independent, and have rank two
on \(P_3\), necessarily
\[
                         R_3=(s+t U)R_h .
\]
Thus the pooled ordinary ratio \(D_{3,i}/h_i\),
when \(h_i\) is live, is \(s+tU_i\). We never
need to divide by \(h\) at the third-last site.

## The three actual last ordinary columns

Write \(x\) for the proper repeated reverse clock,
\(y\) for the last ordinary reverse clock and \(z\)
for the preceding one, in either orientation of the
last reflected \(\delta\)-pair. At \(y\) true \(D_0,d\)
moments (two reachable rows) give
\[
    D_{3,y}/h_y=(x-y)(2x^2+2xy-y^2)/x^2 .
\]
At \(z\), test its four true column moments by
\(p(T)=(T-z)(T-y)(T-x)\), which vanishes in all
three reachable rows. Then
\[
     D_{3,z}/h_z=(x+y+z)\lambda
                   -\frac{\int_0^z p(T)dT}{h_z/w_z}.
\]
The function \(h_z/w_z\) is the actual penultimate
contact from \(D_0,d,D_2\) and the now forced tie;
it is guarded nonzero. The two displayed values
at the distinct \(U_y,U_z\) determine \(s,t\).

Let \(v\) be the third-last ordinary reverse clock
and \(U_v=2v-1\). Test its actual four column moments
by \(p_v(T)=(T-v)(T-y)(T-z)\). Every reachable
row except the final pair member vanishes. The
remaining incoming coefficient is \(2h_v/x^2\)
in weighted units because the other pair member is
earlier. The full necessary equation is
\[
 \left[s+tU_v-(v+y+z)\lambda-2p_v(x)/x^2\right]
       (h_v/w_v)+\int_0^v p_v(T)dT=0 .
\]
It is in the original coefficient chart, not a
numerically imposed \(D_3\) relation.

At the certified cube, both alternative choices
\(b,c_0\) for the last reflected radius have
strictly nonzero contact determinants (both negative
in the frozen normalization). With \(\delta\) last,
the four possibilities \(U_v=\sqrt b,-\sqrt b,
\sqrt{c_0},-\sqrt{c_0}\) give strict residual signs
\((+,+,-,-)\) in each of the two final-pair orientations.
This covers either ordering of the other two pairs and
either sign ordering inside them. Changing orientation
of the first reflected pair changes neither because
the chronology inputs vanish at both its sites.
All signs and denominators are outward-certified on
the whole common-root cube, not estimated at a midpoint.

No raw order-twelve claim follows from the scalar root;
this packet supplies a strictly necessary original
causal read that defeats it before fitting physical rows.

## Replay

The only new executable predecessor is the certified
multi-radius scalar root with its known dependency
chain. Python 3 and python-flint are required.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
