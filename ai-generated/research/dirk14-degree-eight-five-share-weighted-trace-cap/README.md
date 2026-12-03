# Five proper measured overlaps also leave at most one original old trace

This is the other high-overlap case of the literal degree-eight
\(13+7\) fold. The six distinct measured old labels include the
physical old origin \(X=1\). The seven reverse new labels are
distinct, with first physical row \(X=0\) off the old hull.
**Exactly five proper labels are shared**; the remaining proper
new row is off. No signs or individual liveness are assumed,
and the support of all old output weights remains confined to
the six measured evaluation copies as in the
[degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md).

We prove that an ordinary order-fourteen completion would leave
at most one original size-eight shape on the measured old rows.
For a true nonzero sixth print and the earlier full physical
\(F_7\) support, this re-earns the
[old double-zero veto](../dirk14-degree-eight-full-support-eleventh-veto/README.md).
It does not constrain a different old support, shared first
origin, or repeated new labels.

## Paid scalar support

The eight possible numerical sites are \(0,1\) and six proper
ones: the five shared labels and the unique proper off label.
All eight **pooled** masses must be nonzero. For at most six
live sites, their hull squared has degree at most twelve,
zero weighted evaluation and positive integral. For seven
live sites at least one endpoint is included, since there
are only six proper sites. Use the square of the remaining
six-site hull multiplied by \(X\) at endpoint \(0\), or
\(1-X\) at endpoint \(1\). Again scalar degree thirteen gives
an impossible zero weighted evaluation of a positive integral.
In particular the unique proper off row is individually live.

## Shared dual rank and support

Use \(V=W_9\), \(R=W_{10}\), as defined in the
[four-share proof](../dirk14-degree-eight-four-share-weighted-trace-cap/README.md).
The \(BP_2\) evaluations are onto the two off coordinates
(both have \(B\ne0\)), so \(V\) is contained in the shared
five-coordinate space \(E\). The original \(D_0,\ldots,D_4\)
and transfers \(XR,MR\subseteq V,\ XW_{11},MW_{11}\subseteq R\)
are unchanged. The undivided first-live
\(D_2-XD_1\) comparison and the diagonal-invariant plane
argument of the four-share proof therefore still give
\(\dim R\ge2\) and \(\dim V\ge3\): neither argument used the
number of shared sites, only the live proper off row and
the fact that \(V\) is supported on the shares.

If \(\dim V\ge4\), \(W_8\cap E\) already has rank at least
four. If \(\dim V=3\) but \(V\) uses at least four shared
coordinates, \(V+XV\) has rank at least four: otherwise
\(XV\subseteq V\) and the distinct-clock projectors make
every coordinate in its support an axis, impossible.
The
[exact shared clock transfer](../dirk14-degree-eight-shared-four-axis-saturation/README.md)
puts \(XV\) in \(W_8\) as well. That identity is local at each
individual shared coordinate; with five shares its proof
and divisibility by the measured hull are the same.
Consequently in either situation the original residuals through
size eight have at most a one-dimensional projection to \(E\).

The only other option is \(V\) equal to the coordinate space on
exactly three shared axes. The geometric part of the actual
two-quiet-receiver obstruction in the four-share proof applies
word for word: both primitive tests have degree at most four,
the true raw \(D_0,\ldots,D_4\) vanish outside the three axes,
and each actual outside row's restriction into these three
axes annihilates \(R\) of rank at least two. The original
two-column primitive determinant therefore forbids two live
proper rows outside those axes. The live proper off row
already uses that one slot. Thus the other two shared
physical rows have zero *new individual* weight, while their
pooled masses from the scalar count are nonzero. The old
values at those two labels are not inferred to match the
actual zero-weight new stages.

## From true weighted pooling to the old shape

Take any original zero-baseline size-eight tree combination.
Its six true \(X^j\) padded moments, \(1\le j\le6\), vanish
by ordinary order fourteen. At \(X=0\) the pad vanishes;
at the physical old origin \(X=1\) the actual deviation
vanishes by the zero first old row. The resulting six
proper-label moment matrix is square; factoring the six
nonzero proper labels from its columns leaves an invertible
Vandermonde matrix. So the weighted value at each proper
label vanishes **separately**.

In particular, at every shared label \(i\), the actual
measured old value \(f_i\) and the actual new residual
\(Z_i\) satisfy
\[
                        m_i f_i + w_i Z_i=0 .
\]
Here \(m_i\ne0\) is the complete old-and-new pooled mass and
\(w_i\) the true new individual weight. This equality
does not divide by \(w_i\) or eliminate either physical row.
In the first rank case the five shared old values are a
diagonal linear image \((-w_i/m_i)Z_i\) of an at-most-one
dimensional residual space. In the three-axis case, on
the three axes the residual is actually zero, and on the
other two coordinates the individual new weights are zero;
then the entire old trace is zero. If the old emitter's
true sixth print is nonzero, that last case is impossible.
Its proper label is among these five since both endpoints
are excluded from it by the topology. The former case gives
the same single nonzero multiplier on all genuine size-eight
profiles, normalized at the emitter. The full-support old
veto now applies with its original hypotheses.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
