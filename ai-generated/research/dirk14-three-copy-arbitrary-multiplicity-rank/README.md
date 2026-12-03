# Arbitrary new-clock multiplicities in the restored three-copy rank theorem

Use the full hypotheses of the real
[restored degree-five three-copy grade-eight theorem](../dirk14-three-copy-actual-grade-eight-rank/README.md):
the true three old evaluation/primitive copies, their disjoint
weighted clocks \(1,a,b\), \(B=(X-1)(X-a)(X-b)\), the old
size-seven residual space \(U=BP_3\), and the literal
\(N\sigma=B^2\) restore. Require that every physical new clock
is off the three old copies, but allow **arbitrary
multiplicities, origins and individual weights** among the new
clocks.

Under ordinary order fourteen there are at least twelve
physical new stages. At exactly twelve, the **original**
ranks are \(8,9,10,11,12\) in cumulative grades eight through
twelve and the true \(D_0=D_1=0,\ D_2\ne0\).
If a numerical pool of \(D_2\) is nonzero, the associated true
degree-three diffuse flag and its preanchor independence are
also recovered below. This strengthens the
[former at-most-one-pair rank theorem](../dirk14-three-copy-forced-rank-four-flags/README.md)
within the exact same old-bank setting; it does not exclude a
twelve-new completion, pool-zero higher vertical ranks, or
arbitrary other width-twenty DIRK14 tableaux.

## No proper rank stall through grade eleven

Write \(Z_m\) for the cumulative space of physical new
residuals of the true rooted inputs up to size \(m\).
The original grade-eight theorem gives \(\dim Z_8=8\)
without any multiplicity assumption. Ordinary tree padding
and extension give \(XZ_m,NZ_m\subset Z_{m+1}\), and
\(B\in U\subset Z_m\). In forward ordering \(N\) is the
literal lower triangular new block. If \(Z=Z_m=Z_{m+1}\)
for \(8\le m\le11\), then \(Z\) is invariant under both \(X\)
and \(N\). Because \(B\ne0\) at every new clock, a polynomial
in \(X\) interpolating \(1/B\) on the distinct numerical
labels sends \(B\) to \(\mathbf1\). Thus \(\mathbf1\in Z\).

Take the physical coordinate functionals restricted to \(Z\)
in their **original forward order**, greedily retaining an
index exactly when its evaluation is independent of those just
retained. The selected indices \(i_1<\cdots<i_d\) form a basis
of the dual, \(d=\dim Z\). Let \(P\) be restriction to those
indices and \(E\colon\mathbb R^d\to Z\) its inverse. At every
physical coordinate \(j\), the functional lies in the span
of the retained functionals with \(i_h\le j\), because the
greedy scan had already seen it by then. Thus row \(j\) of
\(E\) uses only retained coordinates through \(j\), in the
very same physical ordering.

Let \(X'\) be the diagonal of the **retained** clocks; these
clocks need not be distinct. For \(z\in Z\), \(PXz=X'Pz\)
and \(Xz\in Z\), so \(XE=EX'\). Also \(E\mathbf1=\mathbf1\).
Set \(N'=PNE\). In a retained row \(i_h\), the product \(NE\)
only uses earlier physical donor rows of \(E\) and its own.
All those rows use retained indices at most \(i_h\). Hence
\(N'\) is lower triangular, and \(NE=EN'\) by invariance.
This construction is equivalent to the causal section of
the [rightmost-pivot scalar compression](../dirk14-causal-linear-scalar-compression/README.md),
but does not require any clock nonzero: the first three
projected primitive tests will handle a retained origin.

Put \(w'=E^\top w\). Since \(E\) commutes with scalar
polynomials and preserves constants, all scalar sums agree:
\(w^\top f(X)\mathbf1=(w')^\top f(X')\mathbf1\).
For the actual weighted reverse primitive defects
\[
                     D_j=N^\top(X^jw)-J(X^j)w ,
\]
transposition of \(NE=EN'\) gives
\[
              E^\top D_j=(N')^\top((X')^j w')-J((X')^j)w'.
\]
Here \(J(X^j)\) denotes the diagonal polynomial
\(X^{j+1}/(j+1)\); no coordinate weight division is used.
The original rooted order tests require
\(D_j\perp Z_{13-j}\) for \(j=0,1,2\), and \(m\le11\);
hence these three projected defects are zero. In particular
a matrix quotient in this argument has not been used to
transport products or rooted tableaux.

Use the true scalar rules \(B^2,XB^2\). The weighted old
copies contribute zero to both, so the reduced scalar sums
are the strictly positive integrals of these polynomials
on \([0,1]\). They force at least one live reduced weight
and at least one live proper reduced weight, without requiring
that any retained scalar weight be positive. Read the reduced
transpose in reverse chronology. At the first live entry,
the first two zero scalar defects force its self to equal
its clock and force the clock to be zero. At the first live
proper entry with clock \(x\ne0\), every previous live entry
has clock zero. The true degree-one equation fixes the self
to \(x/2\); its projected degree-two defect is then
\(w'x^3/6\ne0\). This contradicts the third zero defect.
The argument remains valid when the retained clocks repeat.

## Ranks and true diffuse consequence

The same first-live contradiction applies if \(Z_m\) is
full already at \(m\le11\), since then the three actual
defects are zero on the original physical coordinates.
Thus \(\dim Z_{11}\ge11\) by strict growth from grade eight,
and \(Z_{11}\) is not full. This requires at least twelve
new stages. For exactly twelve, the four strict increases
give the stated ranks and \(Z_{12}\) full. Original order
therefore implies \(D_0=D_1=0\), while the first live proper
argument gives \(G=D_2\ne0\) on the actual stages.

Moreover \(G\) kills the true bush band \(BP_7\). If some
numerical pool of \(G\) is nonzero, Vandermonde moments
force at least nine different numerical clocks with such
nonzero pools, including a possible repeated origin.
As in the original rank theorem, true clock padding and
the exact grades then give
\[
              W_8=GP_3,\quad W_9=GP_2,\quad
              W_{10}=GP_1,\quad W_{11}=\mathbb R G ,
                   \qquad W_m=Z_m^\perp.
\]
These are physical vectors, not pooled profiles. In
particular the original actions of \(D_3,D_4,D_5\) and
\(MG,M(XG),M(X^2G)\) take the same true graded forms.

The [grade-eight positive-integral test](../dirk14-three-copy-actual-grade-eight-rank/README.md)
also proves that \(wP_6\) and \(W_8\) give eleven independent
columns on the preanchor first eleven reverse positions,
without imposing any multiplicity restriction. In the diffuse
case, each numerical label on those positions therefore
has at most **two physical occurrences**: all its feature
rows lie in the two-dimensional read model generated by
its actual \(w_i,G_i\), and two such rows must be independent.
A third occurrence at the final reverse row is not excluded
by this count. If all \(G\) pools are zero, the cyclic
identification above is not used; only the original grades,
\(D_0=D_1=0,\ D_2\ne0\), and the preanchor independence with
the actual \(W_8\) remain asserted.

## Exact replay

The executable pins the actual original grade proofs and the
older scalar-only compression. It also checks a rational
non-constant-fibre invariant fixture: chronological pivot
selection keeps equal clocks, a reconstructed row uses a
genuinely signed combination, and a nonzero physical skew
term vanishes only on the invariant space. It verifies the
scalar and primitive transports without claiming rooted
transport. The general real proof is the argument above.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
