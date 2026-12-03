# Complete disjoint exclusion for the fixed five-measured thirteen-old fold

For the
[fixed exact asymmetric thirteen-old bank](../dirk14-degree-eight-five-measured-supported-old/README.md),
retain its degree-eight decoder and its literal
arbitrary-input fold into seven physical new rows.
Assume the genuine rooted order-fourteen conditions
and that all new numerical labels are off the five
old measured labels. Then there is no completion.
This includes all signed, individually zero, and
pooled-zero new weights. We do not say that seven
new stages must be distinct or can be deleted, and
we do not exclude actual measured old/new overlaps,
other old banks, or other twenty-stage architectures.
Coincidence with an *unmeasured* old clock is not an
overlap in this statement.

The exact old check fixes both the signed hull and
the original \(BP_3\subset Z_9\) ingress. We use the
[actual degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md)
with its five-measured budget as in the
[single-repeat proof](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md):
\(BP_j\subset Z_{j+6}\) for \(j\ge3\),
\(D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}\)
for \(0\le j\le4\), and the two true graded
\(X,M\) shifts. Here \(M=N^\top\) is physically
lower triangular in the reverse chronology and
\(W_j=Z_j^\perp\).

## Complete numerical multiplicity table

| Number of new labels | Multiplicities of the seven literal rows | Proof |
| --- | --- | --- |
| \(7\) | \(1+1+1+1+1+1+1\) | Distinct case below |
| \(6\) | \(2+1+1+1+1+1\) | [No origin](../dirk14-degree-eight-five-measured-no-origin-single-repeat-cap/README.md) or [singleton or repeated origin](../dirk14-degree-eight-five-measured-single-repeat-origin-cap/README.md) |
| \(5\) | \(3+1+1+1+1\) | [One proper or origin triple](../dirk14-degree-eight-five-measured-disjoint-triple-cap/README.md) |
| \(5\) | \(2+2+1+1+1\) | [One proper plus one origin pair](../dirk14-degree-eight-five-measured-disjoint-proper-origin-pairs-cap/README.md), or [two proper pairs](../dirk14-degree-eight-five-measured-two-proper-repeat-chronology/README.md) and their [fixed old scalar exclusion](../dirk14-degree-eight-five-measured-two-repeat-scalar-resultant/README.md) |
| \(1\) to \(4\) | Every partition with that many parts | Small hull case below |

For a separated proper repeat, any use of its live
first physical copy uses the original \(D_1,D_2\)
argument: if it were dead before the first live
proper row at its return, both of its own defect
entries would vanish with only earlier zero clock
or dead donors. Their zero numerical pools make
the return entries vanish as well, contrary to
the actual first live proper difference. The
argument is the same with or without a singleton
origin. A numeric singleton origin in the
two-proper-pair case need not be assumed live:
the original chronology excludes it dead or absent,
and the remaining forced \(r=2s,y=4s\) is killed by
the two degree-six minors and their exact guarded
Sylvester determinant on this fixed old hull.

## Seven distinct labels

\(BP_7,BP_6\) interpolate onto the seven numerical
off labels. Hence \(D_0=D_1=0\) on the physical
rows. If the first live row is proper, \(D_0=0\)
forces self \(X_i\), whereas \(D_1=0\) forces self
\(X_i/2\), impossible. Thus the first live row
is an origin. The positive integral of \(XB^2\)
then gives a later live proper row, at the first
of which the actual \(D_2-XD_1=w_iX_i^3/6\ne0\).
But \(D_2\) annihilates \(BP_5\), so any such
nonzero vector must be a full cofactor on seven
distinct off labels. The \(D_2\) entry at the
first live origin is zero by literal causality,
a contradiction.

## At most four distinct labels

Let \(P\) be the monic distinct numerical new hull.
The original \(BP_3\) onto the at most four new
labels makes \(W_9\) vertical, meaning each member
has zero numerical pools. Thus all actual \(D_j\)
for \(j\le4\) are vertical. The weighted input of
\(P\) vanishes on the full original physical block,
hence \(M(wP(X))=0\) and the pooled combination of
these defects gives \(m_x JP(x)=0\) at every
numerical label with signed mass \(m_x\). The
nonzero primitive \(JP\) has degree at most five,
vanishes at zero, and has a double root at each
live proper numerical label, because \(P\) also
vanishes there. With no numerical origin there
are at most two live proper new labels. If an
origin is present, it is already a double root of
\(JP\), so there is at most one live proper numerical
label and possibly one live origin.
In either case there are at most seven global
live scalar sites, with the old endpoint \(X=1\)
included if seven are live. Use the positive
squared hull for at most six sites, or \(1-X\)
times the other six sites' squared hull for
seven. Each has degree at most thirteen and
zero weighted value, a contradiction.

The replay verifies the numerical partition and possible
zero-label census and byte-pins and reruns the nine
exact predecessor checks. The arguments above and their
linked signed causal proofs give the theorem, rather
than a floating-point search over candidate labels.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
