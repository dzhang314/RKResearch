# A U-independent two-column obstruction at the fixed ninth

This is a separate **test-space independent** refinement of
the [fixed restored-ninth
cap](../dirk14-raw-helper-flat-r-fixed-ninth-cap/README.md).
Keep exactly the same actual eight and fixed scalar clocks,
signed shares and moved old weighted sites; do not fix the
specific restored four-dimensional test band used in that
cap. Even an arbitrary four-dimensional
\(U\subset B_2P_4\) cannot make any ninth succeed.
This does not exclude changing the true first-eight rows,
the two weighted old sites, the last anchor or scalar rule,
or the read frame. A new old bank that changes only this
test band cannot repair the fixed data.

For a proposed actual ninth receiver, three distinct
scalar receivers remain, namely the other two fillers and
the forced last reverse anchor. Let \(\chi\) be their
monic cubic hull and \(B_2=(X-1)(X-(1-s))\) the actual
two-old weighted hull. The degree-six space
\(B_2P_4\) has dimension five. Its subspace of
polynomials vanishing at all three future receivers
is exactly the two-dimensional
\[
                  B_2\chi P_1 ;
\]
the future sites are disjoint from both old roots.
Thus any four-dimensional restored \(U\) in that
ambient space intersects \(B_2\chi P_1\) nontrivially.

On each of the three possible ninths the true
\(P_5+g+(Y-w)h\) square and the actual first raw
helper tap fix its genuine physical outputs, as
in the fixed ninth proof. Form the original covectors
\(D_6\) and \(\mathcal M(Y^2H)\) on the nine known
physical rows. These are two independent \(W_7\)
requirements from actual ordinary order fourteen
and the restored scalar test band, by the original
size-seven primitive and the genuine clock/incoming
transfers. Every later contribution is **literally**
zero on the two chosen old test polynomials:
both \(B_2\chi, XB_2\chi\) vanish at all remaining
physical sites. An order-fourteen completion would
require a nonzero common kernel vector of the
two by two matrix of the true earlier covector
pairings with those two polynomials.

The replay rebuilds each true ninth and computes
the matrices directly, without using any of the
earlier numerical \(U\)-specific \(W_7\) targets.
Their strict determinant intervals in increasing
candidate \(X\) order are
\[
 (5.800,5.802)10^{-15},\qquad
 (1.720,1.724)10^{-13},\qquad
 (-1.739,-1.736)10^{-12}.
\]
So the two columns are independent in every case,
contrary to the nontrivial intersection for any
four-dimensional restored \(U\).
The two actual \(r\) rows, two trap rows and
genuine weight-zero helper were never deleted or
identified in computing these pairings.

Requires Python 3, SymPy and python-flint. The
immutable earlier fixture is read through its
manifest-pinned source and predecessor checks.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
