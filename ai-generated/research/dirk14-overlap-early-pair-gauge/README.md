# Swapping the first two ordinary rows is an exact rank-one gauge

This verifies a genuinely different physical causal
chronology of the
[scalar-attached ninth](../dirk14-eight-old-literal-copy-overlap-nine-scalar/README.md),
but it is **not** a new scalar shape or a way around
its fixed-tenth obstruction. It preserves the complete
degree budget of the original normalized reads.
No other early permutation, full tableau, or stage bound
is asserted.

## Raw transformation and all original reads

Start with the normalized causal reverse matrix \(A\),
true local vector \(g\) (one nonzero entry \(1/6\) at
\(Y=1\)), and true diffuse vector \(h=Ag-g/2\).
The initial four labels are \(0,1,r,u\),
and both \(r,u\) ordinary amplitudes are live.
Take the raw covector \(k\), supported on those four
physical columns, annihilating \(1,Y,Y^2\), with
\[
                          k_r=-A_{u,r}/h_u.
\]
The four distinct labels make this a one-dimensional
Vandermonde kernel; its \(r\)-component can scale to
the requested value. It is zero if the desired cut
is already zero. Write
\[
                       A_+=A+h k^\top,\qquad
                       \nu=1+k^\top g .
\]
At the frozen head,
\[
  A_{u,r}=16/45,\quad h_u=8/45,\quad
       k=(-1/4,\,3/2,\,-2,\,3/4),\quad \nu=5/4.
\]
In particular its true barred later-to-earlier tap
\(A_{u,r}+h_u k_r\) vanishes exactly.
After permuting \(r,u\) as two adjacent physical rows
and columns, \(A_+\) is causal: the only affected
forbidden tap was just removed; the \(r\)-row can now
use the \(u\)-column, and the first two rows, where
\(h=0\), were unchanged. All other nonzero new
entries are at previously allowed columns.

On the unpermuted label coordinates, the new actual
diffuse vector is \(h_+=A_+g-g/2=\nu h\).
The normalized scalar reads \(1,Y,Y^2\) are unchanged.
If the old higher scalar correction ratio at power
\(j=3,4,5,6\) was \(S_j\), its new ratio is
\[
                       (S_j+k^\top Y^j)/\nu .
\]
The fixed coefficients of \(g\) are unchanged.
For the actual marked \(Y^\ell h_+\) read the new
ratio is the old marked ratio plus
\(k^\top (Y^\ell h)\), for \(0\le\ell\le3\).
This follows by applying \(A+h k^\top\) to the
**actual rescaled** input, not to a frozen mark.
The ratios shift only by constants (and scalar
ratios additionally scale by \(1/\nu\)).
All degree budgets are therefore unchanged, also for
the three degree-five numerators over the same affine
\(U\). The replay applies the subsequent literal
permutation and independently encloses all 108
original transformed reads. At this head the new
cubic scalar coefficient is zero, since the shift
of \(k^\top Y^3\) is exactly \(3/4\).

## Why this distinct chronology is not a new escape

Rescaling every actual \(h_i\) by \(\nu\) rescales
the scalar Jacobi moments and \(P_s\) by \(1/\nu\).
It changes no scalar label, filler root or cardinal
weight (only the ordering of the two actual weights).
The required \(h\) at each pending proper label
rescales by the same \(\nu\), as its cofactor
amplitude formula has the inverse density
leading coefficient. Thus all scalar attachment
and old-copy/restore guards remain in place.

The inverse is the same rank-one rule subtracting
\(h_+ k^\top/\nu\) in the original coordinates,
with the inverse row permutation. On the transformed
prefix it exactly restores the early literal rows.
On every later row the four altered columns are
already available. This gives a reversible
correspondence also for any putative subsequent
causal completion of the fixed head, with the
corresponding shaped ratios and scalar-prescribed
amplitudes. Hence the
[all-four fixed tenth obstruction](../dirk14-eight-old-literal-copy-overlap-fixed-tenth-gates/README.md)
holds equally after this specific early swap.

The algebra also applies locally where \(h_u\) and
\(\nu\) remain strictly nonzero. This does not exclude
a moving head that changes a genuine shape parameter,
or a different kind of chronology change that is
not this gauge.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Uses the immutable joint-nine and chronological predecessor data.
