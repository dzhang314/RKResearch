# A real old Jacobi branch entirely beyond the reflected endpoint

This is an exact, live **old bank/geometry** result for the
[8+12 null-restore fold](../dirk14-eight-old-null-restore/README.md).
It does not supply a scalar attachment or a DIRK14 tableau.
The two nonendpoint old shape sites \(X_b,X_*\) need not
be interior. They can both lie strictly to the right of 1.

Let \(G_6\) be the monic shifted Jacobi for positive weight
\(X(1-X)\). By the
[exact primitive identity](../dirk14-null-restore-positive-jacobi-density/README.md),
the actual old orientation is
\[
 \frac{G_6(1-as)}{G_6(1-s)}
   =\frac{\lambda_a}{a\lambda_1}
   =\frac{a^4(2a^2-7a+7)}{7a^2-7a+2}
\]
on a live old foot. Take \(a>1\) and search \(s=-t<0\).
By the symmetry \(G_6(1-X)=G_6(X)\), if
\(0<g_1<\cdots<g_6<1\) are its six simple roots, then
\[
 \frac{G_6(1+at)}{G_6(1+t)}
   =\prod_{j=1}^6\frac{at+g_j}{t+g_j}.
\]
Each factor is strictly increasing in \(t>0\), with
positive derivative \((a-1)g_j/(t+g_j)^2\).
The product grows strictly from \(1\) to \(a^6\).
The exact lower comparison for the orientation target
has numerator
\((a-2)(a-1)(a+1)(2a-1)(a^2-a+1)\).
The upper comparison has numerator
\(7a^4(a-1)(a^3+1)\). Both use the strictly positive
denominator \(7a^2-7a+2\). Thus **for every \(a>2\)
there is a unique simple negative \(s\)**. For
\(1<a\le2\) there is none. At each such negative-scale
solution both individual old Jacobi feet are live,
because their arguments are outside the orthogonality
interval. No clock near a zero-foot interior Jacobi pair
is used in this statement.

For a genuine old bank take \(a=3\). The scale is
the exact unique negative root of
\(81G_6(s)-11G_6(3s)=0\), with rational bracket
\((-.080,-.079)\), and the upper root of the actual
moving old quadratic at \(t_{\rm old}=-1\) lies in
\((1.871,1.874)\). Evaluate its exact formulas and
the prior literal old copy, denominator, rank, and
200 old rooted enclosure checks on these very boxes.
The replay changes only the old quadratic's bracket
in the earlier audited old guard evaluator. Physical
clock rescaling by a nonzero negative \(s\) preserves
all the old evaluation and primitive laws, with their
ordinary homogeneous factors. In particular \(X_b\)
is about \(1.0792253\) and \(X_*\) about \(1.2376760\),
with the null restore at \(X_*\) and two weighted
old coordinates at \(1,X_b\). No ordinary DIRK order
assertion constrains all stage clocks to \([0,1]\).
The restore divisor is checked at the possible further
site \(X=1/2\); no scalar moment attachment is assumed.

Only the scalar old orientation is uniform in \(a>2\).
The existence of the actual old stage bank and its
nonzero rank guards are proved here for the displayed
\(a=3\) realization, not extrapolated from the monotonicity
argument. A live signed scalar/fold continuation remains
open on this external branch.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
