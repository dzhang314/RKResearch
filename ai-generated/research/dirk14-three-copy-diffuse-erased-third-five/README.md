# A real distinct-clock three-copy fold with one genuine erased early donor

This is a rational **partial** real DIRK14 construction in the
eight-old, twelve-new three-copy fold. The eight-old literal forward
bank, degree-thirteen scalar rule, and **five reverse transpose rows**
are certified. The erased new row has nonzero actual quadratic
response and is used by the next row. The remaining seven transpose
rows, a literal restored full tableau, and ordinary order fourteen
are **not** asserted. No stage bound changes.

## Exact old bank and scalar rule

Use the
[eight-row degree-five decoder](../dirk13-two-free-copy-eight-bank/README.md)
at actual forward copy clocks \(0,1/3,2/3\). Its three weighted
copies in the reflected coordinate \(X=1-c\) are \(1,2/3,1/3\);
all other old rows have zero output weight. The replay reconstructs
the literal rational \(A,D\) from the byte-pinned coefficient file,
checks the two actual decoder identities at each of the three
copies, and independently enumerates all 85 old rooted profiles
through size seven. The size-six residual line is nonzero and is
\(\sigma=-2BB'\) in reflected coordinates, and the true
size-seven residual space is \(U=BP_3\), where
\(B(X)=(X-1)(X-2/3)(X-1/3)\).

In reverse chronology the twelve proposed distinct new labels are
\[
 0,\ \frac1{10},\ \frac3{20},\ \frac1{20},\ \frac3{22},
 \ \frac1{17},\frac2{17},\ldots,\frac7{17}.
\]
Only the third proper label \(1/20\) is erased: its **actual**
output weight is zero, and it remains a physical new coordinate.
Take the integral of each Lagrange cardinal on the fourteen
remaining distinct numerical sites including the three old
copies. This gives a signed rule exact through degree thirteen;
the replay checks every mass is individually nonzero on those
fourteen sites and that the degree-fourteen moment fails strictly
by an exact rational difference. This is not quadrature after
deleting a stage from a full tableau.

## Genuine raw transpose rows

Normalize by \(s=1/10\), so \(Y=X/s\). The first five
new reverse labels are \(0,1,r,u,v\) with
\[
      r=\frac32,\qquad u=\frac12,\qquad v=\frac{15}{11}.
\]
Let \(w\) be the new scalar weight vector, and let \(G\) be the
normalized raw quadratic mode (\(s^{-3}D_2\) for a completed
fold). Put \(L=\prod_{X_i\ne0}(X-X_i)\) over the eleven
distinct proper new labels. At \(0\) set \(G=0\); at each
proper label set \(G_i=\lambda(X_i)/(B(X_i)L'(X_i))\).
The quadratic \(\lambda\) is fixed by the three required
normalized heights \(g_i=G_i/w_i\) at the live \(1,r,v\):
\[
                g_1=\frac16,\qquad
                g_r=\frac9{128},\qquad
                g_v=\frac{225}{2662}.
\]
It has exact degree two and all eleven proper \(G\) coordinates
are live. Hence \(G\perp BP_7\) by the leading-cardinal
identity and exact scalar moments; the replay checks this on
all eight basis monomials. In particular \(G_u\ne0\) even
though \(w_u=0\).

The computed normalized reverse transpose \(M/s\) is causal
on these five physical rows. It has the original low laws
\[
 \begin{split}
 \frac{M}{s}(wf)&=wJf+G\mathcal S(f)(Y)\qquad(f\in P_5),\\
 \frac{M}{s}(Y^jG)&=G m_j(Y)\qquad(j=0,1,2),\\
 \mathcal S(f)&=[Y^2]f+d_3[Y^3]f+d_4[Y^4]f+d_5[Y^5]f ,
 \end{split}
\]
where \(d_3,m_0\in P_1\), \(d_4,m_1\in P_2\),
\(d_5,m_2\in P_3\), and \(J\) integrates from zero.
These are the actual
[forced rank-four read budgets](../dirk14-three-copy-forced-rank-four-flags/README.md).
The identity is checked on the five literal rows for the six
scalar powers and the three distinct marked input vectors.
Neither the receiver nor donor at \(u\) is deweighted.

In detail, \(1\) is the first true trapezoid. The scalar \(Y,Y^2\)
reads at \(r\) set its two proper taps and its \(g_r\); these and
the previous row fix the true affine \(d_3,m_0\). At \(u\),
scale the three scalar taps by \(w_j/G_u\) to get
\(1/r,-1/(r-1),1/[r(r-1)]\) on \(0,1,r\).
This is the original zero-weight scalar solve, with its \(G\)
self fixed separately by the actual \(G\)-read. It gives a
nonzero raw row. The proper \(v\)-row solves the scalar
powers \(0,1,2,3\) on the four live numerical labels, then
uses its one genuine tap to the erased \(u\) for \(G\).
Both the true \(Y^4\) and \(YG\) reads are checked after
this solve. The remaining two ratios are fitted using these
four proper positions, without changing any earlier row.
The actual tap into \(u\) from \(v\) is strictly nonzero.

The two extra original high outputs at these five rows,
\(s^{-1}M(wY^6)-wY^7/7\) and \(s^{-1}M(Y^3G)\),
have exact interpolated targets in \(U^\perp\): interpolate their
numerators on the four actual proper positions over the same
proper cardinal denominator, with zero at the origin.
These are **targets** for the missing rows, not verification of
their action on the suffix. The actual proposed preanchor
feature matrix \([wP_6,GP_3]\) on the first eleven slots
has rank eleven independently checked, and the last restore
pivot \(\sigma(X_{\rm last})\) is nonzero. A pivot alone
does not prove a full restore without the missing rows.

## Exact replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
