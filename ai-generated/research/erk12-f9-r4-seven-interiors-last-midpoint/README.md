# A terminal midpoint does not escape the F9/R4 mixed-root obstruction

Use exactly the seven-distinct-live-nonendpoint hypotheses and
truthful four-row decoder of the
[mixed-root result](../erk12-f9-r4-seven-interiors-mixed-veto/README.md).
This addendum takes the last nonendpoint chronological scalar clock
to be the midpoint \(m=1/2\). It makes no claim for repeated or dead
scalar sites, a loss of quadratic frame rank, or general width 20.

Let \(w\) be the penultimate nonendpoint clock. It is distinct from
\(0,m,1\), and its scalar mass is nonzero. For each genuine
\(h\in U_6\), the actual chronological column
\(C_{h,w}=\sum_{i>w}\lambda_i h(1-y_i)\Gamma_{iw}\)
is zero. The only possible later nonendpoint receiver is the midpoint,
where \(h(1-m)=0\). If a scalar endpoint occurs later in raw
chronology, it is not a new \(U_6\) receiver: the actual forward defect
has \(h(0)=h(1)=0\). In particular, the literal folded scalar endpoints
do not supply a missing column entry. This argument does not take the
midpoint mass to be zero or assume its incoming row is empty.

Suppose a nonzero \(h\in U_6\) had \(\eta_h=0\) and its \(C_h\)
in the weighted \(U_4\) span. The same five genuine moments and
positive Gram argument of the mixed-root proof would force
\(C_h=\lambda F_h\) at every nonendpoint site, where
\(F_h(Y)=I_{1-Y}h\). Since \(U_4\) vanishes at the midpoint,
\(F_h(m)=0\), so \(F_h\) is a nonzero multiple of
\(J^2(2Y-1)^2/3,\ J=Y(1-Y)\). The literal zero
\(C_{h,w}=0\) would force \(F_h(w)=0\), impossible under the
three stated guards on \(w\). This replaces the previous
last-nonmidpoint boundary contradiction exactly.

The remaining rank argument uses no chronology at the midpoint.
If some \(\eta_h\ne0\), a nonzero combination with \(\eta_h=0\)
and the mixed rooted condition force \(C_h\) to belong to weighted
\(U_4\), which was just ruled out. If both \(\eta_h=0\), the
one-dimensional defect-line argument of that proof forces a first
midpoint, which cannot also be last among seven distinct coordinates.
Thus a terminal midpoint fails too.

With the separate
[first-midpoint finite audit](../erk12-f9-r4-nine-first-midpoint-zero-adjoints/README.md),
this completes the rank-three truthful-old-bank exclusion for the
literal degree-eleven nine-scalar, two-endpoint F9/R4 layout. No
ordinary order-twelve stage bound is inferred outside those premises.

Run python3 -B verify.py and sha256sum -c MANIFEST.sha256.
The symbolic replay checks the exact midpoint-zero primitive line and
the polynomial factor of its impossible penultimate value.
