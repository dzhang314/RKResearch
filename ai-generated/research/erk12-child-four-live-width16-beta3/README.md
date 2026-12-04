# A real 16-stage fourth-child-defect inlet

The preceding rational 12-stage inlet admits a strict four-row extension with
the following exact weighted order identities:

| physical rows | beta index | maximum tree order | checked tree profiles |
|---:|---:|---:|---:|
| 13 | 6 | 6 | 37 |
| 14 | 5 | 7 | 85 |
| 15 | 4 | 8 | 200 |
| 16 | 3 | 9 | 486 |

These are weighted identities on one tableau and its prefixes, not ordinary
Runge--Kutta order claims. In particular, this does not produce a 19-stage
order-12 tableau.

## Transfer and the remaining condition

Write \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\) for the normalized Butcher weight
vector, and let \(\ell_m(X^k)=k!/(k+m+1)!\). A row vector of weights satisfies
the beta-\(m\) identities through order \(d\) if \(qF_t=\ell_m(X^{|t|-1})\)
for every \(t\) with \(|t|\le d\). The normalization is useful only for
the construction; the verifier also checks every unscaled identity.

On the existing 12 rows take the known beta-5, beta-4 and beta-3 rows
(through orders 6, 7 and 8, respectively). The proposed beta-6 and beta-7
rows through order 5 are obtained by exact linear solves on the eligible
physical positions \(1,6,7,8,9,10,11,12\). The beta-7 weights may be changed
by a nonzero row in the kernel of those order-5 equations. The selected
direction changes the mass at the singleton clock of physical row 6, not
merely the mass distribution between duplicate clocks.

Suppose \(r\) and \(s\) satisfy beta-\(m\) and beta-\((m+1)\), respectively,
through order \(d\), and all existing supported clocks differ from the
new clock \(x\). On the old prefix take
\[
q_i=\frac{(1-x)r_i-(m+1)s_i}{c_i-x}.
\]
Choose the new mass \(\mu\) to give the zeroth moment. If \(\mu\ne0\),
choose the new strictly lower row to make the full identity \(qA=s\)
hold (the right side has zero new coordinate). The identity
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\) gives scalar moments through
degree \(d\), and \(qA=s\) gives the unary-root conditions through order
\(d+1\). Together they give the prescribed new clock \(x\).

All supported stages are exact through child order 3. For a child of
order 4 the deviation \(D_i\) of the normalized primitive from \(c_i^4\)
is the same for each of the four such trees. To see preservation under
the transfer, use \(qA=s\) on children of order up to 4 and the scalar
moments just obtained. They determine the new normalized child values
after subtracting the old ones: they equal \(x^j\) for \(j\le3\), and the
new deviation for \(j=4\) is \(-\sum_{i<\mathrm{new}}q_i D_i/\mu\).
The verifier checks these properties on the actual stage rows.

Through tree order 8 a nonunary root has at most one child of order at
least 4. The remaining children contribute a known scalar power, so its
condition reduces to a scalar moment or to that moment times a unary
root. Through order 9 the sole new type has two order-4 children; there
are ten unordered pairs. The row then evaluates \(X^8+2X^4D+D^2\);
the first two terms have the already required moments. Consequently
all ten remaining conditions at order 9 are just \(qD^2=0\).

## Exact real specialization

Append clocks \(9/10,9/20,7/10,29/25\), in this chronological order,
and use the kernel parameter \(\theta\) in the initial beta-7 row.
All four new masses are affine in \(\theta\). The common denominator of
the recursively updated deviations is a product of those masses.
Clearing it in \(qD^2\), and canceling a common factor, gives an exact
degree-four polynomial. Its signs oppose at
\(-5321/5000000\) and \(-10137/10000000\).
The sign of each mass is constant throughout that closed interval because
each is affine and its endpoint values have the same nonzero sign.
There is therefore a real root at which all row solves are valid.
The script tightens the interval and works in the corresponding rational
polynomial quotient, checking each denominator is invertible. It checks
both the original unscaled recursion and the normalized one on every
rooted tree in the table.

The construction does not use any ordinary order-12 upper bound and
makes no lower-bound or impossibility claim. The matter left open here is
whether the weighted order-9 endpoint can be extended to beta-2 through
order 10 on one further row.
