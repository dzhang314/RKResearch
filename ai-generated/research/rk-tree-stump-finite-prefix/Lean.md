# Lean certification of the finite-prefix lower bounds

[FinitePrefix.lean](../../lean/RKCert/ReviewedNative/FinitePrefix.lean)
certifies the nonzero-abscissa lower bound, the unrestricted stage lower
bound, and the ERK stage lower bound for the [rank-two short
series](README.md). The argument avoids even a Vandermonde determinant.

More generally, over an integral domain, consider moments
\(m_j=\sum_i b_i x_i^j\). Suppose the nonzero nodes supporting the
weights lie in a set of \(r\) nonzero elements and \(d>0\).
If \(m_{d+1},\ldots,m_{d+r}\) vanish, then \(m_d=0\).

To prove this, remove a node \(a\) by replacing each weight \(b_i\)
by \((x_i-a)b_i\). The moments of the new weights are
\(m_{j+1}-am_j\). Induct on \(r\). All \(r-1\) successor moments
of the new weights vanish, so its moment of degree \(d\) vanishes
as well. Thus \(-am_d=0\), and \(a\ne0\) gives the claim.

The RK application sets \(d=1\), \(m_1=1\), and \(m_2=\cdots=m_{p-1}=0\).
The nonzero abscissae must number at least \(p-1\), and the zero
abscissa of the first explicit stage increases the ERK lower bound to
\(p\). This implies that even a complete known rank-two pairing can
lead to arbitrarily large minimum stage budgets for finite prefixes.

The abstract integral-domain moment lemma is
`moment_zero_of_successors`, and its cardinality consequence is
`cardinal_nonzero_nodes_ge`. The RK corollaries are stated over fields and
are audited by [AuditTreeStumpMinimal.lean](../../lean/AuditTreeStumpMinimal.lean).
The upper constructions and strict SDIRK lower bound in the original
packet remain written proofs with exact arithmetic replay, not yet
Lean-certified.
