# The opposite signed pair's amplitude is an all-tree gauge through order fourteen

This applies to the actual separated proper pair in the
[restored seven-old chart](../dirk14-seven-old-separated-zero-pair-order-ten/README.md).
The early active copy \(e\) and literal last stage \(f\)
share a proper clock. Assign their output weights
\(+\rho,-\rho\) for any nonzero real \(\rho\), keeping the
same raw charge vector and all other weights and clocks.
The two raw zero helpers are not scaled. Neither the
output weights nor the rows are pooled.

The following argument applies to **every original rooted
tree of size at most fourteen**, whether or not the residual
high tableau conditions hold. In particular this amplitude
cannot repair a failed rooted order-fourteen condition in
the restored chart, even if one is allowed to choose new
charges while varying amplitude: each charge choice has
the same outputs at amplitude 1.

## Physical row and profile identities

Every row before \(f\) is independent of \(\rho\).
The first active pair row \(e\) does not occur as an endpoint
of a charge; \(f\) occurs only as the later endpoint.
The raw base has the exact co-site relation
\[
          N^{(0)}_f-N^{(0)}_e=\xi(e_f-e_e),\qquad \xi=1-c_e .
\]
The old-donor correction cancels in that difference
because the two evaluation clocks agree. On the actual
unconjugated original matrix, there is therefore a fixed
row \(L\) supported before \(f\), with
\[
       A_f(\rho)-A_e=\xi(e_f-e_e)+\rho^{-1}L .
\]
The diagonal \(A_{ff}=\xi\) is unchanged. The last-row
charge directions \(L\) kill every true stage profile
\(\Phi_u\) of size at most six. Indeed the old decoder is
pure through size five, and the size-six differences from
the pure monomial are in the three exact restore directions.
The new stage profiles through six are their pure monomials,
including both helper entries. The raw charge row
annihilates the restores, and its old-donor part subtracts
the decoded evaluation. These facts hold for every
charge vector by linearity of the restores and induction
on the low trees. The executable check verifies the
actual old profiles, the exact base relation and all
nine causal last-row charge directions.

## Complete rooted induction

For clarity the general threshold is \(2r+2\) if
\(L\Phi_u=0\) through \(r\). All \(\Phi_{u,i}\) before
\(f\) are independent of \(\rho\) by lower triangularity.
The leaf starts with equal endpoint profiles. If \(|u|\le r\),
the row identity and induction give
\((A\Phi_u)_f=(A\Phi_u)_e\), and hence the endpoint
stage profiles agree through size \(r+1\).

For arbitrary \(|t|\le2r+2\), at most one root child
can have size exceeding \(r\), since otherwise the
total size is at least \(2(r+1)+1\). All other child
primitives coincide at the two rows. For the possible
exceptional child \(u\), the row relation gives the
difference of primitives
\[
          \xi(\Phi_{u,f}-\Phi_{u,e})+\rho^{-1}L\Phi_u .
\]
The first term is \(\rho^{-1}\) times something fixed by
induction. The second is also \(\rho^{-1}\) times something
fixed since \(L\) is supported strictly before \(f\).
Multiplying by the other equal child primitives proves
\(\Phi_{t,f}-\Phi_{t,e}=\rho^{-1}Q_t\) with \(Q_t\)
independent of \(\rho\). Thus the actual pair contribution
\(\rho\Phi_{t,e}-\rho\Phi_{t,f}=-Q_t\) is independent
of \(\rho\). All other weighted contributions are already
fixed. Taking \(r=6\) proves the claim for all rooted
outputs through fourteen, not just selected mixed moments.

This general threshold is sharp in the restored chart, not
an assertion about higher-order witnesses. The exact replay
finds a legal terminal charge and seven-node child for which
\(q=L\Phi_u\ne0\). On the genuine size-fifteen tree with two
copies of this child the output changes by
\(q^2(1-1/\rho)\) from amplitude 1. It checks this directly
at \(\rho=-2\) using the literal matrices and weights.

## Replay

Only executable predecessor: the separated-pair order-ten
packet (patch SHA-256
7ebae000598100d9207aa3af031981f0e694c071dff9953ab325c4f581a1977b).
Requires Python 3, FLINT and SymPy.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
