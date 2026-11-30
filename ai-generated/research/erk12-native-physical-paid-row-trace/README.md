# Exact original scalar row trace on a retained paid slice

A physical paid retraction preserves the original \(b\)-row
because it preserves its original coordinate products.
It preserves every \(h\)-moment because it preserves the full
signed \(h\)-pool at each true numerical clock. The \(h\)-row
is the degree-zero case, including the actual endpoint.

Whenever an original row functional is preserved, its literal
restricted row reads each transported linear word identically
to the same row on the original advance and the original
diagonal. Finite word composition, arbitrary powers of the
advance, and one inserted independently supplied clock are
bound explicitly. The latter does not use slice row sums or
assume ordinary rooted order for the shortened system.

## Replay

Direct public imports: `ERK12PhysicalPaidSlice` and
`RKCert.ReviewedNative.ERK11CausalTapFiltration`. With pinned
predecessors on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12PhysicalPaidRowTrace.olean ERK12PhysicalPaidRowTrace.lean

Verified without diagnostics in 1.932 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The three
public endpoints use only standard axioms, with the pure word
identity using just `propext` and `Quot.sound`.
