# Native exact ordinary root geometry for the real DIRK11 contact

Run generate.py to recover the six endpoint sign certificates for
the Jacobi pencil. The narrow brackets j,k,l have disjoint position
relative to the physical site X=1 and the projected a solution.
The integer-grid output is checked directly by Lean.

DIRK11RealOrdinaryNodes uses the intermediate value theorem and
the existing literal Jacobi/synthetic quotient identity to put the
three roots on the actual S cubic. This removes the four-sample
existence premise from the exact second-surplus marker and binds
the same pure nodes to the degree-ten Jacobi quadrature. The two
physical stages at a are not identified by this result.

Checked on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
and Mathlib 4.36.0 (fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Build DIRK11RealOrdinaryBounds then DIRK11RealOrdinaryNodes after
the compact square packet.
