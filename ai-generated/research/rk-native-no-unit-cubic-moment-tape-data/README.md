# Integral quartic and six homogenized cubic moment coefficient lists

This definitions-only layer gives integer coefficient vectors for the rescaled monic quartic and six actual-moment candidates, and the portable expressions for the two Hankel reductions. It also records candidate exact reduced coefficient vectors. The separate arithmetic and semantic proof modules must still verify those reductions and their interpretation, so this layer alone states no no-unit obstruction.

The source and fresh import passed Lean 4.36.0 (2.236 s and 0.704 s). All named definitions in the fresh audit use no axioms. Run the included Python generator with --data-only --check from this directory to reproduce the source bytes using exact SymPy arithmetic.
