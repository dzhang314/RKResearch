# Pure anchored derivative families on five fixed values

Interface for deg<=4 lifts U_P with node reads x^2 U_P(x)=(x-a) z(x)P(x), and derivative reads (X^2 U_P)'(x)=z(x)Q_P(x) with deg Q_P within the same input bound. The verified monic quintic clock step gives the exact rank-one commutator on the named five nonzero nodes. No feature support bound or forward tableau ingress is asserted here.

Endpoint: `anchored_family_clock_commutator`. Main import `ERK12NativeFiveGridLiftStep`. Direct replay 2.038 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeAnchoredDerivativeFamily.olean" ERK12NativeAnchoredDerivativeFamily.lean

Only propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
