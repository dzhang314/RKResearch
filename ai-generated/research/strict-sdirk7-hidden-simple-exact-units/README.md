# Exact double-pure head certificates for rear Z and terminal ghost G

This packet checks two exact polynomial Bézout identities over
characteristic zero. The original cubic-pure head expansion is in
strict-sdirk7-eight-real-hidden-head; the checked native literal
chronology and specialization are in strict-sdirk7-native-hidden-simple.

Use \(\alpha=4u\), \(A=\alpha^2-8\alpha-8\), \(C=-6\alpha^2+42\alpha+48\),
\(D=3\alpha^2-18\alpha-24\) and \(\beta=Aa\), where \(a\) is the actual
normalized fourth clock. Check polynomial identities in the free monic
tower
\[
 \alpha^3-12\alpha^2+12\alpha+32=0,\qquad
 \beta^2+C\beta+AD=0,\qquad
 v^3-4v^2-v+2=0\quad\text{(rear G only)}.
\]
Its integral basis is \(1,\alpha,\alpha^2,\beta,\alpha\beta,\alpha^2\beta\),
and those multiplied by \(v,v^2\) when needed. Each proposed
characteristic-zero solution induces evaluation; there is no assumption
that the tower is a field or that actual unknowns reduce modulo a prime.

With the true front A bank and the actual rear Z/G bank, the pair is the
degree-six \(Q\) crossing equation and
\(C_1=A z L-\beta T\). Both polynomials have degree six in \(z\).
The integer coefficients match the Lean tapes scaled by
\(5040\cdot36\cdot128\cdot2\) and \(5040\cdot6\cdot128\cdot2\)
respectively. A checked exact identity \(UQ+VC_1=n\) with the
scales included and nonzero integer \(n\) kills each chart. No
division by \(A\), by \(T\), or by an output weight is used.

## Replay

With Python 3 and SymPy, from this directory:
`python3 -B hidden-simple-units.py .. hidden-simple-units.json`.
Optionally add `--emit /tmp/SDIRKSevenHiddenSimpleData.lean` and
compare its output with the native source. The checker does not perform
an extended gcd in verification mode; it evaluates the full
coefficient identities on a 6-coordinate (Z) / 18-coordinate (G)
rational basis. `--generate` regenerates the exact cofactor arrays
separately. The output weights and actual clocks of a method never
enter this computation. Rear A is not handled here.

