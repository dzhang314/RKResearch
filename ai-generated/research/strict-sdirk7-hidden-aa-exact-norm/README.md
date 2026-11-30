# Exact integer-norm replay for the hidden SDIRK7 A/A line

This is an independent, exact arithmetic replay for the standard-order
native endpoint in strict-sdirk7-native-hidden-aa. It neither assumes a
real interval nor reduces unknown characteristic-zero tableau entries
modulo a prime.

Use \(\alpha=4u,\ \beta=Aa\), with
\(A=\alpha^2-8\alpha-8,\ C=-6\alpha^2+42\alpha+48,\
D=3\alpha^2-18\alpha-24\). The free integer coefficient ring uses the
monic relations
\[
 \alpha^3-12\alpha^2+12\alpha+32=0,\quad
 \beta^2+C\beta+AD=0.
\]
The fixed integer basis is \(1,\alpha,\alpha^2,\beta,\alpha\beta,\alpha^2\beta\).
The actual fourth clock is \(a\); \(u,v\) are the literal front and rear
gaps and \(z=1/\gamma\). With the actual beta-cross scalars the pair of
projections in \(v\) is
\[
 \operatorname{Res}_v(Q,AzL-\beta T),\qquad
 \operatorname{Res}_v(Q,Az(TS_2-MS_1)-\beta(TS_1-MS_0)).
\]
Use the exact integer tape scales \(5040\cdot36\cdot256\),
\(5040\cdot6\cdot256\), \(5040^2\cdot6\cdot256^2\) for the three
input polynomials; their respective \(v\)-bounds are 3,3,6.

The full un-deflated fixed determinants have \(z\)-edges
\(8..29,\ 13..55\), respectively. The second input polynomial has
an additional global \(z\) factor, so the second projection retains
the additional \(z^3\) relative to the pre-deflated mathematical replay.
The rank-six multiplication determinants have exact edges \(48..174\)
and \(78..330\). Drop only these known powers of \(z\ne0\) and trailing
known zero coefficients. The two resulting integer polynomials
have degrees 126 and 252, both with nonzero leading coefficient mod
101. The two coefficient arrays check their Bézout combination in
\(\mathbb F_{101}[z]\) equals one. No α/β tower irreducibility is needed
for the transfer: actual field evaluation of the projection forces
its integer multiplication determinant to vanish at the same \(z\).

## Independent replay

From this directory, with Python 3, SymPy and python-flint:
`python3 -B hidden-spectral-norm.py .. hidden-spectral-norm.json`.
Optionally use `--emit /tmp/SDIRKSevenHiddenSpectralData.lean` to compare the complete Lean cofactor data. `--generate` regenerates the cofactor arrays. Verification recomputes every exact determinant coefficient by signed subset expansion and checks the supplied coprime identity. On the pinned run it took about 5.1 seconds.

