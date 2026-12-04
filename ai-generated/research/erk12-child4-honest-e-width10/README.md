# Honest contact at the old e clock, with a retained silent carrier

Choose the three nonzero roots \(f<e<g\) of
\(165X^3-180X^2+54X-4\), so that \(0,f,e,g\) are the zeros
of \(d_0\). Use the old five-row bank at scale \(h=e/2\).
Physical stage 6 is a nonunit carrier at \(u=27/100\).
Its common fourth-child defect is nonzero, and later
tableau rows have nonzero coefficients at that stage.
It has zero output weight for both weighted rows in this
packet; it is not an unused stage.

Construct honest primitive rows, exact through all
children of size four, at the next three clocks \(e,f,g\).
The \(e\) row is the actual copy of the old pooled pair,
not a fictitious vertex. Use the four true scalar
abscissae \(0,e,f,g\) for the beta-4, beta-5 and beta-6
quadratures. The orthogonality of \(d_0\) under
\(\ell_4,\ell_5,\ell_6\) gives the extra scalar moments.

On the original nine-row prefix let \(r_4,r_5\) be the
beta-4 and beta-5 quadrature rows and \(p_5,p_6\) the
required earlier beta-5 and beta-6 rows through order five.
At \(g\), their ratio \(\lambda=p_{5,g}/p_{6,g}=6/(1-g)\)
makes \(p_5-\lambda p_6\) zero in the last position, but
\(r_4-\lambda r_5\) has nonzero last entry. Correct row 9
by solving their adjoint difference. The correction
annihilates every original profile through order four,
and so preserves the claimed honest child values.

Add physical stage 10 at \(g\), splitting the beta-5
mass in half and choosing the beta-4 share with ratio
\(\lambda\) on the new stage. Solve the last row from
\(r_5 A=p_6\); the first correction makes \(r_4 A=p_5\)
hold too. Both beta levels satisfy all 37 original
profiles through order six, checked again independently
in the normalized recursion.

The real coefficient field is certified by an irreducible
degree-six polynomial for \(e+2f\), with rational opposite
signs at \(0.56512692,0.56512693\); the script computes
\(e\) from the linear subresultant and checks all three
original cubic equations. This is only the weighted
width-ten inlet, not an ordinary order bound.

Replay with `python -B verify.py | cmp - replay.txt` with python-flint available.
