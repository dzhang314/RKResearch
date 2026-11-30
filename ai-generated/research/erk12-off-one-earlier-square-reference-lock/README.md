# Extra early Radau reference coincidences cannot evade the earlier square lock

This supplemental result retains the literal old-bank and true lower-spectrum/rank guards of the earlier square ghost-clock theorem, but allows any extra early effective clock to match a virtual Radau reference. It removes precisely the proviso that all four non-\((0,e)\) Radau atoms be active on the first-twelve-zero V7 quotient. It does not allow repeated physical effective clocks, an altered old bank, a smaller actual V6 rank, or a last zero p weight.

Use the same rank-forced rational \(Ag=Z_6 K_f/F,\ \deg K_f\le3\) on true \(g=Z_6 f/F\), \(\deg f\le2\), and the same exact numerator functional \(\psi(P/F)+\delta[X^{13}]P\). Call an active reference root one of the four non-\((0,e)\) roots of the Radau nodal which has \(Z_6(a)\ne0\). If there are \(m=1,2,3\) active roots, use their monic nodal \(L\) in the first four ordinary V7 adjoints. This is a linear combination of \(bC^jA=b(1-C^{j+1})/(j+1)\) tested on the genuine quotient, \(0\le j\le3\). Both sides have numerator degree at most twelve, so the extra top term is absent.

At each reference the left read \(L \,Ag\) is zero: either it has a zero factor L or the actual \(Ag\) is zero because \(Z_6=0\). On the right the target is \(g(X)\int_X^1 L\). The true polynomials \(f\) of degree at most two have arbitrary scalar values on the \(m\le3\) active atoms, whose original reference weights and \(Z_6/F\) are nonzero. Thus \(\int_a^1L=0\) at each active \(a\). But this primitive degree-\((m+1)\) polynomial has a double zero at each such a (its derivative is \(-L\)) and a further distinct zero at 1. This would give \(2m+1>m+1\) zeros counted with multiplicity.

If there are no active roots, all first-twelve effective sites are exactly the six Radau reference sites. The first effective stage other than \(0,e\) then has \(H=0\), so its actual size-five incoming primitives must be honest (this follows from true unary size-six profiles of the specified spectrum). If it comes before e it has only the old seven donors; otherwise it has exactly those donors and the truthful \(e\) donor. At normalized scale \(e=1\), the original through-five nominal primitive gcds with those two prefix choices are respectively \(X^2(X-1)\) and \(X^2(X-1)^2(X-1/2)\), checked by deriving the full true old profile alias spaces. Hence no distinct honest extra clock exists in the first case, and the second requires \(e/2\). The exact degree-five Radau scale polynomial is coprime to its argument-half transform, so \(e/2\) cannot be a second Radau root. The remaining no-coincidence case is covered by the ghost-clock packet.

~~~sh
python3 -B alias.py
sha256sum -c MANIFEST.sha256
~~~

Use Python 3, SymPy and the adjacent original old B6 bank dependencies. The proof treats only exact rooted read and polynomial identities, not an interval tolerance.
