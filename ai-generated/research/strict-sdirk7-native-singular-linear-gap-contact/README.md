# Native division-free linear rear-gap contact for singular strict SDIRK7

For original \(\mathrm{HasOrder}\ 7\), lower triangularity and one
nonzero common diagonal, the front \(\kappa(u)=0\) side with actual
rear A pays a native linear relation in the literal rear gap \(v\).
This packet composes the original crossing equations without assuming
any intermediate leading coefficient survives specialization.

On ascending coefficient lists, the fixed pseudo-step replacing
\(A\) by \(b_m A-a_n X^{n-m} B\) preserves common physical zeros.
Its semantic lemma holds over any commutative target ring.
The native schedules have steps \(n=9,\ldots,3\) with \(m=3\),
then \(n=3,2\) with \(m=2\). The two exact checks verify that every
entry of the remaining tail above degree one is zero, for front Z
and front A. The output identity is
\(R_0(z,u)+vR_1(z,u)=0\) with no division by \(R_1\). Neither
the geometric theorem nor either tail check asserts \(R_1\ne0\).

The independent script
\(\texttt{singular-raw-remainder-normalization.py}\) checks
both original raw tape scales relative to the older cleared Q/P
normalization, and exact agreement of fixed and standard
pseudo-remainders. They are \(144\) for Q and \(48384\) for P,
so the raw R pair equals \(144^{15}48384^2\) times the old
un-deflated R pair. These constants are units at both selected
residue primes. The independent singular-degree30-linear-gap packet
checks the separately required \(R_1\) unit modulo the degree-30
factor and the remaining square, but the characteristic-zero
finite-free transfer and full native spectral join are not
proved by this module.

## Replay and dependency order

Run

`python3 -B singular-raw-remainder-normalization.py ..` in this directory
with Python 3/SymPy. For the native theorem after the reviewed
singular rear reduction and hidden-AA source (specifically FiniteListEval)
compile in order:

1. SDIRKSevenCausalPseudoProgram, SDIRKSevenCausalPseudoSound.
2. SDIRKSevenSingularLinearProgram, SDIRKSevenSingularLinearLeaf.
3. SDIRKSevenSingularLinearSound, SDIRKSevenSingularLinearCompiled.

The original HasOrder endpoint `actual_singular_linear_gap_contact_of_replay`
is standard-only with an explicit exact tail receipt. The optional
`actual_singular_linear_gap_contact` supplies the only two compiler
leaves, one per front phase. The program and leaf also pass stock
4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. Native tableau proofs use the
pinned 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

