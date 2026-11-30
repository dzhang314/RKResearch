# Strict SDIRK7 A/A: one exceptional gap by a whole quartic unit ideal

This is the exact finite part of the all-live A/A, one-exceptional
case, in either orientation. Both actual nonzero near taps are
required. It uses one and the same fraction-free determinant in
all the residue components, with no rank-witness search in the
native proof. This packet is an independent Python replay of those
identities, not its Lean transfer.

Normalize \(z=1/\gamma\), write the exceptional gap as \(a=1\) or
\(2\), and the other gap as \(v\notin\{0,1,2\}\).
The true paid \(Q\) and raw Legendre projection vanish, regardless
of which gap is forward. The real unknowns are not specialized
modulo 11. The gap assumptions are independent of near-tap
nonvanishing. The corner packet handles the two-exceptional
branches; this replay covers neither a ghost nor a zero tap.

## Exact fixed arithmetic

The script uses the published
[one-exceptional projection](../strict-sdirk7-eight-real-exceptional-spacing/README.md)
to regenerate the exact quartic-in-\(z\) polynomial \(Q_*\),
the divided Legendre projection \(D_*\), and the horizon
polynomial \(F(v)\) of degree \(63\) or \(51\). Independently,
it matches \(5040Q\) to \(35280zQ_*\) or \(846720Q_*\),
and matches the actual doubled raw Legendre polynomial to
\(128m_D D_*\) or \(2097152m_D D_*\). The mask is
\[
 m_D=v^3\kappa(v)d(v)(v-2)^{2[a=2]}.
\]
All mask factors are visibly paid by the earlier arithmetic
profiles, nonzero normalizers, and the earlier exceptional corner
exit. No assumption of distinctness between the two banks appears.

The actual \(Q_*\) leader on \(z^4\) is
\(c=(v-2)(v-1)^2\). Pseudo-reduce \(D_*\) against \(Q_*\) with
\(cR-[z^j]R\,z^{j-4}Q_*\) for \(j=10,\ldots,4\) or \(6,\ldots,4\).
Each step preserves any common physical root without division.
The final \(R_*\) has degree three in \(z\). The \(4\times4\)
quartic Bézout determinant of \(Q_*,R_*\) is verified exactly as
\[
 8294400000\,c^{22} v^2(v-1)^4(v-2)^5 F(v)
 \quad\hbox{or}\quad
 2000000\,c^{10}(v-1)^2(v-2) F(v).
\]
These identities compare whole integer polynomials, not sampled
values or a leading-degree heuristic.

## One fixed paid rank determinant

Use the three literal cleared coefficient rows with keys
\(((0,1),(0,2),(2,0))\), that is rows \(1,2,6\) in the usual
nine-row ordering. Their determinant \(N\) must vanish because
the scalar \((1,\sigma,\sigma^2)\) is in their kernel. Both
physical orientations of \(N\) are kept; we swap only the
arithmetic \(Q,D_*\) identities shared by the two orientations.
The finite witness does not assume ordinary order of any
reversed tableau.

## Full quotient checks, including the repeated linear factor

The \(F\) leading inverse is nonzero modulo 11. The \(Q_*\)
leading inverse is checked in the **entire** normalized \(F\)
quotient. Then, in the monic quartic \(Q_*\) algebra over it,
the stored coefficients satisfy \(D_*C+NP=1\) for each literal
orientation. This is a test of the full quotient, not just
of values on the geometric residue fields.

The length-63 case has one repeated linear factor modulo 11.
Generation initializes via the radical by using the exact
linear \(z\)-gcd at every field component. In each successive
full quotient the missing correction \(e=1-S\) is nilpotent
and the program checks it before multiplying the witness
by \(1+e+\cdots+e^{k-1}\). All final products are then checked
with the full \(F\) box, including the nonreduced factor.
The length-51 case retains all four factors. Independent
`--verify` consumes the stored witnesses and neither fits
roots nor reruns extended gcd for them.

For a characteristic-zero point, one works over
\(\mathbb Z_{(11)}\), normalizing the two leading coefficients
by their lifted units. The successive monic bases have sizes
\(63\cdot4\) or \(51\cdot4\). A unit ideal multiplication
map in the residue algebra has a unit minor in the local
base; it gives the same unit ideal in characteristic zero,
without reducing the unknown method. The native
fraction-aware proof is a separate packet in progress.

## Replay

With Python 3, SymPy and python-flint, from this directory:

```sh
sha256sum -c manifest.sha256
python3 -B generate-exceptional-units.py .. --verify exceptional-quartic-units.json
```

Observed direct independent verification: 10.13 seconds,
76,604 KiB peak RSS. The terms of the receipt are explicit
integer coefficients and exact finite unit identities, not
floating-point projections.
