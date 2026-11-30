# Exact original endpoint compensation in the sharp grade-six chart

At actual strict width eighteen and ordinary `HasOrder 12` with
\(f_6=7\), the protected terminal is living at \(c=1\), its true
\(h\)-coordinate is zero, and its literal coordinate axis belongs
to original \(E_6\).

Any original grade-six column \(v\), anchored at the literal
origin and supported on the unit clock, can be compensated by
\[
          v-\frac{b v}{b_{18}}e_{18}.
\]
This column is anchored, belongs to \(E_6\), and every tested
ordinary clock probe equals its zero constant read. It is
therefore genuine \(F_6\). No shortened or reversed method
of any order is used.

Under the separately stated no-living-spill condition, the
whole original \(F_6\) is terminal-zero: each living read is a
true \(h\)-weighted polynomial and \(b_{18}\ne0,\ h_{18}=0\).
It follows that any original unit-clock \(v\) as above that
already avoids the actual terminal has \(bv=0\). This handles
the exact endpoint alternative independently of the nonendpoint
visible-word tests and distinct active Newton tail.

## Replay

Direct public imports: `ERK12WidthEighteenProtectedClosed`,
`ERK12WidthEighteenNoSpillFibres` and
`ERK12WidthEighteenGhostIngress`. With dependencies compiled:

    lean -j1 -M2200 -o ERK12WidthEighteenTrueUnitPeer.olean ERK12WidthEighteenTrueUnitPeer.lean

Verified without diagnostics in 2.627 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The three
public endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
