# Genuine HasOrder ingress to the retained six-slot scalar trace

Let the strict original eighteen-stage tableau have
`HasOrder 12` and genuine \(f_6=7\). For an original
grade-six vector supported in exactly the measured retained
six-slot tail, the retained advance and separately read **original**
clock produce the following literal scalar data:

- exact strict forward chronology, and the genuine protected
  nonzero penultimate and silent terminal \(h\)-entries;
- every ordinary eligible one-clock word and each ordinary
  commutator test of cost at most five from original grade six;
- \(h A^jv=0\) for \(0\leq j\leq3\), and original \(hD A^jv=0\)
  for \(j=0,1\), where \(D=AY-YA-A^2\).
  These use original numerical grades \(6+j\) and \(8+j\),
  respectively. Each is at most nine, so the actual reverse
  \(h\)-index one pays it at order twelve with the \(+2\) offset.

Base unary output taps also equal their literal originals.
This is exclusively a *linear paid trace* with actual inherited
weights and clock diagonal. It does not infer rooted-tree order
of the restricted matrix or substitute its row sums for the clock.

## Replay

Direct public imports: `ERK12WidthEighteenSixSlice` and
`ERK12RawProtectedCyclicCut`. With compiled pinned dependencies
on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12WidthEighteenBoundaryTrace.olean ERK12WidthEighteenBoundaryTrace.lean

Verified without diagnostics in 3.198 seconds on the exact
Lean 4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Both endpoints print only `propext`, `Classical.choice`,
and `Quot.sound`.
