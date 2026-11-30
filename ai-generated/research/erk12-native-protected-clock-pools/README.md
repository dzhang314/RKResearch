# Five protected physical candidates give at most three backward pools

This is a finite-set and signed-moment lemma over any field.
Fix any actual coordinate vector \(v\) supported in at most five
candidate slots, containing two known \(b\)-living slots with
distinct numeric clocks. Their coordinates in \(v\) need not be
nonzero. Other clocks, physical repeated labels, raw taps, and
clock zero are allowed.

Five consecutive ordinary moments, including the constant,
first kill all separate \(b\)-pools by exact interpolation:
there are at most five candidate numerical labels. If a living
slot has a nonzero \(b_i v_i\), its zero \(b\)-pool requires
another nonzero physical living tap at the same clock. Thus
its **touched** living numerical label costs at least two
physical living slots, whether or not its \(h\)-pool is also zero.

Write \(a\) for the number of raw candidate slots.
For \(a\le2\), raw labels and touched living labels account
for at most \(a+\lfloor(5-a)/2\rfloor\le3\).
For \(a=3\) the only available living slots are the two
protected ones. Their clocks are distinct, so they cannot
yield a doubled living label and there are again at most
three nonzero \(h\)-pools. The finite argument counts distinct
labels and does not assume all raw and living clocks disjoint.

Three consecutive \(h\)-moments including the constant now
kill all separate \(h\)-pools. The combination is the exact
tree-free finite premise used by the sharp original suffix;
no rooted order, quotient order, or sign of any weight is
assumed by this module. The real original order pays the
five/three tests in the independent literal adapter.

## Replay

Direct public import: `RKCert.ReviewedNative.ERK11NativeDetectorFill`.
Only its field-level constant-inclusive interpolation lemma and
physical clock definitions are used here. No ordinary order
premise is applied.

    lean -j1 -M2200 -o ERK12ProtectedClockPools.olean ERK12ProtectedClockPools.lean

Verified in 16.1 seconds on pinned Lean 4.36.0 compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Sole diagnostics
were deprecated simp names. The five printed endpoints have
only `propext`, `Classical.choice` and `Quot.sound`.
