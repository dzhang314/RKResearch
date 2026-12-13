# API-only repair of the small secant-drop factor selector

The initial [factor selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-factor-selector/RESULT.md) stopped after the degree and rational-fibre output: Python-FLINT rejects an extension-field element passed back to its own context constructor. The original proof, selector, manifest, and partial receipt remain unchanged.

This sibling's `replay.py` is the original pinned source with exactly one changed line in `specialize`:

```diff
-            c=wrap(c*u+D.get(i,0))
+            c=wrap(c*u+D.get(i,0)) if isinstance(u,int) else c*u+wrap(D.get(i,0))
```

The rational path is exactly the old integer Horner step, including reduction after each coefficient. The extension path coerces only the integer coefficient, so multiplication and addition already return an element of the required field. The polynomial context accepts the resulting list of extension coefficients. A bounded interface-only probe with a toy field over modulus 5 verified both paths and reproduced the rejected nested extension constructor. It did not import or run either selector.

The original ten-second alarm, two-polynomial degree-at-most-35 projection, exact factor checks, fibre guard logic, and report fields are unchanged. This repair has **not** been executed as a selector and gives no complete extension-fibre result. A later exact support run would remain a residue-only check, under the [same named guards](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-nonzero-scale-shared-secant-drop-small-locus/README.md). It could not prove lifting, classify other guard failures, or change the unrestricted ERK12 interval.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B replay.py
