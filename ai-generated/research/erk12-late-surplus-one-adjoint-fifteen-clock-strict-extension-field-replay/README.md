# Corrected zero tests and independent inverse certificates for two fifteen-clock packets

**Correction to the arithmetic receipts, not to the mathematical conclusions.** The original [first-two-quartets replay](../erk12-late-surplus-one-adjoint-fifteen-clock-first-two-quartets-excluded/check.py) (SHA-256 `692cc1c10b006771e5b760abef4adbdfff53c2d39d4456d65c5262d4cee0859a`) and [exact-prefix replay](../erk12-late-surplus-one-adjoint-fifteen-clock-exact-prefix/check.py) (`53f2621215eb0cefd3fd6ade5274c324493e91735a9889a1967d278aa72c2690`) used Python truth conversion for some extension-field scalars, including determinant, pivot, guard, and cardinal weight checks. In python-flint 0.9.0 an `fq_default` zero scalar is truthy. Therefore the original receipts did not validly establish every claimed nonzero test. The source bytes and earlier checksummed bundles are retained for provenance; for the finite-field steps use **this replay**.

All nonzero assertions and pivot selections over the extension field now compare explicitly with zero. More strongly, every chronological matrix is tested by Gauss–Jordan on an augmented matrix and the resulting inverse is multiplied by the **original** matrix, checking each entry against the identity by explicit field equality. Two negative controls reject the zero matrix and a singular matrix involving an extension generator; a positive control requires a row swap at a genuine zero pivot.

The program reconstructs the original pooled fixed transfers, quadrature cubics, three-point cardinal weights, pole quadratics and all chronological matrices from the fixed endpoints. It certifies the same field guards and **5,280 genuine matrix inverses**:

* First/second reverse interior quartet exclusion: 4,320 two-early and 720 three-early matrices at all candidate cubics and poles. The 360 identifiable fixed transfers, 180 residual Hankel conditions and 360 additional-fixed-recipient Hankel checks are also replayed.
* First two forward donors cannot both ignore the dirty clocks: 240 three-early matrices, covering both pole roots and all six orders in each of the twenty fixed configurations.

The earlier exact-exterior packet uses integer residues for its 400 donor minors, not the affected extension-field scalar tests. No stage bound, proof scope or candidate count changes. No new Lean claim is made.
