# Literal 14/15/16 shifted real-bank register receipts

The exact construction's raw register program already includes three banks:
the original five weighted rows at 14, and three rows each at 15 and 16.
This stock-checked packet extracts the literal circuits without altering
the defining residuals or the real root.

* `BetaTablesModel`: the factorial scalar moments, list integration fold,
  and physical early/late repeated-clock half formulas. The literal leak
  masses g_0 .. g_5 are the integrations of the six real G coefficients.
  Bank 0 is the established donor q addresses. The first row of bank 2
  equals the established final shifted p on every old coordinate.
* `BetaReceiptData` and `BetaRoot*`: 27 sites, each proof verifies a
  leave-one-out polynomial's whole coefficient address list and actual
  denominator evaluation. Distinguishes the 8/9/10 scalar sites and the
  duplicated physical u, which is never passed to a distinct-node
  interpolator as two nodes.
* `BetaPool*`: 97 actual pre-split scalar mass addresses (40+27+30);
  each checked as denominator reciprocal times the exact coefficient fold.
* `BetaReceiptDispatch`: assembles finite dispatch for sites and masses.
  The full physical arrangement is checked against the raw bank addresses,
  including all rough zeros, the different arithmetic grouping of the
  two original u half-rows versus later half-rows, and later x/y positions.

This is a stock Lean 4.36.0 certificate of the exact register graph, not
yet its real-valued evaluation or any normalized rooted weighted result.
The graph's own exact receipts use `decide +kernel`. Dispatch uses standard
logical axioms only. No `native_decide`, real approximations, or feedback
from the tableau's numerical replay is used.

Use `DonorResidualCode`, `SquarePolynomialCode` and their prior stock
dependencies on LEAN_PATH. Build `BetaTablesModel.lean`,
`BetaReceiptData.lean`, each `BetaRoot*.lean` and `BetaPool*.lean`, then
`BetaReceiptDispatch.lean`. The bound tested is `lean -j1 -M2400` on
each file. The generator `make_beta_receipts.py` re-emits
`BetaReceiptData.lean` using the checked construction's existing
`physical_gen.py` in its normal neighboring research directory; the
portable provided Lean certificate does not run it.
