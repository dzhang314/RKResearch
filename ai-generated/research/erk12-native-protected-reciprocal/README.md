# Protected reciprocal scalar cuts at budgets four and five

This is the algebraic leaf of the sharp protected-bank shortcut.
With true nonzero \(H\) and \(U\), suppose \(a\) is the candidate
penultimate-to-top ratio and \(r_2,r_3\) the reciprocal coefficients.
The first and second gaps give
\[
  (y_0-y_1)r_3H=0,\quad (y_1-y_2)r_2H=0,\quad
  (y_0-y_1)(r_2U+r_3V)=0.
\]
Repeated adjacent clocks independently give the usual paid ratios
\(y_0a=5\) and \(y_1a=4\). If the second gap is nonzero then
\(r_2=0\) immediately. If it is zero the first gap is nonzero,
so first \(r_3=0\) and then \(r_2=0\). The four-budget scalar
slice uses just a single unequal gap and \(r_2H\).

At a nonendpoint single clock the actual responses
\(\mu_j=w y^j/j!\) for \(j=3,4,5\) with \(w,y\ne0\)
satisfy \(4\mu_4^2=5\mu_3\mu_5\), not the top-visible
geometric relation \(\mu_4^2=\mu_3\mu_5\).
The first two results work over any field; this calibrated
factorial specialization is stated in characteristic zero.

The source assumes the displayed scalar paid reads. It does
not assert the original-tableau or compressed realization of
those reads; the raw support and actual grade joins are separate.

## Replay

Direct public import: `RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap`.
Private tactics are imported in the source. With the pinned
predecessors on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12ProtectedVisibleReciprocal.olean ERK12ProtectedVisibleReciprocal.lean

Verified without diagnostics in 1.687 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All three
endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
