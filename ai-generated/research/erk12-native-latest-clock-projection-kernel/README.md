# Exact kernel of the genuine latest-active clock projection

Let \(S\) be a finite set of selected original positions, let \(c_i\)
be the actual numerical clocks, and let \(h_i\) be signed row
coefficients. Work over any field. In each selected \(h\)-active clock
fibre, the predecessor module keeps the latest such position \(i\)
and maps its coordinate to
\[
           \frac{\sum_{j\in S,\ c_j=c_i} h_jv_j}{h_i}.
\]
All other selected positions are blanked. Every unselected position
is left unchanged. No division by a pooled coefficient is used.

The module proves exact preservation of the selected and full signed
pool at **every** numerical label \(a\), including zero:
\[
  \sum_{j:\ c_j=a} h_j(\pi v)_j=\sum_{j:\ c_j=a}h_jv_j.
\]
It identifies the kernel as the vectors supported in \(S\) whose full
signed pools all vanish. The same theorem includes empty and silent
fibres. The map is idempotent and commutes with \(C=\operatorname{diag} c\).

These are generic additive clock-pool and projection identities. They
neither assert \(A\)-invariance of the kernel nor define an ordinary
rooted-order tableau. Actual advance invariance and the separately
transported paid linear words require further interfaces.

## Replay

Direct public import: `ERK12LatestClockProjection`. The private local
tactic import is `Mathlib.Tactic.Ring`. With these compiled dependencies
on `LEAN_PATH`:

    lean -j1 -M2200 -o ERK12LatestClockProjectionKernel.olean ERK12LatestClockProjectionKernel.lean

Verified without diagnostics in 14.442 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The five public
endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
