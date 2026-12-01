# Original real DIRK14 M6 (1,1), two shared roots: no proper pure fifth after AAR

**Exact scope.** In an original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, take the node-local constant-forward (1,1) cleanless two-shared chart j=2. In either actual retained orientation whose first three heads are two distinct marked heads then a regular (AAR), the fifth actual retained head cannot be the second amplitude at either earlier proper mark. This does not exclude either kind of regular fifth by itself; in particular a pure head at numeric zero is a separate case.

By the [true AAR fourth proof](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md) the next actual fourth is a new weighted regular; it is not a pure zero or a pure repeated mark. Thus there are exactly two earlier regular heads before the fifth in such a bank, its third and fourth. A second proper amplitude there would be the first amplitude of its particular mark in the **opposite** actual retained orientation; there are eleven total regular heads, and the other nine all precede it in that opposite order. The [two-sided formal-cardinal bound](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md) proves that at most eight regular heads precede the first amplitude of any particular mark, independent of the other mark's position. Equivalently its second amplitude requires at least three earlier regular heads. Contradiction.

This applies to both genuinely different proper repeats, including a repeat at the affine pole. It uses the earlier-forward representative of the only raw duplicate, as in both pinned proofs. It never equates the two distinct actual amplitude classes or divides their signed ordinary class weights against each other. No numerical ordering of stage clocks or positivity of their individual raw weights is assumed. It supersedes the earlier necessary finite pole-quadratic screen for these proper fifths without altering that checked screen.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay verifies the two direct mathematical inputs; no new finite arithmetic or Lean is needed.
