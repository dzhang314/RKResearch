# A genuine tangent-family DIRK12 over characteristic 13

This is an actual eighteen-stage ordinary DIRK tableau over
\(\mathbb F_{13}\), not a new numerical stage bound. Unlike
the preceding two-copy control, the old mini clocks here
are **not** reflected in the penultimate copy clock.
It is a positive control for the architecture and does
not claim a rational or factorial-only lift.

In the normalization of the
[old-prefix classification](../dirk12-two-copy-old-prefix-classification/README.md),
use the exact rational tangent formula at \(a=15\) and
reduce its literal normalized prefix modulo 13. The raw
\((\sigma,Z,t,s)\) residues are \((9,12,4,5)\); hence
\(Z\ne2t,2s\). The two actual copied body clocks are
\(z=5,u=3\). The reverse order of the unmerged body
clocks is \(7,9,4,12\), with heads \(2,10,11\).
The constructor reproduces the actual low reverse
actions, solves the two true mixed tests on the old
rank-three residual space, and checks both complete
literal copy identities before redirecting their
column/weight uses.

There are 18 physical rows, lower triangular, with
zero-based diagonals \(A_{00}=0,A_{11}=2\). Two exact
tree catalogs independently verify all **7,813** paid
rooted conditions through order twelve. The scaled
size-thirteen bush defect is 12, a unit. The same literal
therefore gives exact order twelve over every nonzero
commutative ring of characteristic thirteen by
coefficient transport. This packet's new tableau is
verified by exact arithmetic, not a separate native
Lean proof. The independent earlier reflected tableau
has its own native certificate.

Run \(\mathtt{python3\ -B\ construct.py}\) from this
folder to regenerate the literal using the two sibling
packets. Run \(\mathtt{python3\ -B\ verify\mbox{-}tangent\mbox{-}F13.py}\)
for the independent balanced-word audit.
