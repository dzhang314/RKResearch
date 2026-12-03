# Finite paid X-moment detection

Let the original rooted tableau have order p, and let P have
degree at most n with 2n+2 at most p. If all n+1 primitives of
X^(i+1)P evaluate to zero at 1, then P is zero.

Expand the actual polynomial in its coefficient basis. The resulting
entries are 1/(i+j+2), with neither the denominators nor the
integer differences of distinct row or column labels exceeding
the paid budget. The existing all-field Cauchy kernel therefore
forces every coefficient to vanish. Neither quadrature sign nor
characteristic zero is assumed. This is an independent polynomial
detector, not a stage-count conclusion.

Replay the source followed by the fresh import audit. Both passed
warning-clean on Lean 4.36.0, and the exported theorem uses only the
standard Lean axioms.
