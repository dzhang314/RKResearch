# The low fourth double cannot have invariant adjoint dimension three

**Scoped theorem.** No real ordinary lower triangular twenty-stage
Runge–Kutta method of order fourteen has the actual numerical ranks
\[
     (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
                    =(12,14,15,16,18,19,20)
\]
and \(\dim U=3\), where \(U\) is the largest invariant subspace of
\(M_4=\operatorname{Ann}E_9\) for the reflected clock \(Y=I-C\).
Grade is rooted size minus one. This is a dispatch at exactly
these ranks and this invariant dimension: it does not exclude
smaller \(\dim U\) in the tuple or prove an unrestricted stage bound.

The
[shared forward flags, §1](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags)
use the present \(e_6=12,e_7=14\) and full \(E_{12}\) to give
\(f_3=1,\ f_6=5\) and the true forward exits. Strict pure
increase gives \(f_5\in\{3,4\}\), and \(f_4\in\{2,3\}\)
when \(f_5=4\). No \(e_{11}=18\) clause of that source is used.
Split the original invariant \(U\) into its numerical clock
eigenspaces and write \(U_0\) for its part at reflected zero.

* **\(\dim U_0=0\).** The
  [proper-core exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-proper-core-complete/README.md)
  allows either fifth rank, noninvariant \(M_3\), and all
  proper core-clock allocations at this exact tuple.
* **\(\dim U_0=1\).** Use the complete
  [fifth-three line](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-three-complete/README.md)
  or
  [fifth-four line](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-fifth-four-complete/README.md)
  dispatcher. Neither requires the zero line to lie in \(M_3\)
  or specifies the terminal clock, the support, or a pivot weight.
* **\(\dim U_0\ge2,\ f_5=4\).** The
  [quartic-two](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-four-quartic-two-complete/README.md)
  and
  [quartic-three](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-four-quartic-three-complete/README.md)
  exclusions each start from this same at-least-two ingress.
  Their shared physical class reduction first pays literal
  terminal clock one and actual dimension two.
* **\(\dim U_0\ge2,\ f_5=3\).** The
  [fifth-three trace census](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md)
  likewise pays literal terminal clock one and dimension two,
  excludes the true \(E_9\)-trace algebra, and leaves exactly
  an exceptional four-raw class \(H\), or an exceptional
  three-raw \(H\) and an ordinary pair. The actual terminal
  lies in the support of \(U_0\). If it lies in \(H\), the
  [exceptional-terminal theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-exceptional-terminal-complete/README.md)
  excludes both positions of the first retained weighted
  zero. If it lies outside \(H\), there is an ordinary pair
  containing it, and the
  [ordinary-terminal theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-ordinary-terminal-complete/README.md)
  excludes both positions. The latter reuses only the
  class-independent calibrated selector and causal source
  of the former before doing its own cross-class trim.

These are disjoint exhaustive cases. No new arithmetic
or Lean run is added; the direct parents are pinned.
