# Width 25 cannot attain eighth pure rank ten at order sixteen

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a characteristic-zero
field or a field of characteristic \(103\). Let \(f_j\) be
its original pure rank in rooted grade \(j\) (size minus one).
Then \(f_8\le9\). This closes the full-eighth \(f_8=10\)
chart, not the original width-25 question.

The [paid even midpoint budget](../../lean/RKCert/ReviewedNative/ERKUniform.lean)
with midpoint eight gives \(15+f_8\le25\), and so \(f_8\le10\).
Assume equality. Use \(y=1-A\mathbf1\),
\(d=2A^{\mathsf T}(yb)-y^2 b\), and \(S=\{y_i:d_i\ne0\}\),
all in original physical coordinates.

## Exhaust the original ranks and fits

1. **\(f_7=9\).** The [maximal-seventh dispatch](../erk16-width25-full-eighth-coverage-join/README.md#1-the-maximal-seventh-rank-is-closed-in-both-domains)
   closes the whole case in both stated domains. Below this
   rank, [the lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
   earns \(f_7\in\{7,8\}\), \(f_5\ge5,\ f_6\ge6\), the
   true quadratic band, and \(|S|\ge7\).
2. **\(f_7\in\{7,8\}\) and \(|S|=7\).** The
   [seventh-seven exact-seven join](../erk16-width25-seventh-seven-exact-seven-complete/README.md)
   and [seventh-eight exact-seven join](../erk16-width25-seven-seeds-eighth-trace-grid/README.md)
   close these two ranks separately. They do not require
   distinct physical seed rows.
3. **\(|S|\ge8,\ f_6=7\).** Strict pure growth forces
   \(f_7=8\) and \(f_5\in\{5,6\}\).
   At \(f_5=5\), the
   [double fifth-advance dispatch](../erk16-width25-double-step-complete-dispatch/README.md)
   closes both physical seed-count ranges and all actual
   fits in both domains. At \(f_5=6\), the
   [first-mark refund](../erk16-width25-f5-six-first-mark-refund/README.md)
   closes the whole original tuple over every paid field.
4. **\(|S|\ge8,\ f_6=6\).** Strict growth gives \(f_5=5\)
   and the lower-middle census gives fifth fit rank zero or
   two. The
   [positive single-advance join](../erk16-width25-full-eighth-positive-single-advance-join/README.md)
   closes rank two in both domains. At rank zero, \(f_7=7\)
   is already impossible by the census's incoming pure gain.
   The remaining tuple \((5,6,8,10)\) is excluded by the
   [four literal receivers](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
   over every paid field, without an origin or repetition
   guard.

Strict pure growth leaves no other \(f_6\) when \(f_7\le8\).
Each row of this dispatch uses its own original hypotheses;
no seed-count or fit conclusions are imported from another row.
In particular the last all-paid exclusion does not extend
the characteristic-zero/\(103\) arithmetic in the other rows
to every prime greater than sixteen. The eighth-rank-nine
backward-slack chart and all lower eighth ranks remain outside
this proof. There is no improved unconditional stage bound.
