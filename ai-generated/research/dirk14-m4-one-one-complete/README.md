# Original real DIRK14 M4: complete exclusion with one invariant axis on each side

**Theorem.** No real ordinary lower triangular order-14 tableau of
width 19 in the original full-\(E_{11}\) \(M_4\) surplus branch
(\(E_9\to E_{10}\) is the double gain) has reverse and forward
clock-invariant core dimensions \((k,z)=(1,1)\).

This is a complete original-tableau **rank cell**, not a new
unrestricted width bound. In particular it does not exclude
\(M_4\)'s two-forward-core branches, or other surplus locations.

## Exact dispatch

1. The [original rank dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
   pays \(C(2)\), \(f_4=2\), the true terminal-one column,
   the original \(M_3,\ldots,M_7^0\) caps and the numerical
   clock strips. Its [fifth-rank-four closure](../dirk14-m4-all-active-seventh-exclusion/README.md)
   removes \(f_5=4\); the [remaining zero-pool closure](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md)
   removes the zero numerical pools at \(f_5=3\).
   Use the [one-core high-head exit](../dirk14-m4-rank-three-one-core-high-head-exclusion/README.md)
   and [sharp residual count](../dirk14-m4-rank-three-one-core-low-head-residual/README.md)
   to obtain exactly nine head clocks with the actual nonzero
   terminal polynomial \(L^2G+SP=tK\), \(t\ne0\).
2. The [literal invisible-tail proof](../dirk14-m4-one-one-invisible-tail/README.md)
   excludes the visible \(d\) at every allowed \(L\), including
   an actual simple pole, and pays the unique physical duplicate
   at raw row 18 plus true first-two reverse-clean chronology.
   The proof distinguishes actual clean and head classes if
   they share numerical clocks. It keeps the true terminal
   index and allows raw signed copies.
3. The [late-head exclusion](../dirk14-m4-one-one-invisible-late-head-exclusion/README.md)
   uses checked fixed 6-by-6 and homogeneous binary Sylvester
   determinants of the actual grade-six shadow and paid
   reverse mixed contacts. It shows that every head first
   representative precedes the second proper forward clean.
   The [true zero block and Euler shadow](../dirk14-m4-one-one-euler-shadow/README.md),
   followed by the [real Jacobi pole contradiction](../dirk14-m4-one-one-first-clean-chronology/README.md),
   excludes every intervening head after the first proper clean.
   No unknown coefficient or clock is reduced in a finite field.
4. In the remaining chronology all six proper clean
   representatives are the actual raw rows 12–17.
   The shared [headless reflected-ratio kernel](../dirk14-m4-one-one-early-heads-tail-kernel/README.md)
   consumes a genuinely paid degree-at-most-three anchored
   polynomial ratio on the first five proper retained reverse
   rows. The [nonzero-diagonal proof](../dirk14-m4-one-one-nonzero-first-clean-exclusion/README.md)
   gives that ratio at all six by a grade-eight commutator and
   \(q,cq,c^2q\).
   Independently, the [zero-diagonal proof](../dirk14-m4-one-one-zero-first-clean-exclusion/README.md)
   gives it on the first five using a grade-nine commutator
   and just \(q,cq\); the true zero diagonal then restores the
   sixth entry after the three global reads.
   Both routes fail at one of the first two actual reverse heads.
   In particular a signed-only head at numerical reverse zero
   is **not** merged with the literal terminal, and still fails
   at the second distinct head.

This dispatch never treats the causally erased, transposed linear
bank as a new order-14 DIRK method. All used advances are paid
original order-14 stage or adjoint reads. The local axis is
erased only after its affine grade-four leakage is charged; the
retained diagonal is that of its actual earliest forward
representative.

## Reproduce

~~~sh
python3 -B verify_inputs.py
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The direct input manifest pins each preceding scoped theorem.
The replay reruns the new fixed arithmetic in dependency order;
set the shell variable LEAN to any of the supported stock Lean
binaries to also check the scalar modules, if lean is not on
PATH. For proof auditing, the transitive geometry of older rank
and high-head packets remains where it was established.
The mathematical sign, causality and rooted-grade arguments
are not asserted to be formalized by these scalar modules.
