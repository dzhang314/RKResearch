# Native real order 12 of the literal explicit 21-stage construction

This packet formalizes ordinary order 12 for the **same** algebraic
tableau as `erk12-twenty-one-real`, not an approximation or a modified
construction. The terminal theorem is
`ERK12Native.Physical.exists_literal_exact_twelve`:

```lean
∃ v s : ℝ, (∀ i j,i≤j → A v s i j=0) ∧
  HasOrder 12 (A v s) (b v s) ∧ ¬HasOrder 13 (A v s) (b v s)
```

Here `A v s : Matrix (Fin 21) (Fin 21) ℝ` and `b v s` are exactly
the published folded physical coefficient functions, and `HasOrder`
is the reviewed ordinary rooted-tree definition in `RKResearch`. The
earlier native mesh-root/next-bush modules provide the oriented real
root and the failure of order thirteen. This does not assert a
20-stage lower bound or positivity of the weights.

## Structure of the proof

1. `erk12-twenty-one-native-attachment-stock` relates the actual 29
   chronological rows to an exact nine-row forward decoder and a
   twenty-row signed tail. It checks every entry of the attachment
   relation `B = (I - T E) D` and proves that all twenty raw signed
   tail weights are nonzero. The nine early weights are zero.
2. `RealStages`, `RealAttach`, and `Concrete` build the reviewed
   source model from those exact physical entries. The signed adjoint
   `L` satisfies `W j * L j i = W i * T i j`. The explicit
   `Fin 9 ⊕ Fin 20 ≃ Fin 29` reindex transports actual ordinary
   rooted conditions to the raw tableau. The separately certified
   exact physical fold transports them to `Fin 21`.
3. The 63 binary words of length at most five have 1,260 checked
   signed primitive-state transitions, including zeros. Clock
   prefixes are multiplication by the already checked literal
   clock powers. The 381 requested source records are
   131 short monomials, 94 size-six mode payments, 124 size-seven
   mode payments, and 32 paired unary payments. The two unary
   sources in the last category are not asserted to vanish
   separately. All 132 mode evaluation/primitive values and 12
   ordinary scalar moments are also checked directly.
4. `RealState`, `RealJets`, `RealReads`, and `LinearSource`
   identify these scalar records with the actual model source
   functional on the physical tree vectors. `PayReal` uses the
   integer head catalogue for the three high-source decompositions
   and the exceptional coupled pair. The checked source-budget
   induction then entails **all** ordinary rooted-tree conditions,
   not just the checked source records.
5. `RealOrderBridge.ordinary_twelve_from_receipts` leaves precisely
   the finite state and payment Boolean families as parameters.
   `RealOrder12` applies the two literal checked families and the
   earlier oriented root, strictness, and next-bush theorems.

The exact Python generator uses `python-flint` for witness production,
but the generated quotient bounds, denominator identities, sparse
supports, and cross-polynomial equalities are checked by ordinary
Lean kernel reduction. There is no `native_decide`, floating residual
test, or new axiom. All sensitive matrix/weight/clock operands in the
checkers are obtained from the immutable published literal sources,
not trusted external arithmetic output.

## Replay

Reproduce `trace21.json.gz` and `literal21.json.gz` with the published
builder. Their uncompressed SHA-256 digests are checked by the attached
generator. Build the previous published and frozen Lean 4.36.0 real-root,
literal, source-budget, raw-fold stock, and raw-fold real modules,
using Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for the
real files. Attach their
Lean search paths as the fourth argument; it must also include the
pinned Mathlib and reviewed RKResearch oleans, not only stock Core.

```sh
STOCK_LEAN=/path/to/stock/lean-4.36.0/bin/lean \
PINNED_LEAN=/path/to/pinned/lean-4.36.0/bin/lean \
  ./replay_order.sh /path/to/trace21.json.gz /path/to/literal21.json.gz \
  /path/to/fresh/scratch '/prerequisite/oleans:/reviewed/rkresearch:/pinned/mathlib/...'
```

Both Lean binaries must be the same compiler release. The generated
files are byte-checked before use and do not belong in version control.
The exact integer compiler gates deliberately run as a serial series
of bounded subproofs to avoid multigigabyte decision-procedure peaks.
The real proof uses the stock numeric oleans only after the receipt
families are checked.
