# End-to-end native exactness of the factorial-only width-18 literal

The Lean endpoint is
`RKResearch.Certified.DIRK12FactorialBooleEighteenFlag.exists_exact_factorial`.
For every nonzero commutative ring with \(12!\) a unit it
supplies an actual lower triangular \(18\times18\) matrix
and output weights, a zero first diagonal, the unit-scaled
second diagonal identity \(24A_{11}=1\), and the reviewed
rooted `HasOrder 12` together with `¬ HasOrder 13`.
There are no numeric assumptions on the target ring beyond
those units, and no use of an ordered field or positivity.

## Literal scaled proof

`generate-integer-flags.py` reads the separately verified
`tableau18.json` (SHA-256
`2a5db83ba0a5300037dacacc3ce4f5e153cb9ad5ae005be655209bbbb07db401`).
It emits the common integer-scaled tableau with
\(D=1656978403786675200000\); the reported cumulative graded
rooted residual flags have sizes
`[0,0,0,1,2,3,5,8,12,14,15,16]`. The arithmetic generator
chooses a rational row basis and scales each row to integers.
Native validation checks the row, degree, silence, scalar,
primitive, linear-action, Hadamard-product and closure
receipts in the reviewed `ScaledIntegerFlagReplay` schema.
This discharges every rooted order condition, not a test
of scalar stability alone. The source does not assume
that the denominators of the intermediate flags are units
in the target. The reviewed transport uses only the actual
common coefficient denominator unit.

The finite-rooted thirteenth bush and mixed tree prove exact
order. Their integer-scaled identities give the numerator
values 496733 and −485825. The integer Bézout combination
`(-208128)*496733 + (-212801)*(-485825) = 1` proves these
cannot both vanish, even over a non-domain. The integer
receipt `D.toNat ∣ (Nat.factorial 12)^7` then gives the
required unit in every admissible target. The imported
typed audit additionally checks `¬ D.toNat ∣ (Nat.factorial
12)^6` and displays the exact public statement.

## Toolchain and reproducibility

The full native theorem, all six proof sections in one kernel module,
and a fresh typed import audit are checked on **Lean 4.36.0** with
Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the
current pinned repository toolchain for the reviewed bridge.
They use only the usual Lean axioms (see the build and typed
logs), not `native_decide`, `sorry`, or an executable axiom.

`portable-arithmetic.lean` separately checks the prime
factorization, necessary factorial power, both next defect
denominators and the Bézout identity on **Lean 4.34.1,
4.35.0, 4.36.0 and 4.37.0-rc1**, without Mathlib. Those
portable checks are not a full cross-version `HasOrder`
proof. No untested matched Mathlib installations are claimed.

From this directory run `bash replay-native.sh` to regenerate
the literal and compare it byte-for-byte with the generated section of
the native proof, build the pinned modules and replay the typed audit. The two exact
independent full tree catalogs in the main packet give
separate non-Lean validation from the folded literal.
