# Native real root and algebraic ingress for the exact 21-stage ERK12 witness

The exact [21-stage order-twelve construction](../erk12-twenty-one-real/README.md) uses a real algebraic coefficient field. This packet kernel-checks the **actual degree-28 base polynomial and oriented real roots** of the same literal. It does not state that the whole physical 21-stage rooted tableau is already bound to Lean.

## Results

* `HornerCore.lean` exposes portable evaluations for signed integer Horner lists, multiplication and modular reduction, homogeneous exact sign numerators, and a quadratic pair interface. `Congruence.lean` checks integer pseudo-remainders modulo a possibly nonmonic integer polynomial and proves soundness for every field with that root and nonzero leading coefficient. Computed remainder coefficients are not taken as an oracle.
* `RootData.lean` is generated from the frozen exact scalar records of the 21-stage literal, not from a fit. Its native signed numerator checks establish opposite signs at the actual isolating endpoints, positive denominator guards, interval lower tests for both orientations, and the interval \((7.873\cdot10^{-7},7.874\cdot10^{-7})\) for the stored order-thirteen bush register. It also derives both exact cleared mesh relations via kernel-checked pseudo-remainders.
* Under pinned Mathlib, `ERK12Native.Root.exists_oriented` in `RealRoot.lean` proves actual existence of \(v,s,t\in\mathbb R\) with \(v\) in the specified bracket and satisfying the literal polynomial, \(0<s<v<t<1\), \(t=t(v)\) and \(s^2=s^2(v)\) for the literal registers, both exact square sum/product relations, and the strict stored bush register inequalities. Existence is by the intermediate value theorem, not an interval approximation. Its only audited axioms are `propext`, `Classical.choice`, and `Quot.sound`. Transport of the stored register bounds to the actual matrix and full native rooted order remains separate.

[make_root_data.py](make_root_data.py) regenerates the exact list coefficients from the ordinary construction's `build21.py --emit literal21.json.gz` output. The algebraic specialization originally identifies the degree-28 irreducible factor; the native existence proof does not need to assume or prove irreducibility or uniqueness of the isolated real root.

## Replay

With four stock extracted Lean runtimes named `lean-4.34.1-linux` through `lean-4.37.0-rc1-linux` under a directory `STOCK`, run `./stock_replay.sh "$STOCK"`. This runs only `Init` for the three arithmetic modules and records all four audited versions. For the real theorem use pinned Lean 4.36.0 and the same Mathlib revision as the native repository. After building the stock modules, run:

```sh
LEAN_PATH="$PWD/ready/4.36.0:$MATHLIB_LEAN_PATH" lean RealRoot.lean
sha256sum -c manifest.sha256
```

Only proof sources and text receipts are distributed. There are no compiled proof or external arithmetic oracles.
