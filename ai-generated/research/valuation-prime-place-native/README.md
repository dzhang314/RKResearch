# Prime-place reduction without a number-field reconstruction

These generic Lean results need no Runge–Kutta or arithmetic input:

* In every characteristic-zero field, each prime p is the residue
  characteristic of some valuation ring. The proof uses a valuation subring
  dominating the proper ideal (p) in the copy of the integers.
* In an algebraically closed valued field, a monic integral polynomial
  splits already in the valuation ring. Thus every residue root lifts, and
  a simple residue root has a unique integral lift. No completeness or
  discrete value group is assumed.
* The residue field of such a valuation ring is itself algebraically
  closed. A prime-place obstruction to a system of integral polynomial
  equations and nonvanishing guards therefore excludes that system over
  any characteristic-zero field, by embedding a putative solution in an
  algebraically closed valued extension. Original parameters are not
  reduced before their appropriate integrality checks.

This packet removes the need to prove original parameters algebraic over
QQ in applications that can work in this larger valued field. It does not
establish any specific arithmetic obstruction or new RK stage lower bound.

## Replay

The four modules compiled with Lean/Mathlib 4.36.0. Both fresh audits
report only the standard axioms, with four declarations in the first and
two in the second. No other Lean version is claimed by this replay.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" \
  --output /absolute/path/to/fresh-build
```

The harness compiles serially, limits each module to 30 seconds and less
than 3 GiB, rejects diagnostics, and compares both exact audit outputs.
