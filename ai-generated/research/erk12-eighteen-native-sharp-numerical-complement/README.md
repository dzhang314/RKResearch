# ERK12 width 18: one true numerical sextic complement

Let (A) be a strict real or characteristic-zero field tableau on
(mathrm{Fin},18), (b) have actual (operatorname{HasOrder}(12,A,b)), and
(dim F_6=7). This packet proves that the original numerical sextic
(E_6) is obtained from the true rank-13 base
(E_0=P_6(c)+(F_5+C F_5)) by one actual vector. In particular there exists
(etain E_6) such that any row annihilating (E_0) and pairing to zero
with (eta) already annihilates (E_6).

This is a numerical complement in (E_6), not a pure or late complement
in (F_6). It assumes neither quintic visibility nor any retained-stage
hypothesis and does not exclude the physical width.

Direct public import: `ERK12WidthEighteenSharpNumericalBase`. With that
dependency and its immutable project/Mathlib prerequisites available
on `LEAN_PATH`, run:

```sh
lean -j1 -M2200 -o /tmp/ERK12WidthEighteenSharpNumericalComplement.olean \
  ERK12WidthEighteenSharpNumericalComplement.lean
```

Worker verification: Lean 4.36.0
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
22.866 s wall under a 30 s cap. The theorem
`actual_sharp_numerical_complement` prints only
`propext`, `Classical.choice`, and `Quot.sound`.
