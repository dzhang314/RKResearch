# Two original midpoint stages at equal opening and unit defect scale

The verified endpoint `actual_midpoints_equal_shift_scale_one` takes:

* a genuine physical nine-edge frame with terminal nonzero output weight, so all ten chronological positions are present;
* the ordinary order-eight conditions over a characteristic-zero field, a lower triangular tableau, and a common nonzero diagonal;
* a nonzero actual quadratic defect at each stage;
* equality of the forward and signed-reverse opening shifts and unit weighted defect scale \(b_i\,D_2(A)_i=\operatorname{signedSecond}(A,\mathbf b)_i\) at the same original stage.

It proves that exactly two original stages have \(c_i=\tfrac12\), neither among the first three or last three. It does not assume that the whole tableau is reflected, that every output weight is individually nonzero, or that any step of the later fourth/fifth-stage arithmetic has passed. It is not a stage bound or an exclusion of the chart.

The independent [argument](MIDPOINT-ARGUMENT.md) budgets each clock against its multiplicity in a univariate polynomial. The count is over the coefficient field itself: no algebraic closure, simple intersection, or order on the field is used. Apart from the original physical adapter, the finite pair and polynomial lemmas are separate from the RK model. The individual-weight packet is not a dependency.

## Independent replay

```sh
python3 -Bu replay.py --ancestor VERIFIED_CANONICAL_PAIR_OVERLAY \
  --source-checkout PATH_TO_RKResearch/ai-generated/lean \
  --library-root PATH_TO_LAKE_PACKAGES --lean PATH_TO_LEAN_4_36 \
  --output ABSENT_OVERLAY
```

The ancestor must include the independently checked pair-injectivity and cubic-trace module and the verified public artifacts referenced by the original forward and signed-reverse opening lemmas. The three direct source pins, full fresh build order, and exact nine-declaration axiom receipt are included. Lean releases other than 4.36.0 were not tested in this packet.
