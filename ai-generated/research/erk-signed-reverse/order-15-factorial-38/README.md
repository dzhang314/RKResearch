# Exact ERK order fifteen in 38 stages

This [literal tableau](tableau-15-factorial-38.json) has exact order 15
over every nonzero commutative unital ring in which \(15!\) is
invertible. It improves the previous [39-stage bound](../order-15-factorial-39/README.md)
in this coefficient domain. The smaller real upper bound is unchanged.

The construction uses the same nine reverse rows and the same
two-direction projection as [order fourteen](../FACTORIAL-ORDERS-13-14.md).
The order-15 forward chart is retained; the centered reverse clock
grid is \(j/6\) for \(j=-6,\ldots,8\). The
[shared constructor](../projected_middle.py) generates the literal;
its correctness does not enter the independent arithmetic replay.

The common coefficient denominator is
\(D=60\,958\,770\,120\,260\,812\,800\,000\), which divides \((15!)^3\).
The verifier computes the integer numerator of each normalized defect
\(t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1\) after scaling
by \(D^{|t|}\). All 141,083 conditions through order 15 pass. At
order 16, the bushy and tall trees have normalized defects
\(251/644972544\) and \(-491920/3\). Their numerators are coprime
and their denominators are units, so the two defects cannot both
vanish in any of the stated rings.

## Replay

From the parent directory:

~~~sh
python -B projected_middle.py 15 | cmp - order-15-factorial-38/tableau-15-factorial-38.json
python -B verify.py 15 --all --stages 38 \
  --literal order-15-factorial-38/tableau-15-factorial-38.json \
  --witness order-15-factorial-38/witness-15-factorial-38.json
~~~

The [Lean certificate](../../../lean/audit/augmented-order/erk15/README.md)
now verifies the same literal and both witnesses on Lean/Mathlib
4.34.1 and 4.36.0, using the shared graded-span checker.
