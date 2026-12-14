# Scalar homogeneous ERK6 with a repeat at stages four and six

Over a characteristic-zero field, suppose a six-stage explicit Runge–Kutta
tableau has scalar time-dependent homogeneous order at least six and its
five distinct abscissae occur in the order \((0,a,b,x,z,x)\).

* The [shared pair and two-clock reduction](erk6-homogeneous-repeat-four-six-reduction.md)
  excludes singular clock geometry and \(x=1/2\).
* The [next repeated-pole coefficient](erk6-homogeneous-repeat-four-six-zero-pair.md)
  excludes a zero direct tap from stage four to stage six. Its clock-only
  condition follows from the same aggregate signed-pair relation, without
  solving for the pair parameters. The last degree-19 locus is excluded by
  a nonzero centered quadratic norm at one place above 31.

One [omitted-stage identity](erk6-homogeneous-repeat-four-six-one-omission.md) restricts the regular nonzero-tap branch to finitely many clock lists over characteristic zero without a joint large resultant. A [finite-flat count](erk6-homogeneous-repeat-four-six-clock-count.md) bounds the regular branch by 144 clock pairs, or 288 ordered clock lists. It does not enumerate these lists or establish existence. A [separate 7-adic argument](erk6-homogeneous-repeat-four-six-rational.md) excludes every rational terminal clock pair in this regular branch, using the same bridge and centered norm. It does not exclude irrational real clock pairs. These are written restrictions
on this repeat chronology, not a new unrestricted stage lower bound or
a Lean certificate.

Run the exact computation from the repository root:

```sh
python -B ai-generated/research/erk6-homogeneous-repeat-four-six/replay.py
```

It authenticates its inputs and uses only the common symbolic setup from
the [adjacent-terminal proof](../erk6-homogeneous-adjacent-terminal-double/README.md).
No previous saturation loops, large saved projections, or duplicated
checker files are needed.
