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

One [omitted-stage identity](erk6-homogeneous-repeat-four-six-one-omission.md) restricts the regular nonzero-tap branch to finitely many clock lists over characteristic zero without a joint large resultant. The lists are not enumerated or excluded. These are written restrictions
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
