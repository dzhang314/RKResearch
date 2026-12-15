# The measured right end needs eight sites and one repeat fiber

**Result.** In the real ordinary order-14,
width-20, one-dead critical row-twelve receiver chart, assume the
actual supported model plane is `x^k P_1`, `1<=k<=5`, and
row nineteen is measured. All eight nonterminal tail sites must
then be measured. Only these two measured clock patterns can remain:

* Seven distinct labels, with one double at the last nonunit
  clock and canceled aggregate there.
* Six distinct labels, with one triple at the last nonunit
  clock and a nonzero aggregate there.

This does not exclude either remaining pattern, the unmeasured
row-nineteen cases, or DIRK14 width twenty. No fifth-rank hypothesis,
weight-sign condition, or order-fifteen identity is assumed.

## The applicable fifth ranks are automatic

Use the actual bank `S=12:20`, `I=12:19`,
`W=(F6^-|_S)^perp=span(Z,CZ,C^2Z,e20)`, monomial model
`x^k` for `Z`, and `s_i=b_i Z_i` on measured sites.
The rank-six bank gives `q6=5,r6=9`, and restriction is injective
on `F6^-` (hence on the earlier pure spaces). The outgoing
dead tap `z` gives `r5<=8`. In the formal rooms
```
T_i={Q in P_i : (B Q(1-c))|_S in F_i^-|_S}
```
the ranks give `dim T6=3, dim T5=6+q5-r5`.
As in the published degree/primitive growth proof in
`DIRK14-ROW12-MODEL-PLANE-AND-TERMINAL.md`, both the clock
`y` and primitive from zero advance `T5` into `T6`.
A finite nonzero polynomial space is not clock invariant,
so `dim T5<=2`. At dimension two, equality of clock growth
gives `T5=span(Q,yQ)`, `T6=span(Q,yQ,y^2 Q)`. The least
power of the primitive of `yQ` forces it proportional to
`y^2Q`, so `Q` is a monomial. But `y^a in T6` would
pair with the actual supported monomial model to give
`0=integral_0^1 x^k(1-x)^a dx>0`. Thus at most one
formal fifth direction is possible. Strict lower pure growth
gives `q5=f5^- >=3`, so the displayed count forces
`q5=f5^-=3,r5=8,dim T5=1`. Also `f4^-=2`.
In particular no lower total fifth rank gives an exception.

We use the following two-detector consequence: if the actual
`F4^-` is clock invariant then `f5^- >= f4^-+2`.
A direct proof in this setting is short. Work in reverse physical
chronology with `Y=I-C`, `N=A^T`, constant column `b` and
`U=F4^-`. Its clock blocks have coordinate sum zero because
`U` annihilates the forward constant. The exact scalar moments
give at least two distinct nonzero reflected clock labels with
nonzero aggregate of `b`: otherwise a polynomial
`y(y-a)^2` (or `y` if none) would give zero numerical moment
against strictly positive integral. Choose the first two nonzero
labels `a,b_*` detected in the reversed chronology, where a
detection means that the truncated `b` block is not matched
by the corresponding truncation of the clock block of `U`.
At each choose a linear read through its detection, annihilating
that block of `U` and reading the `b) block as one.

For `p(y)=y(y-a)(y-b_*)u(y)`, `deg u<=1`, the row
`p(Y)b` through the second detection is matched by some
`v in U`: the two detected blocks and the origin vanish,
and each other block is undetected. Clock invariance permits
combining the block matches. The actual fifth pure
`N p(Y)b - b Jp(Y) - N v` thus reads
`-Jp(a),-Jp(b_*)` by inclusive triangularity. Those two
coordinates are independent as `u` varies, since otherwise
a nonzero primitive of degree at most five would have the
three double roots `0,a,b_*`. They cost two dimensions
modulo `U`, as claimed. This contradicts the automatic
`f4^-=2,f5^-=3` whenever the fourth pure space is invariant.

## The paid mixed vector and seven measured sites

Let `d=Ac^2-c^3/3`, `lambda=c19`, and
`T=B_S^{-1} A_SS^T B_S`. The monomial-plane Gram proves that
row nineteen is the last nonunit site, `d19!=0`, and all
nonzero measured cubic reads are at `lambda`. The paid
six linear and three square moments give the linear and
square pools zero there. The positive degree-four clock
space gives at least five positive aggregate labels.
If the active measured fiber is a double, its two cubic
reads agree and its aggregate is canceled; otherwise the
fiber uses at least three sites. This leaves at least seven
measured sites: at least two plus five outside the canceled
pair, or at least three plus four outside the larger fiber.
So six or fewer measured sites cannot occur here.

Let `U_s` be the nondegenerate orthogonal complement of the
degree-four clock space in the diagonal form of the measured
weights `s_i`. Both `d` and `Td` on measured sites lie in
`U_s`: `Bd` is third pure, `A^T Bd` is fourth pure, and
the grade-six reflected clock room paired against the cyclic
bank pays through exponent four for the latter. Also
`<d,d>_s=<d,Td>_s=0`. For the mixed identity use the actual
ordinary rooted expression
`b^T[d (A(d Ztilde))]=0` with pointwise factors, where
`Ztilde` is the true sixth lift of `Z`. Its grade before
output is `3+(1+3+6)=13`. The dead-coordinate correction
vanishes since `(A^T Bd)_j=0` (fourth reflected pure
against the seventh-pure axis).

Write `tau=a19,19` and `V=(A^T-tau I) Bd`. Its
normalized suffix is `r=Td-tau d`. It is an actual fourth
pure, and `r19=0` because the only later stage is the
literal terminal with zero cubic. The terminal reflected
pure read is also zero. On measured sites `r in U_s` and
`r perp d`.

If exactly seven sites are measured, `U_s` is a nondegenerate
two-space with nonzero null vector `d`. Its orthogonal
line to `d` is that same line. Thus the measured `r`
is proportional to the measured `d`, and `r19=0`
forces it to vanish. Let `q` be the sole unmeasured
nonterminal site. Both `V|_S` and
`G|_S=((C-lambda I)Bd)|_S` are supported only at `q`.

If either is nonzero, choose that row as `E`. The two rows
`Bd,E` are independent by their tail reads and span
`F4^-` (dimension two). On the tail `CE=c_q E`;
the difference is a fifth pure, and injective restriction
lifts this equality globally. Likewise `(C-lambda I)Bd`
has tail read proportional to `E`; the difference is a
fourth pure and injectivity lifts the proportionality.
This makes `F4^-` clock invariant, impossible by the
two-detector consequence. If both tail rows vanish, restriction
injectivity makes both zero globally. Then the nonzero
`Bd` is a common eigenline for `A^T,C), and annihilates the
forward constant. Moving every word of `A,C` onto that line
shows it kills all forward words, contrary to the published
full `E11^+`. This excludes seven measured sites, with no
condition on the cubic at the unmeasured site.

## Eight measured sites: the only remaining fiber patterns

All sites are now measured. The same injectivity makes
`(C-lambda I)Bd=0` globally. Also `V!=0`, since otherwise
we get the common eigenline just excluded. If the actual
normalized `r` is supported on just one clock on the tail,
injectivity lifts its clock eigenrelation (a fifth-pure
difference) to `V`. Then `Bd,V` span the clock-invariant
fourth pure space, again impossible. We use this test below.

There are at least five distinct clock labels and at most
seven because of the active repeat. If there are five, all
aggregate weights are strictly positive: the degree-four
clock profiles interpolate their five values. Thus `U_s`
is the space of variations with zero `s)-pool separately
on each fiber. The active fiber cannot be a double, because
a double with nonzero cubic has canceled aggregate. If it
has four sites, all other fibers are singletons, so `r`
is supported only at `lambda`, impossible. If it has
three, the other five physical sites consist of three
singletons and one double at a clock `eta`. The
zero-pool subspace of the active triple is a nondegenerate
two-space: its constant has nonzero norm (positive aggregate).
The active `d` is a nonzero null vector in it and
`r|_lambda` is orthogonal to it. Hence `r|_lambda`
is proportional to `d`, and `r19=0` forces zero.
Only the outside double can carry `r`, also impossible.

With six distinct labels, either there is one triple or
there are two doubles. In the latter case the active double
has equal cubic reads and canceled aggregate. The mixed
identity gives its `r`-pool zero; since `r19=0` both
individual `r` entries there vanish. The five remaining
clock pools of `r) vanish by the five linear moments
and Vandermonde. Thus `r` is supported on the other
double, impossible. If there is one triple, it is the
active fiber. If its aggregate vanished, the linear
and square cubic pools, together with that aggregate,
would force each group of equal cubic reads to have
zero `s`-mass (Vandermonde among at most three values).
Every `s_i` is nonzero, and a heterogeneous triple has
a singleton value group, so all three reads would have to
agree. Then the mixed identity again kills the active
`r`-pool; other labels are singletons and their five
pools vanish by Vandermonde. This would confine `r`
to the one active clock, impossible. Its aggregate is
therefore nonzero.

Seven distinct labels mean just one double. It must be the
active repeat, with canceled aggregate and equal cubic
reads as already proved. The two displayed patterns are
necessary only. All mixed and linear tests above are paid
at order fourteen.
