# A true raw zero-weight helper in a five-row two-share reverse prefix

This is a local physical reverse prefix in the two-share chart, with an
actual weight-zero stage that has nonzero raw quadratic defect. The
later off-singleton row taps that coordinate nontrivially. There is no
global scalar attachment or ordinary order claim.

## Original scalar and marked reads

The early zero need not be an invisible stage.
Normalize $u=1$ and choose
$s=(6-\sqrt6)/10$, $t=(6+\sqrt6)/10$, $q=2$.
On $0,s,t,1$ the exact cardinal integration is
of precision four and has the two live inner taps
$\ell_s=4/9+\sqrt6/36$, $\ell_t=4/9-\sqrt6/36$.
The original singleton self coefficient is zero.
Choose chronological prefix $0,s,t,q_a,1$ and
local physical weights $1,-1,-2,0,1$.
The first shared height is $h_s=s^3/6$ by its
true trapezoid; fix the nonzero $h_t$ by
$\ell_s(s-q)h_s+\ell_t(t-q)h_t=0$ and pay the
actual $P_2$ row at $t$.
The $q_a$ row has actual weighted donor taps
$(s/t-1,1,-s/t)$ on $0,s,t$. Its raw $D_0,D_1$
are zero, while $H_a=s(s-t)\ne0$ and
$D_{3,a}=(s+t)H_a$. The true cubic ratio through
the two shared rows equals $s+t$ at $q$;
equivalently the residual of this compatibility
factors as $(10s^2-12s+3)^2$ after the true
quartic integration relation $t=(5s-3)/(5(2s-1))$.
The replay checks both undivided identities.

The zero row's self coefficient is free in every
scalar read and sets its genuine $S/H$ to the affine
interpolant of the original two shared values.
At the first singleton use the actual precision-four
scalar cardinal coefficients and choose its additional
raw tap to $a$ to annul $MH$. Its true $MXH$,
$M S$, and $M D_3$ then also vanish there.
The replay checks this five-row physical prefix with
$H_a\ne0$ and a nonzero actual receiver tap to $a$.
This is a local raw feasibility example, not a
complete attached scalar rule or a tableau of any
claimed global order. No future physical row is asserted.

## Replay

With Python/SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
