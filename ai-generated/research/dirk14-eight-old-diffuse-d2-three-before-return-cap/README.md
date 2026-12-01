# Restored diffuse D2 cannot return to origin after exactly three proper clocks

Keep the real [restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
with two distinct proper old overlaps, true $D_0=D_1=0$,
nonzero pooled off $H=D_2$, and a repeated off site.
As in the [earliest return cap](../dirk14-eight-old-diffuse-d2-origin-return-cap/README.md),
there are precisely nine different off labels and exactly
one repeat: a return to the first reverse origin.
Here suppose the chronology before the return is
$0,1,r,z$ in normalized coordinates, with the three
proper labels distinct and nonzero. The overlap rows may
be placed anywhere. Ordinary order fourteen is impossible.
Later origin returns and repeat-free clocks are not claimed.

## Actual low grades and chronological liveness

The genuine restored $W_8$ has dimension four.
$H\in W_{11}$ has nonzero pooled off projection
annihilating $BP_7$; the support needs at least nine
off sites and makes all four pads $HP_3$ independent.
Hence $W_8=HP_3$, $W_9=HP_2$, $W_{10}=HP_1$,
$W_{11}=HP_0$, by padding and distinct Vandermonde
independence. The actual scalar and marked reads are
those of the literal weighted reverse rows:

$$
  \widehat A X^j=X^{j+1}/(j+1)+hT_j(X)\ (0\le j\le5),
  \qquad \widehat A(X^j h)=hR_j(X)\ (0\le j\le2).
$$

Here $h=H/w$, $T_0=T_1=0$, $T_2=1$,
$\deg T_j\le j-2$ for $j\ge3$, and
$\deg R_j\le j+1$. The grades used are
$D_j\in W_{13-j}$ and $N^\top(X^jH)\in W_{10-j}$.
We use the same symbols for the normalized clocks
and heights during the local argument: if the first
proper physical clock is $\rho\ne0$, divide clocks and
reverse row entries by $\rho$, heights by $\rho^3$.
At the end we undo this normalization.

The first origin has zero self tap and height.
The first proper row is the trapezoid and its normalized
height is $1/6$. The first three proper heights are all
live, even at old overlaps. In fact the same assertion
holds through the first **four** proper rows, if all
precede the return. At a candidate with zero height,
the actual marked reads for the first $k-1$ powers
($k\le4$ at the $k$th proper) vanish. The old zero
origin and new zero-height self contribute nothing.
Distinct Vandermonde then kills each old proper tap
times its already live height. Only origin and self
remain, and true $D_0=D_1=0$ require the trapezoid
on these two donors. Its actual cubic height is
$X^3/6\ne0$, a contradiction. The return height
$\chi$ is live because the first origin height is
zero and the grouped projection at origin is nonzero.

## Two origin contacts force a monomial

Let $C=t(t-1)(t-r)(t-z)$ and let $L\in tP_2$
interpolate the four original (pre-return) heights.
Write $Jp(v)=\int_0^v p(t)\,dt$ and
$K_3(p)(v)=[t^2]p+T_3(v)[t^3]p$ for $p\in P_3$.
Execution of the actual first mark, on each pre-return
row, gives $JL(v)+L(v)F(v)=0$ at $v=0,1,r,z$, where

$$
 F=K_3(L)-R_0=f+gt,\qquad JL+LF=kC .
$$

The quotient is constant by degree. No assumption
on $k$ or $1-g$ is needed.

For the original scalar fourth-power input, its
values on the four distinct donors equal those of
$t^4-C\in P_3$. For the original second mark $Xh$,
the input on those donors equals
$L_1=tL-\gamma C\in P_3$, $\gamma=[t^3]L$.
Both representations remain valid at the actual
return row: their values there are zero for either
physical origin copy, even though the returned
height is live. Define two quadratics

$$
 G=K_3(t^4-C)-T_4,\qquad M=R_1-K_3(L_1).
$$

At each original nonzero clock $u$, true execution
gives $JC(u)=L(u)G(u)$ and $JL_1(u)=L(u)M(u)$.
At the return the lower action on $P_3$ is
$\chi K_3(\,\cdot\,)(0)$, so the same genuine reads
give $G(0)=M(0)=0$, using $\chi\ne0$.

Integration by parts yields
$J(tL)=tJL-J(JL)$. Substituting $JL+LF=kC$ gives
the exact polynomial relation

$$
 (1-g)JL_1=(t+f)JL-[k+(1-g)\gamma]JC .
$$

At the three original nonzero clocks divide only by
their live $L(u)$. The resulting quadratic

$$
 (1-g)M+(t+f)F+[k+(1-g)\gamma]G
$$

vanishes at three distinct sites, so vanishes identically.
At zero it is $f^2$, forcing $f=0$.
The coefficient of $t$ in $JL+Lgt=kC$ now gives
$k=0$, since $C'(0)=-rz\ne0$. Thus $JL=-gtL$.
Every live coefficient of $t^m$ in $L$ requires
$g=-1/(m+1)$, so exactly one $m\in\{1,2,3\}$
is live. The height at $1$ fixes $L=t^m/6$.

## Propagation and the original positive scalar test

For $j=1,2$, on each of the five physical rows
already considered, the literal input $X^j h$
equals $X^{m+j}/6$ on all its donors. In particular
both origin entries are zero. The true scalar
and marked equations therefore give

$$
       R_j(X)=X^{j+1}/(m+j+1)+T_{m+j}(X)/6
$$

at each of $1,r,z,0$, all with nonzero physical
height at the relevant read. The degrees are at
most $j+1$, so these are polynomial identities.
If a first later proper row with clock $x\ne0$
had true height $h=x^m/6+\delta$, $\delta\ne0$,
the only discrepant coordinate in either marked
input would be the self tap. Its two genuine reads
force that self tap to equal respectively
$x/(m+2)$ and $x/(m+3)$, impossible.
Thus every nonzero clock obeys the same monomial.
This argument does not require later heights
to be live as a premise.

Return to physical $X$. On every nonzero late
clock the height is $\rho^{3-m}X^m/6$; the
origin's independent vertical height disappears
in the actual $H\perp BP_7$ test with $X B^2$.
The old weights contribute zero because all
weighted old sites are roots of $B$. Therefore

$$
    0=H^\top X B^2
      =\frac{\rho^{3-m}}6\sum b_i X_i^{m+1}B(X_i)^2
      =\frac{\rho^{3-m}}6\int_0^1 X^{m+1}B(X)^2\,dX .
$$

The polynomial degree is $m+7\le10$, within the
original $P_{13}$ scalar budget. On $(0,1)$ its
integrand is nonnegative and strictly positive
except at finitely many roots; the integral is
strictly positive. The leading nonzero factor
cannot make this zero even if $\rho<0$.
This uses positivity of the **continuous** rule,
never positivity of the signed discrete weights.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt, and check sha256sum -c SHA256SUMS.
The standalone finite checks verify the algebraic
transfer and degree/sign factors; the real
Vandermonde and positivity steps are the proof above.
