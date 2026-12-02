# A distinct-clock half-trapezoid twelve-old bank with a live ninth row

This is a complete **twelve-row old donor bank**, not a Runge–Kutta
method with output weights or a width-twenty order-fourteen result.
It is an alternate stage topology for a degree-seven 12+8 fold.
All twelve physical clocks are distinct. Its cubic discrepancy is
live on seven different labels, and the new mark appears at size
six, not at size five as in the two-anchor dirty co-site banks.

The physical clocks in chronological order are

$$
 0,\ 2/3,\ 2/5,\ 4/5,\ 2/7,\ 4/7,\ 6/7,\ 1,\ 14/15,\ 1/8,\ 1/3,\ 9/10.
$$

The five literal scalar evaluation rows through rooted size seven
are rows $1,8,10,11,12$. Rows $1,8$ are pure through eight as well.
The exact replay checks all 200 original rooted profiles through
size eight and the full square old feature rank. No new rows,
output masses, or late marked identities are asserted.

## Eight literal rows

Use the first four branches of the
[half-terminal trapezoid construction](../dirk13-twenty-two-half-trapezoid/README.md).
They share only the true zero row. For $m=0,1,2,3$ their uniform
steps are $a_m=2/(2m+1)$; branch $m$ has $m$ consecutive physical
trapezoid rows at $j a_m$, $1\le j\le m$. Each such row has the
ordinary cumulative trapezoid taps $a_m/2$ on the origin and self,
and $a_m$ on each strictly earlier same-branch coordinate.
All cross-branch taps are zero.

At the eighth row, physically at $1$, take the four extrapolation
coefficients $\lambda_m$ that evaluate a polynomial of degree at most
three at zero from its values at $a_m^2$. Its origin tap is
$\sum_m\lambda_m a_m/2$, and its branch $m$ taps are
$\lambda_m a_m$ at each of the branch's physical rows, with actual
self zero. The literal taps are

$$
 (841/11520,\ 243/2560,\ -3125/4608,\ -3125/4608,\
   16807/23040,\ 16807/23040,\ 16807/23040,\ 0).
$$

Set $h=Ac^2-c^3/3$ and $g=6A(ch)-2c^2h$. At a branch coordinate
with step square $s=a_m^2$ one has $h=cs/6,\ g=cs^2/6$.
At the origin and row eight both are zero. The following actual
table of ten inputs is checked, at an arbitrary row's labels
$(x,h,g)$; $J=\int_0^x$ in the original clock.

| Physical input | Actual prescribed row action |
| --- | --- |
| $1,c$ | $x,\ x^2/2$ |
| $c^2,c^3$ | $x^3/3+h,\ x^4/4+3xh/2$ |
| $c^4,c^5$ | $x^5/5+2x^2h-g/5,\ x^6/6+5x^3h/2-xg/2$ |
| $h,ch$ | $xh/2,\ x^2h/3+g/6$ |
| $c^2h,g$ | $x^3h/4+xg/4,\ xg/2$ |

It follows from the actual roots that, writing $F_j$ for the
span of stage-profile discrepancies through size $j$,

$$
 F_5=hP_1,\qquad F_6=hP_2+\mathbb Rg,\qquad
 F_7=hP_3+gP_1 ,
$$

with ranks $2,4,5$. In particular the real ninth cannot evade
the original through-seven targets if it preserves those ranks:
restriction of its putative $F_7$ to the first eight coordinates
would be injective. The discrepancies of each scalar input in the
table and the corresponding marked unary outputs are in $F_7$.
The table's identities, checked on all eight rows, therefore
extend under the same rank hypothesis. This argument does not
interpolate a nominal, unmeasured height.

## The actual ninth, with a nonzero self

On the first eight physical coordinates, the ten evaluation
features $P_5,hP_2,g$ have rank eight. For a pair of basis
relations their scalar parts are

$$
 p=\frac{x(x-1)(35x^3-60x^2+30x-4)}{105},
 \qquad q=-\frac{8x(x-1)^2(7x^2-6x+1)}{21}.
$$

A pure ninth at a different clock would require that the new
self's two evaluations $(p,q)$ and the two readouts $(Jp,Jq)$
are proportional. The exact determinant is

$$
 pJq-qJp=\frac{4}{6615}\,x^4(x-1)^4(7x^2-7x+2),
$$

nonzero off the two original endpoints. Thus an additional
distinct pure row cannot occur *before* the new dirty ninth.

The old rank-five space has two further true identities. Put

$$
 R(x)=8/35-12x/7+24x^2/7-2x^3,\qquad p_* =22/35.
$$

They are $(c-p_*)g=hR(c)$ and $h^2=cg/6$. The second square
is genuinely in $F_7$: expand the tree with two size-three
corolla children and remove its pure profile and the available
clock pad of $h$. All the terms of the first identity belong
to $F_7$ by the original clock pads. Thus both identities
persist under the rank hypothesis, and $R(p_*)=384/42875$.
If $h=0$, these identities force $g=0$, also at their polar
clock since $p_*\ne0$. If $h\ne0$, the polar is impossible
and the real square identity gives the original pair

$$
 s=R(x)/(x-p_*), \qquad h=xs/6,\qquad g=xs^2/6.
$$

Evaluate the **full** two old feature relations at this
prospective self, calling the resulting ordered pair $E$.
Use the whole literal table above to compute the two required
readouts $U$. Their necessary determinant has the exact
factorization

$$
 E_0 U_1-E_1 U_0=
 -\frac{(15x-14)x^2
  (3x-2)^2(5x-2)^2(5x-4)^2(7x-2)^2(7x-4)^2(7x-6)^2}
 {13230(35x-22)^4}.
$$

At any previous live clock the rank identities prescribe the
old $(h,g)$, hence the row's feature evaluation would be an alias,
not another independent decoder coordinate. The only remaining
choice is $x=14/15$. It gives
$h=-56/10125,\ g=448/2278125$ and the real evaluation pair
$(0,-5168/759375)$, so the actual row can be solved on its
nine available physical columns. The replay solves it and
checks **all ten original readouts**, including its nonzero
self $-1/15$. This is a new dirty row, not a shifted literal
trapezoid branch; its step-square ratio is only an exact algebraic
coordinate used in the constraints.

## Three causal new copies of the old decoder

On the first nine physical rows, the lone remaining feature
relation has scalar part $p$ above. A subsequent pure row at any
clock $y$ with $p(y)\ne0$ can use exactly the first nine physical
coordinates plus its own self: its square feature system then
has rank ten. Solve actions $J P_5$ and zero on $hP_2,g$.
There are no taps to the earlier added pure copies in this
literal fixture. Thus the three added quiet clocks can move
independently at the old-only level, in particular at the
listed exact rational choices. No late condition is used.

For the twelve-row bank, the square $P_7+F_6$ is invertible,
so its first eight inverse coordinates define the genuine
degree-seven scalar decoder. Evaluation of this decoder at
each of the five copy clocks is the literal physical coordinate
on **every** old input, checked on all columns. The original
$\rho_6=Ac^6-c^7/7$ is zero on the two endpoint copies and
nonzero at each of the other three. Literal old ranks of
$F_7$, $F_7+cF_7$ and $F_7+cF_7+c^2F_7$ are $5,6,7$;
the actual $F_8$ rank is eight. These are old-only structural
data. Later scalar attachment, weight assignment, and ordinary
order fourteen are separate problems.

## Standalone replay

Requires Python and SymPy only. The arithmetic does not import
the linked half-trapezoid example. It checks the true rows, both
contact determinants, and the rooted census without floating point.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
