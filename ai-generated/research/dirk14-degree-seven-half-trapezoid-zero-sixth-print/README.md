# Five old measured copies with zero actual sixth print

Retain the nine literal physical rows of the
[distinct-clock half-trapezoid bank](../dirk14-degree-seven-half-trapezoid-old/README.md).
Here replace its last three old rows so that **all five old measured
copies have zero true sixth print** $\rho_6=Ac^6-c^7/7$.
This is an actual algebraic twelve-old bank, not late scalar
attachment, a weighted RK tableau, or an order-fourteen result.
It is outside earlier exclusions that require at least one
nonzero old measured sixth print. Nonzero seventh prints and an
independent genuine grade-eight read remain present.

## The first additional pure copy

The first nine rows have rank nine on the ten physical input
features $P_5+hP_2+\mathbb Rg$. Their unique remaining feature
relation has scalar part

$$
 p(x)=x(x-1)C(x)/105,\qquad C(x)=35x^3-60x^2+30x-4.
$$

At a proposed compatible distinct pure row $x$ with $p(x)\ne0$,
its actual low actions are the pure $JP_5$ and zero on the
four nuisance inputs. They determine the ten chronological
taps on those nine rows and this row's own self. For an
arbitrary requested input $v$ on the first nine, choose a
feature representation there and let $S\in P_5$ be its scalar
part. If its value on this true new self is $v_{\rm self}$,
the full representation requires adding
$(v_{\rm self}-S(x))/p(x)$ times the old feature relation.
Its original primitive read therefore is

$$
 J S(x)+(v_{\rm self}-S(x))\,Jp(x)/p(x),
 \qquad Jf(x)=\int_0^x f(t)\,dt.
$$

This is independent of the chosen initial representation.
For $v=c^6$ the physical self is $x^6$. Subtracting the
continuous $x^7/7$ from the formula gives exactly

$$
 \rho_6(x)=\frac{x^3(x-1)^3 K(x)}{1890 C(x)},\qquad
 K(x)=1575x^4-3960x^3+3418x^2-1108x+80 .
$$

The quartic is irreducible with two real roots. Its smaller
root $y$ is in $(99/1000,1/10)$ by exact root count and signs.
It is separated from the preceding physical clocks and
coprime to the original pivot $C$. The replay solves the
actual ten taps in $\mathbb Q(y)$, checks their original
row residuals, and directly verifies zero actual $\rho_6(y)$.

## One independent grade-eight contact remains live

In the same fixed first nine rows, $d=c^3h$ is the actual
extra $F_7/F_6$ class (a genuine leaf pad). The correct
new pure evaluation of this input is zero. Applying the same
literal row-action formula to $d$ gives

$$
 (Ad)(x)=\frac{2x^3(x-1)^3(23x^2-38x+16)}{2835 C(x)} .
$$

The discriminant of the last quadratic is $-28$. Thus at a
distinct regular first additional copy, this true grade-eight
contact cannot vanish, including at either quartic root.
The row at $y$ only pays $\rho_6$ and the through-seven
budget, not purity through eight. This statement uses the
given literal first nine and does not exclude other ninth
rank choices.

## Full literal old completion and checked ranks

Use clocks $1/3,9/10$ for rows eleven and twelve. Each row
uses the first ten physical donors and its own self, with
unused earlier slots zero. The eleven-feature systems on
$P_6+hP_2+\mathbb Rg$ are square and live in $\mathbb Q(y)$.
Solve exact actions $JP_6$ and zero on all four nuisance
inputs. Both new rows, row ten at $y$, and the original
endpoint rows $1,8$ now have $\rho_6=0$ as original matrix
row identities. The complete matrix stays lower triangular,
with twelve distinct clock sums.

The exact original through-eight census has 200 trees and
ranks $(1,2,4,5,8)$ from $F_4$ through $F_8$. The ranks of
$F_7$, $F_7+cF_7$, $F_7+cF_7+c^2F_7$ are $5,6,7$;
$P_7+F_6$ has rank twelve, and all five measured rows are
literally pure through seven. The old sixth print is zero
on all its measured coordinates, but the full physical
defect $\rho_6$ is still independent of $F_7+cF_7$.
Thus its decoded polynomial $K_6=D(\rho_6)$ is in the
three-dimensional measured-hull space $BP_2$ and not in
the two earlier padded directions. The actual seventh
print at physical clock $1$ is $-17/88200$, not zero.
Neither of these higher facts is inferred from a scalar
grid fit. Further choices of new correction vectors and
weighted transpose clauses remain unpaid.

## Replay

Requires Python and SymPy and the immutable original old
bank at the linked sibling location. This is an exact field
replay, not a root approximation or a finite residue test.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
