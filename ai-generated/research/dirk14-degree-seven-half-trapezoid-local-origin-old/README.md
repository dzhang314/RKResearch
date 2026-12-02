# Exact old Jacobi contact for the half-trapezoid masked-origin normalization

This is a different actual **twelve-old donor bank** for the
width-twenty DIRK14 search. Keep the first ten physical rows of
the [zero-sixth-print bank](../dirk14-degree-seven-half-trapezoid-zero-sixth-print/README.md)
and change rows eleven and twelve. All five measured old rows
still have zero true sixth print. Their original independent
grade-eight mark $A_o d$, $d=c^3h$, now matches an explicit
degree-seven polynomial on all five old measured clocks.
No late taps, ordinary order thirteen, or improved stage bound
are asserted. The separate 20-stage exact order-twelve witness
with its different last two old rows is unchanged.

## The actual one-polynomial row-eleven constraint

Write $c$ for physical clock and $X=1-c$. On the first ten
physical old coordinates the feature columns
$P_5+hP_2+\mathbb Rg$ are square and live. For an input $v$
let $D_5(v)$ be the scalar part of its unique representation
in these columns, on just those ten actual coordinates.
Set
$Q_6(t)=t^6-D_5(c^6)(t)$, $D_d=D_5(d)$ and
$Jp(t)=\int_0^t p$. The first ten coordinates have a
single feature relation with this scalar part when $c^6$
is introduced. At a prospective eleventh pure clock $x$
with $Q_6(x)\ne0$, the exact physical action on the
eleven inputs $P_6+hP_2+\mathbb Rg$ is square: it must
integrate the scalar powers and annihilate the four
real nuisance directions. Since the physical new self
input of $d$ is zero, its unique real read is

$$
 (A_od)(x)=JD_d(x)-D_d(x)\,JQ_6(x)/Q_6(x).
$$

Let $a$ be the selected real quartic clock of row ten,
and use the fixed shifted Jacobi polynomial

$$
 S_0(c)=c(c-1)P_5^{(1,2)}(1-2c),\qquad
 S(c)=S_0(c)\frac{(A_od)(a)}{S_0(a)} .
$$

Both scale factors are nonzero. Exact integration gives
$\int_0^1 (1-c)^j S(c)\,dc=0$ for $1\le j\le5$, and
$\int_0^1 S(c)\,dc\ne0$. In $X$ this is the ordinary
Jacobi rule with positive weight $X^2(1-X)$, with
the extra factor $X(X-1)$ absorbed into $S_0$.

The actual row-eleven condition is
$Q_6(J D_d-S)-D_d JQ_6=0$. Removing only gcd factors
with the explicitly guarded $Q_6$ leaves a degree-seven
polynomial over the earlier quartic field. Opposite strict
outward rational signs certify a root in $(.87,.88)$.
The replay narrows this bracket and keeps $Q_6$ and every
chronological distinctness guard on the full bracket.
The rational norm is irreducible of degree 28 and has
exactly one real root there. Its penultimate subresultant
is linear in $a$, with nonzero coefficient by exact
coprimality. The actual real tuple therefore consists
of that unique norm root and its recovered prior quartic
coordinate, not another real embedding of the old bank.

## Verification on the literal new old rows

Solve the actual eleventh row on its eleven chronological
donors; it integrates $P_6$, kills $F_6$, and satisfies
$(A_od)(x)=S(x)$ exactly in the real norm field.
At the twelfth clock $1/3$, solve on the twelve physical
columns of $P_6+F_7$, imposing the same low primitive,
annihilating $F_6$ and assigning the **original**
$A_od=S(1/3)$. The square pivot is live. The five
measured copies (rows $1,8,10,11,12$) now satisfy

$$
 (A_oc^6)_i=c_i^7/7,\qquad (A_od)_i=S(c_i).
$$

These are literal row tests, not moments of an
artificial clean-row interpolator. The twelve distinct
physical clocks and all 200 original rooted profiles
through eight are checked. The ranks from $F_4$ to
$F_8$ remain $(1,2,4,5,8)$; the padded $F_7$ ranks
remain $(5,6,7)$. Both the true $P_7+F_6$ decoder
and the $P_6+F_7$ feature matrix are invertible. Thus
for $D$ the degree-seven decoder killing $F_6$,
$\lambda=[c^7]D(d)$ is nonzero: its vanishing would
put $d$ in $P_6+F_6$.

## What this changes for a conditional late construction

Here is the proposed local-origin normalization, not an
assertion that the remaining reverse rows exist. Use a live
actual first reverse origin $X_0=0$, with its raw row zero,
and the physical scalar rule exact through degree twelve.
Let $u=D(d)|_{\rm new}$, and use the same actual fold as
in the [ordinary order-twelve witness](../dirk14-degree-seven-half-trapezoid-zero-sixth-order12/README.md),
with $k_6=0$. Its marked size-eight residual is

$$
 U=(JD(d)-D(A_od))|_{\rm new}-Nu+\lambda k_7 .
$$

Because the measured old $A_od$ equals $S$, the polynomial
$p=S-D(A_od)$ is in $BP_2$, for $B$ the five-copy hull.
The special target $U=p|_{\rm new}+\delta e_0$, with
$\delta=-\int S/w_0$ and $w_0$ the true live new origin
weight, gives the exact original projections

$$
 \sum_{\rm new}w_i X_i^j U_i=-\int_0^1 (1-c)^jD(A_od)(c)\,dc,
 \qquad 0\le j\le5 .
$$

For $j\ge1$ the special coordinate contributes zero,
and the Jacobi moment is zero. For $j=0$ it pays the
nonzero integral of $S$. The polynomial part is zero
at every old measured site, and the degree is within
the actual scalar rule.

Set $k_7$ pointwise from the $U$ equation, dividing
only by the genuine nonzero $\lambda$. For $j\le4$,
the paid $D_j^\top u=0$ and these moments of $U$ then
give zero complete weighted seventh print, by actual
scalar integration by parts. At $j=5$ only stage inputs
of size at most seven are needed. Their only residual is
$-\beta u$ and their degree-seven decoder coefficient is
$\beta\lambda$, where $\beta$ is the old $d$ coefficient.
Writing $\delta_7$ for the complete physical seventh
print, the fifth moment of $U$ gives the **combined** law

$$
 \lambda\left(b^\top X^5\delta_7+
       \frac7{24}(b^\top X^{13}-1/14)\right)=D_5^\top u.
$$

The scalar term here uses the leading $X^{13}$ coefficient
$7/24$ of the original expression $X^5 c^8/8-X^6 c^7/6$.
Thus the order-thirteen top pad cancels for every size-seven
profile, without imposing either side of the combined law
to be zero separately. In particular $D_5^\top u=0$ is
**not** an additional construction requirement.

The true seventh-print birth obeys
$\lambda\Gamma_7=U+Nu+R$, with $R\in BP_2$: in
$D(A_od)-JD(d)-\lambda K_7$ the leading degree-eight
terms cancel and all measured old values are zero.
The raw first reverse origin being zero implies
both $N e_0=0$ and $X e_0=0$. Therefore the nonpolynomial
localized direction does not contaminate the proper
dual tests. With $D_0=D_1=0$, sufficient remaining
weighted reverse clauses through order thirteen are

$$
\begin{aligned}
 D_2&\perp BP_4,& D_3&\perp BP_3,& D_4&\perp BP_2,\\
 M D_2&\perp BP_3,& M(XD_2)&\perp BP_2,&
 M^2D_2&\perp BP_2,& MD_3&\perp BP_2 ,
\end{aligned}
$$

where $M=N^\mathsf T$. These follow by applying the
literal pad and unary to $Z_8\subset BP_2+\mathbb R e_0$,
and comparing the intervening true $Z_9,Z_{10}$ spans
with clock/transpose tests. No scalar overlap or causal
high-marker solve is included in the old verification.

## Replay

Requires Python and SymPy and the two immutable old siblings.
The selected real fields, actual matrices, and tree checks
use exact arithmetic; the root separation uses rational
outward Horner boxes.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
