# Two-ended physical chronology cuts in the five-carrier Jacobi chart

**Result.** In the maximal all-live nonhalf \(N=5\) carrier-clock
chart, the sole carrier pair wholly within the prefix cannot finish
before the second nonzero active clean row. Nor can any carrier pair
lie wholly after the last active early clean row. These are actual
physical chronology exclusions over characteristic-zero fields, real
in particular. The remaining \(N=5\) schedules satisfy a shared
two-residue gate below; they are not excluded here.

## 1. Exact physical inputs

Use the [low-carrier clean Jacobi schedule](../ERK11-LOW-CARRIER-CLEAN-JACOBI-SCHEDULE.md)
and [actual adjoint pure flags](../ERK11-ADJOINT-PURE-DUALITY.md).
In this chart there are exactly five early clean rows and seven
distinct physical clean labels including \(0,\theta,1\), with
\(\theta=1-y\ne1\); the early labels are distinct from both late
clean labels. The actual carriers form five pairs at distinct
carrier labels, with opposite ordinary weights within each pair.
Four pairs have one late carrier and one early carrier, and the
fifth pair has both copies in the prefix.

The ordinary scalar quadrature ignores those zero-mass carrier
pairs, so the seven distinct clean labels have anchored hull
\(X(X-1)(R_5+\lambda R_4)\) up to nonzero scale. Here
\[
\begin{aligned}
R_4&=42X^4-84X^3+56X^2-14X+1,\\
R_5&=132X^5-330X^4+300X^3-120X^2+20X-1.
\end{aligned}
\]
This exact Jacobi schedule is an inherited premise, not a fit to
approximate roots. The adjective *active* below means \(U\ne0\)
on a physical clean row, where \(U\) is the grade-two clean selector
with model \(Q=2(t-2)(1-X)^2+3y(1-X)-t y^2\).
Suitably many early active rows exist by prefix separation; the
origin is active by the double-primitive argument in the
[five-label proof](../erk11-nonhalf-five-pooled-clean-closure/README.md).
The late clean rows \(\theta,1\) are active too.

Let \(r,s\) be the first and second nonzero active early clean
clocks in physical order, and \(v\) the last active early clean clock.
Write \(I_j(x)=\int_0^x X^jQ(X)dX\) and \(J_j=I_j(1)-I_j\).
The actual \(A(CU)\) at \(r\) is zero by support, giving
\(I_1(r)=0\) from clean grade-four exactness.
The inherited tail normalization gives
\(\int_\theta^1(1-X)Q(X)dX=0\).

## 2. Forward chronology cut

Suppose both copies of the internal prefix carrier pair occur
before the second active clean clock \(s\).
The pure grade-five residual
\[
               h=A((C-r)CU)-(I_2-rI_1)(C)
\]
then has equal numerical values at both copies. Indeed its actual
\(A\)-input is zero on every earlier carrier, and the only
possible earlier active clean donor clocks are \(0,r\),
where the masked input is also zero. The primitive model has
the same value at both paired clocks.

The four directions \(\delta K[X]_{\le3}\) are independent
on the five carrier labels. Their values and the scalar stage
models already coincide within each pair. If \(h\) were outside
that span, it would supply the only additional \(F_5\) direction
(\(\dim F_5=5\)). Its observed equality would then make the two
literal prefix rows numerically indistinguishable on \(E_5\),
contrary to prefix density. Hence \(h\in\delta K[X]_{\le3}\)
and is zero on every clean row. At \(r,s\) the actual
\(A\)-input is zero by the same support argument, so
\(I_2(r)=0\) and \(I_2(s)-r I_1(s)=0\).
The cleared double-primitive identities from the
[early-repeat proof](../erk11-nonhalf-five-clean-early-repeat/README.md)
give
\[
 Q\propto X^2-\frac65 r X+\frac3{10}r^2,\qquad s=3r/4 .
\]
In particular the profile here would have true degree two.
The reflected tail moment converts to
\[
 M(r,y)=15y^2+(24r-40)y+9r^2-36r+30=0 .
\]

Both \(r,3r/4\) and the distinct late \(\theta=1-y\)
are nonendpoint roots of the clean Jacobi pencil.
Their necessary cleared calibrations are
\[
\begin{aligned}
 V(r)&=R_5(r)R_4(3r/4)-R_4(r)R_5(3r/4)=0,\\
 G(r,y)&=R_5(1-y)R_4(r)-R_4(1-y)R_5(r)=0 .
\end{aligned}
\]
The exact \(r\)-polynomials \(V\) and
\(\operatorname{Res}_y(G,M)\) have degrees 9 and 17 and gcd 1.
No moment, node difference, Jacobi value, or specialized
resultant leading term is canceled. This rules out the proposed
physical ordering.

## 3. Backward chronology without reverse-order assumptions

Define \(W=(C-\theta)(C-1)U\), of grade four, and let \(g\) be
\(A^*W\) minus its model backward primitive.
For \(e\in E_5\), \(\langle e,A^*W\rangle_b=\langle Ae,W\rangle_b\)
has a paid read at grades six plus four, whose scalar model,
after exchanging integrals, is precisely the backward primitive
paired with \(e\). Thus \(g\perp E_5\), with no claim \(g\in F_5\)
or that the reversed method has any rooted order.

For each carrier pair of weight \(b,-b\) and label \(c\) its
weighted difference \(b\delta(c)(g_+-g_-)\) participates in
four zero scalar moments, from \(\langle g,\delta C^j\rangle_b=0\)
for \(j=0,\ldots,3\). On the five distinct carrier labels these
loads are proportional to the unique barycentric row, whose
five coordinates are nonzero. Therefore if \(g\) has equal
values at even one pair, all five pairs have equal values.
Their contributions then cancel separately in all six
\(\langle g,C^j\rangle_b=0\), \(j=0,\ldots,5\).
On the seven distinct physical clean labels, the remaining
weighted values again form a one-dimensional barycentric row,
and the endpoint value \(g(1)=0\) from strictness kills it.
Thus \(g\) is zero on every actual clean row.

If any carrier pair lies wholly after the last early active
clean row, \(g\) is equal at its copies: the only future active
clean labels are \(\theta,1\), both masked by \(W\).
At \(\theta\) the zero clean residual gives
\(\int_\theta^1(1-X)^2Q(X)dX=0\), using
\(\int_\theta^1(1-X)Q(X)dX=0\) and
\((X-\theta)(X-1)=(1-X)^2-y(1-X)\).
At \(v\) the same actual future masking gives
\(\int_v^1 (X-\theta)(X-1)Q(X)dX=0\).
In reflected scalar coordinate \(Z=1-X\), the first
nonorigin active clock is \(y\), the second is \(1-v\);
the same double-primitive identities give
\[
 Q(1-Z)\propto Z^2-\frac65 y Z+\frac3{10}y^2,\qquad
 1-v=3y/4.
\]
(The original normalized profile would have \(t=3/4\).)
The true forward earliest moment \(I_1(r)=0\) now gives
\(M(y,r)=0\). Reflection sends the clean Jacobi pencil
to \(\langle R_4,R_5\rangle\) again (even \(R_4\), odd \(R_5\)
about \(1/2\)). The three distinct reflected clock roots
\(y,3y/4,1-r\) obey the same two calibrations in swapped widths,
contradicting the same gcd.
Consequently every early carrier with a tail partner must
precede the last active early clean. The internal prefix pair
cannot have both copies after it.

## 4. A further scalar entrance on the remaining schedules

For the genuinely quadratic profile, write \(f=A(C^2U)-I_2(C)\)
and \(g=A^*(C^2U)-J_2(C)\) here.
As above their weighted carrier differences, after multiplication
by \(\delta(c)\), are each proportional to the same carrier
barycentric row. Thus for any scalar polynomial \(P\) of degree
at most five, the carrier part of \(\langle h,P(C)\rangle_b\)
for \(h=f\) or \(g\) is a scalar multiple of the **same**
functional
\[
 {\cal L}(P)=\sum_{c\ {\rm carrier\ label}}
                  \frac{P(c)}{Q(c) H_C'(c)} ,
\]
where \(H_C\) is the hull of the five carrier labels.
Indeed the carrier contributions of each pair are the stage
difference times its first weight. Dividing \(P\) by \(Q\),
the quotient has degree at most three, killed by the carrier
barycentric row. So \({\cal L}\) factors through the affine
remainder modulo \(Q\).

Let \(H_7\) be the monic clean hull and
\(K(X)=\int_0^1(H_7(Z)-H_7(X))/(Z-X)\,dZ\).
The clean ordinary weights give
\(b_i H_7'(c_i)=K(c_i)\).
Because \(f(0)=0\), the six-node Lagrange test
\(H_7/(X(X-i))\), at a selected nonorigin clean clock \(i\),
gives a two-component **remainder row** modulo \(Q\),
with right side \(K(i) f(i)/i\).
Use \(i=r,s\). Similarly \(g(1)=0\) gives the remainder
rows \(H_7/((X-1)(X-j))\), with right side
\(K(j)g(j)/(j-1)\), for \(j=\theta,v\).
These tests have degree five and their mixed annihilations are
paid. The four needed residual values are known from actual early
and late donor support as in the seven-site flags.

The two resulting two-by-two systems have the same unknown
functional direction \(({\cal L}(1),{\cal L}(X))\), each with
its own scalar factor. Hence the determinant of their two
adjugate-times-right-side columns is zero. This is a
pivot-free necessary gate: it remains valid if either matrix
drops rank, including clean/virtual contact. Only actual
nonendpoint differences in the right sides were divided out.
It is a concrete entrance for the remaining Jacobi chronology;
its elimination is not claimed here.

The earliest equation for \(t\) can be solved off its single
exception \(r=y=3/4\). At that exceptional pair the exact
Jacobi cross \(G(3/4,3/4)=-133/16384\ne0\) already excludes it.

## Replay

Run `python replay.py` with `python-flint==0.9.0`; `--emit`
regenerates the modular witness. Stock Lean checks the scalar
cross, adjugate, and independent degree-retaining Bézout.
The actual support and rooted-grade arguments are mathematical.
