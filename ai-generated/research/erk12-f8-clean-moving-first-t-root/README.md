# A real exterior shared t pays the two actual independent clean-twin receiving gates

This is a moving continuation of the
[dirty-active clean twin prefix](../erk12-f8-clean-moving-ranktwo-prefix).
It differs from the
[fixed local s,u obstruction](../erk12-f8-clean-moving-ranktwo-first-t-veto):
local \(s=1/2\) is kept, while \(u\)
and the placement of the actual shared
\(t\) move.
The literal chronological early order is
\[
                        p_1,\ s,\ u,\ p_2,\ t .
\]
These are actual five distinct stages
(\(p_1,p_2\) have the same clock).
Both \(p\) copies are true through cubic
and both genuine earlier \(s,u\) taps
into \(p_2\) are live.
Do not sort these stages by physical clock:
the actual \(t\) here is exterior.
**This is only a first-shared-\(t\)
prefix, not order twelve**.
The next shared reader and the full
higher rooted conditions are not
checked by this packet.

## The exact equations and real isolation

Work in local \(p=1\) units for the
true early arithmetic, retaining the
actual \(\tau=1/p_{\rm phys}\)
that makes the physical leaf \(1-Y/\tau\).
Let the three unknowns be
\((u,\delta_u,t_{\rm phys})\),
where \(\delta_u\) is the actual
weighted \(u\) coefficient in the
highest normalized early primitive.
The two true linear early conditions
determine \(w_p,w_u\), as in the
original prefix packet. At their exact
solution \(\tau\) is the genuine ratio
of the two pure endpoint moments,
not a separate fitted clock.
The first nonlinear equation in
this packet is the **original**
dirty coupling after those two
linear equations. The actual three
early raw taps \(g,k,\beta\) recover
algebraically from these quantities.

For the scalar nodal polynomial,
the two actual degree-eleven moments
and two true dirty cofactor ratios
solve four affine coefficients of
the monic-equivalent quartic \(Q_4\),
after including the actual \(t_{\rm phys}\)
in the nodal factor.
The solve uses shifted Legendre
coordinates merely to improve
conditioning. It enforces all
four original equations exactly.
The remaining two nonlinear equations
are the original shared-\(t\) cofactor
interpolation on the two genuine
\(\ker\chi\) inputs:
\(Y^2(Y-1)(Y-t)\) and the exposed
quadratic \(f_0\) on \(0,1,t\).
They use the two **forced original**
\(t\gets s,u\) coefficients from the
actual cubic moments.
The apparent third kernel test
\(Y(Y-1)(Y-t)\) is the literal
absent \(r\)-cardinal identity, not
an extra imposed equation.

Outward automatic differentiation
certifies the actual exact rational
3D cube of radius \(10^{-65}\)
about the recorded center:
\[
 (u,\delta_u,t_{\rm phys})\approx
 (-2.098333075935915,\ -.01167027103658822,\
 1.258745920996604).
\]
The preconditioned center displacement
is \(<10^{-98}\), and its sup-norm
contraction is \(<10^{-39}\)
over that entire cube, with every
division guarded.
Consequently there is a unique exact
real root in that cube.
The actual physical \(\tau\approx-2.1601676317\)
gives early physical clocks
\(p\approx-.4629270365,\ s\approx-.2314635182,\
u_{\rm phys}\approx.9713751123\).
No positivity or interior assumptions
silently discard the actual branch.

The four quartic roots lie in distinct
rational brackets about
\(0.10992433625,\ 0.34322431549,\
0.62309730440,\ 0.86879449095\).
All true scalar sites are separated
by more than \(0.028\).
All ten physical cardinal
masses are certified live, with
absolute value \(>4.9\cdot10^{-6}\)
and both signs actually present.
The earlier raw \(g,k,\beta\)
and both actual \(t\gets s,u\)
coefficients are nonzero; the
large earlier \(\beta>22\)
is not replaced by a niceness
assumption.

## Original old frame and actual t split

Choose the first two quartic
roots as the actual old signed
mates \(a,b\); both are guarded.
The first original \(p_1\) row and
actual \(s,u,p_2\) prefix solve on
the true old inputs, not future
scalar observations.
The actual first-four old
\(\mathbf1,c,c^2,d\) system
has outward nonzero pivots,
and the old distinct dirty
prefix has the required
two directions.
The scalar leading/two-exposure
system is live as well.

Before literal \(t\), the
three genuine kernel tests
span \(\ker\chi\) on the
enlarged \(YP_3\):
the two pure \(B_0,B_1\)
directions and the nonzero
quadratic with exposed
two-row values.
The exact equations already
pay these three directions.
Choose a remaining genuine
power with \(\chi\ne0\),
then the **actual split**
between the two cubic-clean
\(p\) predecessors of \(t\)
pays the complementary
true \(S=T+\Lambda\chi\)
equation. This leaves the
legitimate \(s,u\) coefficients
unchanged. The checker guards
that direction and reconstructs
the actual seven physical
receiving coefficients at
\(t\), all nonzero.
The branch is therefore a
strict actual first-\(t\)
feasibility result, not just
a quotient rank test.
No later \(r\), \(H\)-adjoint
or full rooted order condition
is asserted here.

## Replay

Python 3 and python-flint.
No numerical discovery program
or other packet is required
to run the arithmetic replay.

~~~sh
set -o pipefail
python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
