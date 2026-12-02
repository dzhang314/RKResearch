# A true early unequal-height split in the two-pair dropped-cubic chart

This is a positive exact **seven-row prefix, 70 original comparisons**.
Its last row is a second physical copy of the first proper label,
with deliberately unequal original heights at that site. The
original zero-height trapezoid is a separate physical column at a
different label, still awaiting its own return. This is not a
completed eight-row prefix, quadrature or order claim.

Use the [two-pair dropped-cubic chart](../dirk14-two-pair-dropped-cubics-six/README.md).
The separated earlier proper shape labels are \(1,1/5,z,v\), with
\(z,v=(25\mp\sqrt{30})/35\); they may be visited in either order.
Let \(M=Y(Y-1)(5Y-1)(35Y^2-50Y+17)/175\) be their monic hull
together with zero. Use the true quartic shape height
\[
 p=Y(35Y^3-60Y^2+30Y-4)/35 .
\]
Its ratio \(p(1/5)/p(1)\) is exactly the actual scalar first-two
ratio. The true fitted primitive quotients, obtained by
interpolation on the four live proper labels, are
\[
 \begin{split}
 V&=-17(Y-1)/15,\\
 W&=-(Y-1)(135Y-17)/90,\\
 K=\mathcal L M&=(Y-1)(225Y-221)/225,\\
 U&=-(Y-1)(2625Y^2-825Y+2159)/2625 .
 \end{split}
\]
Here \(r_2=\operatorname{rem}_M(Y^2p)\), and
\(U=S-\mathcal L r_2\). The executable gets these from the
primitive divisions using the actual invertible \(p/Y\)
modulo \(M/Y\). In particular \(W,K\) are quadratic, which
gives the exact original \(R_3=C_3=0\) through the actual
old \(M\) identity and \(P_5\) grade as in the predecessor.
The physical quadratic \(Q_2\) remains live.

Now repeat the **first proper** label at the seventh physical
row (not the first trapezoid's physical label). Since \(V,W,K,U\)
and the corresponding four primitives vanish at shape \(1\), an
unequal proposed height can be used there with actual self zero.
The \(P_4+g\) square on the earlier six raw columns sets its
prescribed outputs, and the fifth scalar read follows from the
true \(M\) equation. Because self is zero, the new height does
not change any of its earlier input samples. The three actual
marked inputs are represented on those donors by \(p,Yp,r_2\),
so the remaining three adjusted laws hold. The genuine unequal
\(h\) distinguishes both same-clock physical coordinates:
all scalar powers and the existing local \(g\) take exactly
equal values there, while \(h\) does not.

The replay scales all proper clocks by \(1/2\), reserving the
original trapezoid at physical label \(1\). The repeated proper
clock is therefore physical \(1/2\), a distinct numerical label.
It rebuilds all raw causal rows in exact \(\mathbb Q(\sqrt{30})\)
and checks all 70 original comparisons in both \(z,v\)
chronologies, and with two distinct later split heights.
The mathematical construction works for any live unequal split
height; no signed scalar weights are assigned here.
Any additional separated row, first-trapezoid return or order
claim is a separate obligation.

## Replay

Exact SymPy rational and quadratic-field arithmetic; no
predecessor code import.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
