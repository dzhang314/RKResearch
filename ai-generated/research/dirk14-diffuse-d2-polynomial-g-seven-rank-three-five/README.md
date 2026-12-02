# Five genuine rank-three rows with a degree-seven polynomial G

This is a new low-rank positive **scalar plus five-row** prefix, not an
order-fourteen tableau. It uses the live all-distinct eight-old,
twelve-new budget, with an actual scalar rule exact through degree
fifteen and first pure scalar failure at degree sixteen. The actual
first five rows use a constant \(G\) numerator and three independent
marked clock pads. Old physical bank checks are included.
No sixth, high old mark, actual restore or narrower bound is claimed.

## A globally viable scalar rule for the polynomial shadow

Let \(J_7\) be monic orthogonal for \(X(1-X)\,dX\) on \([0,1]\).
It has the exact root \(b=1/2\) by symmetry; set \(m=J_7/(X-b)\),
monic of degree six. Use old weighted scalar sites \(1,b\),
the physical reverse origin \(0\), and eleven nonzero proper new
sites with monic hull \(\Phi\). Put \(R=X(X-1)(X-b)\).
We seek actual cardinal contacts \(I_i m(X_i)=\Theta\) on the
eleven proper sites, with \(I_i=\int R\Phi/(X-X_i)\) and live
\(\Theta\). The normalized \(G\) height then is a constant multiple
of the real degree-seven polynomial \(Xm(X)\).

The same elementary
[cardinal residue argument](../dirk14-diffuse-d2-polynomial-g-six-scalar-cap/README.md)
now divides \(f\in P_{10}\) by \(m\) with quotient in \(P_4\)
and remainder in \(P_5\). Quotients integrate to zero against
\(Rm=-X(1-X)J_7\). For the remainder the exact contact is equivalent
to \(\Phi(\alpha)=\Theta/(J_7'(\alpha)v_\alpha)\) at all six simple
real roots \(\alpha\) of \(m\), with \(v_\alpha>0\) the corresponding
Gaussian weights. Indeed the proper-site barycentric sum for the
remainder is minus the sum at the six simple poles of \(m\),
and the seven-node Gaussian rule integrates the same remainder
against \(R\). All six evaluations at the poles are independent.

The polynomial
\[
 W(Z)=\int_0^1 X(1-X)\frac{J_7(X)-J_7(Z)}{X-Z}\,dX
\]
has the desired denominator \(J_7'(\alpha)v_\alpha\).
The exact rational inverse \(q=W^{-1}\bmod m\) is computed and
verified. We choose five **physical** proper sites in advance,
including the first-forward null \(X_*=1/10\). Their monic hull
is \(H_5\), coprime to \(m\). Let \(e=(q/H_5)\bmod m\).
Then
\[
                       \Phi=H_5(m+\Theta e)
\]
satisfies all six pole congruences and has the five requested
sites exactly, not approximately. For \(\Theta=10^{-14}\) the
six remaining roots are certified distinct real and simple.
All fourteen scalar sites are separated by \(>.037\), their signed
weights are individually live, and all original cofactor divisions
are guarded.

In this pure \(J_7\) choice scalar moments **extend further**.
For \(k\le2\), divide \(\Phi X^k\) by \(m\).
The remainder contributes zero against \(R\) by the pole formula
and the leading barycentric sum of \(X^k\) on the six poles.
Equivalently \(\int R(H_5e)X^k=0\):
the degree with the \(X-b\) factor is at most thirteen,
and the Gaussian values give
\(-\sum_\alpha \alpha^k/m'(\alpha)=0\).
The term \(-\int X(1-X)J_7H_5X^k\) is zero for \(k=0,1\);
for \(k=2\) it is the strict negative squared norm of \(J_7\),
since \(H_5X^2\) is monic degree seven.
Thus \(L=R\Phi\) has \(\int L=\int XL=0\) and
\(\int X^2L=-\|J_7\|^2<0\). The original cardinal rule
is exact through degree fifteen, and its degree-sixteen defect
is \(+\|J_7\|^2>0\). This does not assert extra **rooted** order.

## Literal first five and the true low rank

Take the reverse chronology
\[
                     0,\quad p=1/5,\quad r,\quad 1-r,\quad 4/5,
 \qquad r\in(.72016,.72019).
\]
The simple real \(r\) is a root of
\(8125r^4-16250r^3+10075r^2-1950r+63\).
Those are the four prescribed proper sites besides \(X_*\).
The checker proves the three original fourth and fifth
marked residuals share this factor, with no polar denominator,
and isolates the selected embedding by exact strict signs.
There is a simpler explanation for the common factor:
all four sites lie on the same exact level \(m(X)=m(p)\),
since \(m(X)-m(p)\) is a nonzero constant times
\((X-p)(X-4/5)\) times the displayed quartic.

Normalize \(g(X)=p^2Xm(X)/(6m(p))\). This is genuinely degree seven,
but on the five **actual early input coordinates**, including
the origin, \(g(X)=X/150\). The scalar transpose defects are
\(gP_j\), with \(P_0=P_1=0,\ P_2=1\).
The actual \(P_3\) is fitted affine on the first two proper
defects, and \(P_4\) quadratic on the first three. Solve the
literal scalar squares on each current prefix of distinct donors.
They yield all 25 original scalar comparisons exactly. In
particular the true \(G=D_2\) and \(YG\) inputs equal
\(b_{\rm late}X/150\) and \(b_{\rm late}X^2/150\) on the current
donors. Their original raw action ratios are \(X/2\) and
\(X^2/3+1/150\) relative to \(g\), by the scalar \(X\) and \(X^2\)
conditions. Thus \(G,YG,H,D_3\) are on the true rank-two
grade-ten flag and their images are in the three actual
grade-nine clock pads \(G,YG,Y^2G\). The scalar \(D_4\) is
also in those pads. The three pads are independent by the
four distinct nonzero proper contacts and individually live
\(g\) and weights. No fourth independent grade-nine axis
is required for these checked comparisons.

The executable rebinds the actual signed cardinal weights to
the original raw triangle, and checks all scalar and original
graded components separately. These enclosures corroborate the
exact moment, field and interpolation identities above.
The canonical old \(a=9/5,s=1/2\) bank is checked with its
actual old dirty root in \((1.385,1.390)\), all 72 original
component reads, 200 rooted profiles, rank and ten eligible
restore-divisor checks. No future actual restore is invoked.

Requires Python 3, SymPy and python-flint, with three
canonical old sources pinned in the literal replay.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B identities.py | diff -u exact_expected.txt -
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
