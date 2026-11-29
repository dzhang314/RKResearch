# A repeat before the third distinct clean label is impossible

**Result.** In the five-clean \(N=10\) nonhalf endpoint chart, suppose
there are exactly four distinct active clean prefix labels. If a label
repeats physically before the third distinct label is reached, that
branch is impossible over characteristic zero. The repeated label in
this branch is the origin or the first nonzero clean clock.
No separation from either late clean clock is assumed.
Later repeats and the general five-clean chart are not covered.

## Literal early repeat and the double primitive

Continue the [literal ten-carrier trace chart](../erk11-nonhalf-five-clean-carrier-quotient/README.md).
The grade-two clean selector \(U\) has scalar model
\(Q=2(t-2)(1-X)^2+3y(1-X)-ty^2\), and \(y=1-\theta\ne0\).
It vanishes on all carriers. The four distinct active early labels
include origin, and a repetition uses the fifth physical clean
prefix slot. Thus all five slots are active.
Their distinct labels in the order of first appearance are
\(0,r,s,u\) with \(r,s,u\ne0\), mutually distinct.
Write \(I_j(x)=\int_0^x X^jQ(X)\,dX\).

The primitive \(A(CU)\) is exact at a clean row (grade four),
and gives \(I_1(r)=0\) from earliest chronological support.
Consider \(f=A(C^2U)-I_2(C)\in F_5\).
At the two copies of a repeated clock in this branch, all preceding
active donor clocks are in \(\{0,r\}\) (or just \(0\) if the repeat
precedes \(r\)). Hence \(A(C^2U)=r A(CU)\) on those particular rows.
They have the same clock so \(f\) has equal values at the copies.

The four pure directions \(\delta K[X]_{\le3}\) are independent
and zero on all clean slots. The full \(F_5\) has dimension five.
If \(f\) were not in their span, every pure stage vector of grade
at most five would have the same value on the two copies; scalar
models are equal there too. This would make the two rows
numerically indistinguishable on \(E_5\) inside the literal full
prefix, impossible. Thus \(f\in\delta K[X]_{\le3}\) and vanishes
at **every** clean row.
In particular \(I_2(r)=0\) because \(A(C^2U)=0\) at \(r\).

Writing \(Q=q_2X^2+q_1X+q_0\), the two primitive equations and
\(r\ne0\) give
\[
                  q_1=-\frac65q_2r,\qquad
                  q_0=\frac3{10}q_2r^2.
\]
Here \(q_2\ne0\), since otherwise \(Q=0\). At the first occurrence
of \(s\), the preceding active donors are again only \(0,r\),
so \(f_s=0\) implies \(r I_1(s)-I_2(s)=0\).
For \(z=s/r\), this polynomial, after removing a nonzero scalar
factor \(q_2r^5/20\), is \(-z^2(z-1)^2(4z-3)\).
Distinctness gives \(s=3r/4\).

## Exact moment projection

Put \(P(X)=X^2-6rX/5+3r^2/10\); divide the scalar model \(Q\)
by the live leading coefficient \(q_2\).
The backward tail identity \(\int_\theta^1(1-X)P(X)dX=0\)
is automatic for the normalized nonhalf polynomial, independently
of any reverse order. After removing \(y^2/60\ne0\), it is
\[
 M(r,y)=30-36r+9r^2-40y+24ry+15y^2=0 .
\]

The clean selector multiplied by the physical hull
\(X(X-r)(X-3r/4)(X-u)\) has grade six and vanishes at every
prefix row, including the repeated row, and on every late carrier.
Pairing with \((1-X)(X-\theta)X^j\), \(0\le j\le2\), is paid
through grade ten and kills the only remaining support, the two
late clean rows. With
\[
 m_j=\int_0^1 X^j (X-r)(X-3r/4)X(1-X)(X-\theta)P(X)dX ,
\]
the paid equations are \(m_{j+1}=u m_j\) for \(j=0,1,2\).
In particular the three Hankel minors \(m_0m_2-m_1^2\),
\(m_0m_3-m_1m_2\), \(m_1m_3-m_2^2\) vanish without dividing
by any moment. The padded projections of \(M\) with each
of these minors have degree twenty in both coordinates.
In either coordinate the first two primitive projected polynomials
already have gcd 1, independently confirmed by modular Bézout
identities that preserve leading degrees. A finite common root
would force the padded resultant to vanish even on a specialized
degree drop, so these projections exclude the entire stated branch.

## What remains

If the repeat does not come until the third distinct active label
has been reached, its preceding donor labels need not be confined
to \(0,r\), so equality of \(f\) at the copies need not hold.
Early–late scalar coincidences without an early repeat are likewise
not treated by this argument. The usual real 17–18 stage bound
is unchanged.

Run `python replay.py` with `python-flint==0.9.0` and assertions
enabled. `--emit` regenerates the modular arithmetic Lean module.
The second Lean file checks the cleared scalar factorization
and no-pivot minor implications, not the full tableau framework.
