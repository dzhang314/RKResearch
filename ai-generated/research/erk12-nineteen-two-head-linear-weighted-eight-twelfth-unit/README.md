# The weighted primitive also rules out the unit at physical 12

**Result.** In the protected real strict nineteen-stage ordinary
order-twelve nonneutral \((r,q)=(2,3)\) nonzero-linear-marker
chart with noninvariant rank-seventeen \(E_8\), a numerical unit
cannot occur at physical12. Moreover at most one of the four
genuine weighted order-eight monomial scores at physical14
can be zero. This covers every earlier redundancy placement
\(j=15,16,17\); the ordinary real stage interval is unchanged.

Use the literal weighted decoder and normalized notation of the
[weighted one-source theorem](../erk12-nineteen-two-head-linear-weighted-eight-one-source-veto/README.md).
The actual reverse retained detector clocks \(1,t,P,Q,X\)
are distinct; physical \(14,13,12\) give \(P,Q,X\).
Both \(P,Q\ne0\) and \(A_{14,13}\ne0\) have already been
proved there.
Write \(p_n(y)\) for the affine interpolation of
\(1,\psi t^n\) at \(1,t\), and \(T_z(y^n)=f_z z^n-p_n(z)\)
for the true normalized decoder read at a detector \(z\).
Let \(L(y)=(y-1)(y-t)\), \(\kappa(y)=P L(y)/L(P)\).
The actual primitive at physical13 is
\[
 Q T_Q(y^n)=[(n+1)a+\kappa(Q)]T_P(y^n),\qquad
 a=s_{0,14}(A/u)_{14,13}/s_{0,13}\ne0.                         \tag{1}
\]
All slots and coefficients here are original; no shorter
ordinary-order tableau is assumed.

Suppose \(X=0\). The actual remaining geometry from the
one-source theorem is that exactly the two decoders
\(\lambda_1,\lambda_4\) vanish at 14; by (1) they both
vanish at 13 as well. To recall its logical inputs:
eliminating the physical13 read in the unit's primitive
gives a quadratic in \(n+1\) with nonzero constant
\(\kappa(0)\) on each nonzero 14-read, so at least two
14-reads vanish. A consecutive pair is impossible by
the true clock-mark primitive, and a gap-two pair would
yield the same contradiction after the zeros descend
one nonunit column. Thus only \(1,4\) can remain;
in particular \(T_P(y^3)\ne0\).

Let \(r=\psi t\), \(d=t-1\), and
\(B(y)=(r-1)y+rt-1\).
The two exact interpolation factorizations are
\[
 \begin{aligned}
 d[y^3 p_1(y)-p_4(y)] &= L(y)[\,y B(y)+rt^2-1\,],\\
 d[y^2 p_1(y)-p_3(y)] &= L(y)B(y).
 \end{aligned}
\]
At \(z=P,Q\) the \(\lambda_1,\lambda_4\) zeros say
\(f_z z=p_1(z),\ f_z z^4=p_4(z)\).
Since \(P,Q\ne0\), the first identity above gives
\(P B(P)=Q B(Q)=1-rt^2\).
The second now says
\(T_z(y^3)=L(z)B(z)/d\) at both \(P,Q\).
Consequently \(Q T_Q(y^3)=\kappa(Q)T_P(y^3)\).
But the true \(n=3\) instance of (1) implies
\(4aT_P(y^3)=0\), impossible.
Hence \(X\ne0\). This uses neither a real-sign
comparison nor an additional polynomial denominator.

Finally suppose a pair of indices \(j<k\) had
zero physical14 reads in the original chart.
Each corresponding true monomial primitive then has
zero rank-one correction, so strictness in columns
13 and 12, whose clocks are nonunit, makes both
weights zero on those columns as well.
The polynomial \(y^{k-j}p_j(y)-p_k(y)\) now has
five distinct roots \(1,t,P,Q,X\) in degree at most
four. It vanishes identically, so
\(\lambda_k=\lambda_j(Y/u)^{k-j}\) as full actual rows.
Thus the nonzero \(\lambda_k\) vanishes at every unit
but satisfies the exact strict primitive
\(\lambda_k(A/u)=\lambda_k(Y/u)/(k+1)\).
Its latest nonzero coefficient contradicts this
identity as before. This proves the claimed
four-density nonvanishing restriction.

[replay.py](replay.py) checks the two exact interpolation
identities; the grades and chronology are written.
There is no native Lean claim.
