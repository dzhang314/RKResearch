# A forward mask excludes both row-nine/ten/eleven clean collisions

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart with a genuinely quadratic profile and seven distinct active
clean clocks, \(s,u,v\) cannot occupy physical rows \(9,10,11\).
The literal early placements excluded are \((r,s,u,v)=(5,9,10,11)\)
and \((6,9,10,11)\): \(r\) follows three or four earlier carriers.
The [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md)
gives \(v=c_{12}=1-ty\). The particular forward grade-five residual
is **not** assumed nonzero, and no ordinary reverse order is used.
Other collision schedules and the overall real 17–18 interval
remain open.

## 1. The forward mask is literally blank on all carriers

Set \(H=X(X-r)\), \(K=(X-\theta)(X-1)=Y(Y-y)\), \(Y=1-X\).
The literal grade-two clean selector \(U\) has model \(Q\) from
the nonhalf profile. Let \(V_2=U H(C)\) and \(V_3=(C-s)V_2\).
Here \(V_2\) has grade four and first possible clean input at
\(s\); \(V_3\) has grade five and first at \(u\).
Write \(h=A V_2\) and \(I=\mathcal I(QH)\), where
\(\mathcal I\) is the polynomial integral from 0 to \(X\).
The carrier trace of \(h\) has degree at most five by the
[degree trace law](../erk11-nonhalf-five-clean-carrier-quotient/README.md).
All six early carriers precede row 9 and hence have zero
coordinates in \(h\). Their clocks are distinct, so \(h\) is
zero on **all** ten carriers, and its actual clean support
is among \(u,v,\theta,1\).

Compare \(A V_3\) and \(A^2 V_2=A h\).
Both have grade six and vanish before \(v\):
\(h\) has no possible earlier nonzero coordinate than \(u\)
and \(V_3\) likewise starts there.
Their carrier traces have degree at most six, with the same
six distinct early zeros. Thus they are collinear on all
carriers, including either identically zero case.
Their clean supports are among \(v,\theta,1\). Their
scalar models are \((X-s)I-I_2\) and \(I_2=\mathcal I I\)
by polynomial integration by parts.

Use the moment definitions
\[
\begin{aligned}
 w_j&=\int Q H K(X-v)X^j &&(0\le j\le3),\\
 m_j&=\int I K(X-v)X^j &&(0\le j\le2),\\
 n_j&=\int I_2 K(X-v)X^j &&(j=0,1),\\
 q_j&=\int I QK X^j &&(j=0,1),\qquad B=\int I_2 QK .
\end{aligned}
\]
All scalar integrals are on \([0,1]\). The ordinary \(w_j\) are
actual two-charge reads at \(s,u\) (cost \(7+j\)) with both charges live.
Hence \(D=w_0w_2-w_1^2\ne0\); for
\(S=w_0w_3-w_1w_2,\ T=w_1w_3-w_2^2\) one has
\(s+u=S/D,\ su=T/D\).
The \(m_j=m_0 u^j\) are one-charge reads from the actual \(h\),
tested by \(K(C)(C-v)C^j\), grade at most \(3+j\).
The charge \(m_0\) need not be nonzero.

Pair the companion vectors with \(K(C)(C-v)\) and
\(C K(C)(C-v)\) (cost at most \(6+4\)), eliminating their
three clean coordinates. Carrier collinearity forces
\[
 ((u-s)m_0-n_0)n_1-((u-s)u m_0-n_1)n_0
          =(u-s)m_0(n_1-u n_0)=0 .
\]

## 2. The actual common edge pays the singular guard

The grade-four selector \(UK(C)\) kills every coordinate
except \(v\) in these two reads; both pairings cost at most ten.
At \(v\), \(A V_3\) and \(A h\) use only the common literal
edge from \(u\), with factors \(V_3(u)\) and \(h(u)\).
Since \(w_1-s w_0=b_u V_3(u)K(u)(u-v)\) is the live
ordinary isolated charge and
\(m_0=b_u h(u)K(u)(u-v)\), the shared-edge cross is
\[
 (w_1-s w_0) B-m_0(q_1-s q_0-B)=0.
\]
This remains valid at a zero edge. In particular if \(m_0=0\),
then \(m_1=m_2=B=0\). If \(m_0\ne0\), substitute \(u=m_1/m_0\),
\(s=S/D-u\); the regular equations have numerator
\[
\begin{aligned}
 G_0&=m_0m_2-m_1^2,\quad
 G_1=Dm_1^2-Sm_0m_1+Tm_0^2,\quad G_2=m_0n_1-m_1n_0,\\
 G_3&=Dm_0[w_1 B-m_0(q_1-B)]
       -(S m_0-D m_1)[w_0 B-m_0q_0].
\end{aligned}
\]

## 3. Exact projection and all real fibre guards

Reconstruct \(t=N/E\) on the live earliest denominator
\(E=6r^2-16r+12-6y^2\),
\(N=2(6r^2-16r+12)+6y(2r-3)\).
On this chart the replay scales the original \(Q\) by \(E/y\)
and \(X-v\) by \(E\), paying all denominators. This scales
both sides of the shared-edge cross equally.
If \(E=0\), the elementary border forces \(r=y=3/4\);
using original \(Q\) and \(v=1-ty\) gives exact gcd 1
in \(t\) for both regular and zero-charge lists.

On \(E\ne0\) the regular bidegrees are
\((10,10),(20,20),(10,10),(25,25)\).
The three pairwise regular projections from \(G_0\) have monic
gcds
\[
 (r-3/4)^{16}(r^2-8r/3+2)^8 R_{30}(r),\qquad
 (y-3/4)^{16}y^{16}Y_{30}(y).
\]
These degree-30 polynomials are **specific to this forward
placement**, not the older backward factors. The singular
list \(m_0,m_1,m_2,B\) instead projects only to
\((z-3/4)^4\) on each axis. The \(r\)-quadratic is strictly
positive and \(y=0\) forbidden. The exact direct equations
at \(r=3/4\) force \(y=3/4\) in both lists, violating
\(E\ne0\). Padded resultant necessities keep finite roots
even if a specialized leading degree drops.

There are six real roots of each degree-30 axis factor.
For each real \(r\) the exact gcd with the leading coefficient
of \(m_0\) in \(y\) is 1 and the \(r\) factor divides
\(\operatorname{Res}_y(m_0,m_1)\), so there is a finite
complex \(y\) root with \(m_0=m_1=0\).
Its opposite projection restricts \(y\) to the roots of
\(Y_{30}(y)(y-3/4)y\).
Across all 32 disjoint complex \(y\) boxes the directed replay
finds exactly one such candidate for each real \(r\), and it
is real. Every regular possibility matches the very same
box, excluding all six by **exactly** \(m_0=0\), not by
assuming that a power-series residual or tiny ball is zero.
The true zero-charge cases were covered separately above.

Run `python replay.py` with Python FLINT 0.9.0 and assertions
enabled. The portable Lean file checks the cleared scalar
gates, not the inherited order flag or the directed root isolation.
