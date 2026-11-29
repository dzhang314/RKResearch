# Two quadratic chronologies rejected by literal reverse masks

**Result (over the reals).** In the maximal all-live, rank-two,
nonhalf, \(N=10\) carrier-clock chart, take seven distinct active
clean clocks and a genuinely quadratic carrier profile. The last
four early clean slots \((r,s,u,v)\) cannot be physical rows
\((5,6,7,8)\) or \((5,6,7,9)\). These are exactly the placements
with at least two early carriers after \(v\) and at least three
after \(u\): there are six early carriers, and at least three of
them precede the first nonorigin clean row \(r\).

This uses the [carrier trace](../erk11-nonhalf-five-clean-carrier-quotient/README.md)
and the [nonhalf forward/adjoint flags](../erk11-nonhalf-four-clean-tail/README.md).
No premise of ordinary order for the reverse method, nonvanishing
of the particular forward grade-five residual, or scalar monotonicity
of chronological clocks is imposed. Other quadratic schedules and
the overall 17–18 interval remain open. The separate
[linear seven-clock chart](../erk11-linear-five-clean-real-fibres/README.md)
is already excluded.

## 1. The adjoint really has no carrier coordinates here

Write \(\theta=1-y\), \(Y=1-X\), and
\(Q=2(t-2)Y^2+3yY-ty^2\). All clean rows
\(0,r,s,u,v,\theta,1\) are distinct, with \(Q\ne0\) there.
The literal grade-two selector \(U\) has scalar model \(Q\)
and is zero at all ten physical carriers.
Let \(V_k=P_k(C)U\), where
\[
 P_2=(X-\theta)(X-1),\qquad P_3=P_2(X-v).
\]
These have grades at most four and five, respectively.
Write \(h_k=A^*V_k\), for the \(b\)-weighted transpose.
Strictness gives \(h_2=0\) at and after physical row \(v\),
and \(h_3=0\) at and after physical row \(u\), because the masks
kill all later clean donors. These are statements about
literal physical chronology, not numerical order.

For \(0\le j\le5-k\),
\(\langle h_k,\delta C^j\rangle_b=\langle V_k,A(\delta C^j)\rangle_b=0\):
the second input is pure, and the total grade is
\((2+k)+(3+j)\le10\). The inherited barycentric law
\(b_i\delta_i\propto1/H_{10}'(c_i)\) at the carriers converts
these into \(6-k\) vanishing leading coefficients in the
degree-nine carrier interpolant of \(h_k\). At each step one
compares the coefficient of degree nine after multiplication
by the next power of \(X\). Thus their actual carrier traces
have degrees at most five and six. Four late carriers plus
the two or three requisite early carriers give six or seven
distinct zeros respectively. Both traces vanish identically:
\(h_2\) is supported on the first four clean rows,
and \(h_3\) on the first three.

Put \(\mathcal I P(X)=\int_0^X P\) and
\(\mathcal J P(X)=\int_X^1 P\). With \(W=Q P_2\),
the weighted moment row of \(h_2\) matches
\(J=\mathcal J W\) on monomials through degree five.
That of \(h_3\) matches \(J_3=\mathcal J[(X-v)W]\) through
degree four. This is transposition of a single actual
forward primitive, followed by polynomial Fubini:
for a monomial of degree \(j\), the grade cost is
\((j+1)+(k+2)\le10\).

## 2. Exact signed two-charge and ordinary one-charge reads

Use \(H=X(X-r)\) and define the actual paid model moments
\[
 m_j=\int_0^1 J H X^j\ (0\le j\le3),\quad
 n_j=\int_0^1 J\,\mathcal I(HX^j)\ (0\le j\le2),\quad
 w_j=\int_0^1 W H X^j\ (0\le j\le4).
\]
The \(m_j\) are a signed two-charge measure at \(s,u\)
since \(H\) kills the first two clean rows in the actual
support of \(h_2\). The signed charges are allowed to vanish.
Put
\[
 D=m_0m_2-m_1^2,\quad S=m_0m_3-m_1m_2,\quad T=m_1m_3-m_2^2.
\]
Writing \(\sigma=s+u,\ \tau=su\), the two-charge identities are
\(D\sigma=S,\ D\tau=T\). In particular \(D\) is the product
of the two actual charges times \((s-u)^2\).

The paid \(h_3\) moments of \(H(X-s)X^j\), \(j=0,1\),
are zero because these monomials times the hull vanish at
each row of its actual support. Polynomial integration by
parts gives \(J_3=(X-v)J+\mathcal J J\). Set \(M_j=m_{j+1}-s m_j\)
and \(N_j=n_{j+1}-s n_j\). Then
\[
                 (v-u)M_0=N_0,\qquad N_1=u N_0,
\]
using \(M_{j+1}=u M_j\) from the two-charge support. In particular
\[
                  n_2-\sigma n_1+\tau n_0=0.                \tag{1}
\]
No moment or slope was canceled to obtain this symmetric relation.

Finally ordinary selector reads give
\[
 c_j=w_{j+2}-\sigma w_{j+1}+\tau w_j=c_0 v^j,\qquad j=0,1,2. \tag{2}
\]
Indeed the polynomial multiplier is \(P_2 H(X-s)(X-u)X^j\),
of degree \(6+j\), times grade-two \(U\), so the cost is at most
ten. The actual read sees exactly one clean slot, \(v\).
All its factors including its ordinary \(b_v\) and \(Q(v)\)
are live, so \(c_0\ne0\).

### Regular and singular algebra

If \(D\ne0\), substitute \(\sigma=S/D,\ \tau=T/D\)
and \(v=C_1/C_0\), where \(C_j=Dw_{j+2}-Sw_{j+1}+Tw_j\).
The last denominator is live by (2).
Equations (1), (2) require
\[
 L=Dn_2-Sn_1+Tn_0=0,\qquad R_0=C_0C_2-C_1^2=0.
\]
The remaining read \((v-u)M_0=N_0\) yields \(A_0+A_1s=0\),
after multiplying by \(D C_0\), with
\[
\begin{aligned}
 A_0&=D(C_1m_1-C_0n_1)-S C_0m_1+T C_0m_0,\\
 A_1&=D(-C_1m_0+C_0m_1+C_0n_0).
\end{aligned}
\]
Together with \(Ds^2-Ss+T=0\) this forces
\(R_1=D A_0^2+S A_0 A_1+T A_1^2=0\), even if \(A_1=0\).
The replay removes an exact factor \(D^2\) only in this regular case.

If \(D=0\), the physical two-charge identities imply \(S=T=0\).
In the resulting real boxes the replay will show \(m_0\ne0\);
therefore precisely one actual charge survives, at
\(z=m_1/m_0\in\{s,u\}\). With \(n_1-z n_0\ne0\) proved in
those same boxes, (1) fixes the other label
\(z'=(n_2-z n_1)/(n_1-z n_0)\).
The symmetric determinant \(c_0c_2-c_1^2\) in (2) requires
no further division and tests both chronological assignments.

## 3. Exact projections and certified real matching

The earlier forward grade-four border gives
\(\int_0^r XQ(X)\,dX=0\). Put
\(a=6r^2-16r+12\), \(E=a-6y^2\), \(N=2a+6y(2r-3)\);
the equation is \(tE=N\). If \(E=0\), then
\(N=6y(2y+2r-3)=0\), so \(r=y=3/4\).
Using this width with **original** \(Q\), the univariate
gcd in \(t\) of \((L,R_0,R_1)\) is 1, and independently
the gcd of \((D,S,T)\) is 1.
For \(E\ne0\), scale \(Q\) by the live \(E/y\) and use
\(12(2r-3+2y)Y^2+3EY-Ny\). All reads in this packet remain
valid up to that common scale.

Here \(\operatorname{bideg}(D,S,T)=(6,6)\) for each;
the bidegrees of \(L,R_0,R_1/D^2\) are \((9,9),(18,18),(30,30)\).
For each coordinate \(z=r,y\), the padded pairwise resultants
of \(L\) against \(R_0,R_1/D^2\) have monic gcd
\((z-3/4)^{18}P_{42,z}^2\); the two resultants of \(D\) against
\(S,T\) have monic gcd \((z-3/4)^4 P_{42,z}\).
The degree-42 factors are squarefree and do not vanish at
\(3/4\). The row \(r=3/4\) is checked directly in \(y\):
the gcds of the actual regular and singular equations are
\((y-3/4)^3\) and \((y-3/4)^2\), so neither has \(E\ne0\).
All projected **necessary** implications preserve finite
roots under specialization, including degree drops.

For exact matching when \(r\) is a real \(P_{42,r}\) root,
note that its gcds with \(\operatorname{lc}_y(D)\) and
\(\operatorname{Res}_y(m_0,m_1)\) are both 1.
Since \(P_{42,r}\mid \operatorname{Res}_y(D,S)\) and \(D\)
retains its leading degree, there is a common finite complex
\(y\) root. At that root \(m_0=0\) would force \(m_1=0\),
impossible by the second gcd. The exact identity
\(m_0 T=m_1 S-m_2D\) then forces \(T=0\).
This proves **existence** of a singular representative for
each projected real \(r\); the argument does not infer exact
zero from a ball containing zero.

The 512-bit Arb/ACB replay isolates all degree-42 roots on both
axes, checks disjointness, and includes the additional \(y=3/4\)
box. There are ten real \(r\) roots and ten real degree-42
\(y\) roots. For each real \(r\) exactly one of the 43 complex
\(y\) boxes survives rejection by at least one of \(D,S,T\);
it is real and is therefore the exact singular representative.
All regular real possibilities are in precisely those ten
same boxes (100 other real ordered pairs strictly rejected).
As each box contains only one allowed \(y\) axis root, every
apparent regular possibility is exactly singular, contrary to
\(D\ne0\). This does not divide by a small numerical residual.

At the ten remaining singular pairs, directed enclosures
prove \(m_0\) and \(n_1-z n_0\) live and strictly enclose
\(c_0c_2-c_1^2\) away from zero after the symmetric reconstruction.
This excludes both possible orders and the hypothetical
case of two absent charges. The printed signs and intervals
are from the whole root boxes, not just sample evaluations.

## Replay

`python replay.py` uses Python FLINT 0.9.0 with assertions
enabled and no external input. Stock Lean checks the cleared
two-charge, symmetric mask and root norm identities. The physical
grade bookkeeping, resultant construction and directed root-box
checks are separate from the Lean file.
