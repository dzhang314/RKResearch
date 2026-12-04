# Constant half row is obstructed before the late clocks

Keep the fixed nine-row rational half front, its quartic decoder and old output positions, the literal \(q_0,q_1\) suffix identities (with the known defect at the final active half), and a ten-stage suffix whose first eight clocks are distinct and off the three forward anchors. The last two suffix clocks are \(1/2,1\); the first eight clocks **may or may not** include an earlier unit. Assume the half row is proportional to the constant barycentric row \(\eta_i=1/[K(c_i)N_8'(c_i)]\), as defined in the first eight-coordinates. If it is zero, it is the literal earlier forward half row: merge the identical evaluations and transfer the remaining coefficient and mass to the old one, contradicting the real 19-stage lower bound. The result below excludes the nonzero case. This is a scoped architecture result, not an arbitrary real 19-stage impossibility.

The fixed literal adjoints give equality of the two actual half profiles through size ten. For a short-child discrepancy \(h\in H_d\), \(d\le9\), they imply \(B_8h=0\) and \(B_8 C^r Bh=0\) whenever \(d+2+r\le10\), by extending and marking the original tree. The state-correcting polynomial is divisible by \(K=X(X-1/4)(X-1/2)\), and the constant half row annihilates \(KP_6\). Hence the first-eight state \(Bh\) is sampled from \(KS_h\), of quotient degree at most 4, 5, 6 for \(d=6,7,8\), respectively. The true first-level moments \(\sum_i b_i c_i^s(Bh)_i=\int X^sJ_Xh\) and the precise scalar discrepancy spans are the same as in the earlier half-contact write-ups. The replay checks their original rooted-profile spans directly.

**The Gaussian functional is forced.** Let \(\sigma=\int_0^1 X^{12}\,dX-Q(X^{12})\), with \(Q\) the actual scalar quadrature rule. Its error is \(-\sigma\) on \(X^{12}\) and zero in lower degrees; no simple-clock count or repeated unit is required. For a polynomial state \(KS_h\) correct on the first eight stages, the row-8 state \(B_8h(c)\) vanishes and so does \(K(1/2)S_h(1/2)\). The difference between the row-9 state and the polynomial only adds a constant to the moments (this clock is 1). Consecutive subtraction therefore gives
\[
 \int_0^1(1-X)X^rKS_h\,dX
 +\sigma[X^{11-r}](KS_h)
 =\int_0^1(1-X)X^r J_Xh\,dX .
\]
For size six, use \(0\le r\le4\). The replay verifies that
\[
 W=66X^4-132X^3+84X^2-18X+1,\quad
 \int_0^1(1-X)K W X^j\,dX=0\ \ (0\le j<4),\quad
 \int_0^1(1-X)K W X^4\,dX=1/144144 .
\]
It also verifies that the two target moments against \((1-X)W\) for \(h=K,K(4X-1)^2\) are zero. Therefore \((1/144144+66\sigma)[X^4]S_h=0\) for both. They cannot both have degree at most three: the first four moments would then uniquely give the cubics
\[
 -(264X^3-462X^2+217X-16)/14,\qquad
 -(152X^3-378X^2+203X-16)/42 .
\]
These are coprime, but both states must vanish at the first clock \(c_0\) by causality. Thus \(\sigma=-1/9513504\). The half row was assumed to be a nonzero multiple of \(\eta\); the state degrees used here follow from its actual half marks, not from a separate assumed polynomial state lift.

Define \(\Lambda(p)=\int_0^1(1-X)Kp\,dX+\sigma[X^8]p\) on degree at most eight. It annihilates \(WP_4\) and equals its value on remainder modulo \(W\). Given \(p\in P_4\), the replay forms the unique degree-at-most-three polynomial \(\widehat p\) with \(\Lambda(X^r\widehat p)=\int_0^1(1-X)X^r J_X(Kp)\,dX\) for \(0\le r\le3\), by an invertible exact four-by-four moment matrix. In particular \(W(c_0)\ne0\): \(S_K\bmod W=\widehat1\), \(S_K(c_0)=0\), and \(W,\widehat1\) are coprime.

**The causal gates.** The half annihilations above now force every first-eight \(H_7\) state divided by \(K(c_i)\) to interpolate to degree at most five (marks 0 and 1), and every first-eight \(H_8\) state to degree at most six (mark 0). Write \(t=c_0,y=c_1,w=c_2,d=c_3\), and \(U=(X-t)(X-y)\). The literal states for \(h=KU,KXU\) vanish at the first three receivers, and hence are \(KU(X-w)\) times quadratics on the first eight. Their four moment equations give the congruences
\[
 U(X-w)Q_0 \equiv \widehat U,\qquad
 U(X-w)Q_1 \equiv \widehat{XU}\pmod W .
\]
If \(W(y)=0\), both right sides vanish at \(y\); each is linear in \(t\) there. The determinant of those two equations is coprime to \(W(y)\) in the exact replay. Thus \(U\) is invertible modulo \(W\). Set \(Z_0=(\widehat U/U)\bmod W,\ Z_1=(\widehat{XU}/U)\bmod W\); they must both vanish at \(w\), since \((X-w)Q_i\) has degree at most three. A size-six state for \(K((4X-1)^2-(4t-1)^2)\) vanishes at the first two receivers. Its degree-at-most-four quotient then gives the additional equation \(G_4(t,y)=0\): the cubic coefficient of \((\widehat{(4X-1)^2-(4t-1)^2}/U)\bmod W\) is zero.


The \(H_7\) state for \(KU(X-w)\) also vanishes at the fourth receiver \(d=c_3\), so \(d\) is a root of the actual quadratic \((Z_1-wZ_0)/(X-w)\).

**One deeper actual half identity.** The half equality through size ten also gives \(B_8 C B^2h=0\) for the two \(H_6\) sources. This uses three actual extensions and one extra root leaf. In detail, writing \(\delta_{\mathbf z}\) for a full profile's suffix deviation, each application of the full tableau gives \(B\delta_{\mathbf z}+G(c)\) with \(G\in KP_2\), and a single root-leaf mark gives \(C\delta_{\mathbf z}+G'(c)\) with \(G'\in KP_2\). After two extensions then the mark, the correction to \(CB^2h\) is \(CBG_0+CG_1+G_2\) with \(G_i\in KP_2\). All these corrections are killed by \(B_8\): \(G_0\in H_7=KP_3\), so its state after \(B\) has quotient degree at most five and \(C\) raises it to at most six; the others have degree at most three after taking out \(K\). At the third extension the newest decoded correction vanishes at the half clock. Thus the displayed high identity is a true original condition.

On the first eight, \(B^2 h\) is the state of \(KS_h\) because the suffix block is causal. Its quotient has degree at most six. The actual \(B_8 C B^2h=0\) kills its degree-six coefficient. At least one of the \(H_6\) states \(S_h\) has a nonzero \(X^4\) lead, proved above. Since \(B\) on the lower \(KP_3=H_7\) part cannot have a degree-six state lead, this forces *all* first-eight \(H_8\) state quotients to have degree at most five, not six.

Take now \(T_4=U(X-w)(X-d)\) and the literal \(H_8\) source \(h=KT_4\). Its first five receiving states vanish, in particular the first four used here. Its quotient is \(T_4 Q\) with \(\deg Q\le1\). The three consecutive moment equations for \(Q\) are the first two columns \(\Lambda(X^r T_4 X^j)\), \(r=0,1,2,\ j=0,1\), with target \(\int_0^1(1-X)X^r J_X(KT_4)\,dX\). Therefore the three-by-three determinant consisting of these columns and the target must vanish. It is the leading Cramer numerator of the former quadratic \(H_8\) fit. This contradiction can be checked before choosing any of the remaining six suffix clocks.

**Exact guarded computation.** The same early resultant as in the movable-half exclusion gives a primitive degree-72 polynomial for \(t\) (remove \(W(t)^6\)). It retains degree modulo 97; the five residue fields have degrees \(1,9,11,13,38\). The companion equation retains its degree-three leader in \(y\) and has a linear gcd with the resultant; at least one original \(w\) gate retains its degree-three leader and their gcd is linear. The actual quadratic for \(d\) retains degree two. In each field the leading \(H_8\) numerator is coprime to that \(d\) quadratic. The unit leaders render every genuine \(t,y,w,d\) integral in sequence in a prolongation of the 97-adic valuation, so no char-zero solution can reduce to a common root. This uses neither a placement nor the existence of an earlier repeated unit; it is not an unrestricted real stage bound or a Lean theorem.
