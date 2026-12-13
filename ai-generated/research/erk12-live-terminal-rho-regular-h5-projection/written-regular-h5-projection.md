# A fixed nonidentity gate for the live contact's regular h5-paid projection

**Scope and possible result.** Use the normalized live terminal contact of the pinned 20→13 fold: actual \((c_{18},c_{19})=(\rho,1)\), \(\rho=1/2\), both weights live, eleven distinct scalar labels including \(0,a=1/4\), fixed original nine-row forward block, fixed \(c_{10},c_{11},\gamma=c_{16}=c_{17}\), truthful actual suffix profiles through size five, unchanged chronology and arbitrary compatible release. Write \(p,w,s,u=c_{12},c_{13},c_{14},c_{15}\). Keep only cases where the previously proved physical hypotheses pay the extra \(h_5\) moment (in particular \(\sigma\ne0\) or \(\tau_{16}=0\)) and the regular divisor \(d\ne0\). This source offers a finite **projection in \(p\)** if the fixed nonidentity sign separates. A separate optional coefficient check can bound complete scalar pairs; neither check asserts a real root exists, a tableau, or any unrestricted bound. It does not touch the physical channel \(\sigma=0,\tau_{16}\ne0,\eta=0\) or the distinct \(d=0\) locus.

## No additional old moment

Keep \(R=(X-\gamma)(1-X)\), \(Jf(X)=\int_0^Xf(t)\,dt\), \(H_2=K(X-c_{10})(X-c_{11})\) for \(K=X(X-a)(X-\rho)\), \(h_3=(X-p)H_2\), \(h_4=(X-w)h_3\), \(h_5=(X-s)h_4\). All unmarked and shifted host obligations giving the four moments are the existing proof at the pinned parent commit; no new order condition is used here. Write \(\mu_i=\int_0^1 X^i H_2\), \(m_i=\mu_{i+1}-p\mu_i\). Reuse \(\mu_0,\ldots,\mu_6\) only. In the archive the base \(60\mu_0\) and six unscaled old \(h_3\) moments are exact dyadic enclosures; recover \(60\mu_{i+1}=60m_i(p_{\rm old})+p_{\rm old}(60\mu_i)\). No new old quadrature visit or integration is required.

At general \(p\) use \(F_i=\int X^i R Jh_3\) for \(i=0,1,2\), \(G_i=\int X^i R J(Xh_3)\) for \(i=0,1\), \(H=\int R J(X^2h_3)\), and \(M_i=\int X^i R h_3\) for \(i=0,1,2,3\), with all integrals over \([0,1]\). Indeed
\[
 \int X^k J(X^a h_3)=(m_a-m_{a+k+1})/(k+1).
\]
The maximal \(a+k+1\) is five in each of the \(F,G,H\) sets, and \(M_3\) also needs only \(m_5\). The checker uses one common positive scale \(b=3600\) on every \(F,G,H,M\): from \(60m\) use the integer \(60/(k+1)\) to read the scaled primitive, and use an extra factor 60 for the ordinary \(M\) moments. All \(k+1\) are among \(1,\ldots,5\).

## Two exact cleared polynomials and the fixed point

As in the parent proof put \(d=F_1-uF_0,\ S=F_2-uF_1,\ W=G_1-uG_0,\ L_i=M_{i+1}-u M_i\). The first two host equations give \(s=S/d,\ w=W/d\) on \(d\ne0\). The nodal moment and the paid extra \(h_5\) primitive respectively give
\[
 \begin{split}
 P(p,u)&=d^2L_2-d(S+W)L_1+SWL_0,\\
 Q(p,u)&=d^2H-d(S+W)G_0+SWF_0,
 \end{split}
 \qquad P=Q=0.
\]
They have bidegrees at most \((3,3),(3,2)\) in \((p,u)\). Their cubic/quadratic **padded** Sylvester map in \(u\) takes the two shifts of \(P\) and the three shifts of \(Q\) as rows, in descending coefficient order. Every actual finite common \(u\) annihilates this matrix against \((u^4,u^3,u^2,u,1)^{\mathsf T}\), even if \(Q\) or \(P\) loses its declared degree. The determinant \(\mathscr R(p)\) has degree at most 15 (five degree-at-most-three entries per term). Only a single exact specialization \(p=0\) is proposed to prove \(\mathscr R\not\equiv0\). This is **not a physical candidate**: it coincides with the forward contact 0 and violates the distinct labels condition. Polynomial nonidentity may be proved off the physical chart. If the sign separates, there are at most 15 possible real \(p\)'s in the guarded regular branch, regardless of whether degree is exactly 15. It is not yet a count of all \((p,u)\).

For the independent signed arithmetic verification at this fixed point write \(P=\sum_{i=0}^3 P_i u^i,\ Q=\sum_{i=0}^2 Q_i u^i\), and read \(Q_2\ne0\). Define
\[
 e_0=Q_2^2P_0-Q_2Q_0P_2+Q_0Q_1P_3,\qquad
 e_1=Q_2^2P_1-Q_2Q_1P_2+(Q_1^2-Q_0Q_2)P_3.
\]
These are the constant and linear terms of the remainder of \(Q_2^2P\) modulo \(Q\), by replacing \(Q_2u^2\) with \(-Q_1u-Q_0\). The exact norm \(Q_2 e_0^2-Q_1 e_0e_1+Q_0e_1^2\) is \(Q_2^2\mathscr R(0)\): the resultant of \(Q\) and the padded linear remainder is \(Q_2\) times its value at both roots with multiplicity, and the cubic-padded resultant is \(Q_2^3\) times the original two values, with swap sign \((-1)^6=1\). This identity also holds on \(P\) or remainder degree drop. Both exact outward computations at \(p=0\) must give the same strictly separated sign, and the two scaled enclosures must overlap. With scale \(b=3600\) on the moment entries, each \((P,Q)\) is multiplied by \(b^3\), the determinant by \(b^{15}\), and its signed norm by \(b^{21}\). These are positive factors. A sign overlap with zero is no nonidentity certificate under the proposed two-route guard.

## Optional independent check of the exceptional fibers

At a fixed \(p\) the entire univariate \(Q\) could be zero, so the finite \(p\) statement by itself leaves a possible free \(u\). The optional independent guard uses only two coefficient polynomials, already cubic-or-lower in \(p\):
\[
 q_0=[u^0]Q=F_1^2H-(F_2+G_1)F_1G_0+F_2G_1F_0,\qquad
 q_2=[u^2]Q=F_0(F_0H-G_0^2).
\]
The last identity comes from taking the three affine leading terms of \(d,S,W\), not discarding high-power slots. If their padded 6-by-6 Sylvester determinant in \(p\) separates nonzero, no finite \(p\) makes both zero. Therefore at every projected \(p\) the polynomial \(Q(p,u)\) is not identically zero and has at most two real roots. Together with successful nonidentity this bounds the number of necessary regular pairs \((p,u)\) by 30; \(s,w\) then have unique algebraic reads per pair, not a lift to any tableau. A failed or unseparated optional guard does not invalidate a successful projection in \(p\) and does not imply an identically zero fiber. No root isolation or interval scanning is in this packet.

On \(d=0\), keep \(S=W=0\) and the original uneliminated \((s,w)\) equations; the cleared \(P,Q\) by themselves are not an admissibility test there. Keep all clock distinctness rules and the physical \(h_5\) premise independently of the nonzero-fiber result. No new protocol is implied for \(\sigma=0,\tau_{16}\ne0,\eta=0\), contact collisions or dead terminal weights.

**Held execution.** One fixed interval check, no full eliminant expansion or old moment replay. Exact \(2^{-768}\) directed dyadic arithmetic, a 5-by-5 determinant plus pseudo-remainder, optional 6-by-6 determinant, zero variable interval divisions (multiplication uses only fixed dyadic outward rounding), 1,100 interval operations, 4,096-bit registers, 8 s external wall and 128 MiB external memory, six individually authenticated archive files and this proof. In the determinant DP there are at most \(n2^{n-1}\) single-column transitions, two interval operations per transition, hence at most 160 and 384 operations respectively. The remaining counts give at most 383 operations with the point-only gate and 925 with the optional fiber guard. The fixed archival \(p_{\rm old},\gamma\) enclosures are guarded in \([0,1]\) and all seven \(60\mu_i\) endpoints in \([-128,128]\), for input storage bounds only; there is no such restriction on the movable \(p,u,w,s\). Hence the decoded magnitudes of the moment entries are below \(2^{16}\), those of the padded coefficient entries below \(2^{54}\), and all determinant or norm accumulators below \(2^{400}\). Fixed-radix multiplication scratch thus also fits 4,096 bits. No Lean or numerical run by the worker.
