# No ten-label cyclic front at fourteen explicit stages of order ten

In the [adjacent two-invisible-ghost chart](../ERK10-ADJACENT-INVISIBLE-KRYLOV-TERMINAL.md), work over **any characteristic-zero field**, in the alternative where the live projection of the original grade-four pure room is \(\langle p,Cp\rangle\). The *only* zero output weights are at physical stages 2 and 3, which have distinct clocks and nonzero quadratic defects. Then the number \(q\) of distinct live \(p\)-active clocks **cannot be ten**. The earlier residual census leaves \(q=8,9\) in this cyclic chart. The eigenline alternative, other zero-weight strata, and the unrestricted real **14–15** interval are not settled.

The [coprime ten-clock parameterization](../erk10-adjacent-coprime-ten-clocks/README.md) is an exact scalar control; the following contradiction uses actual strictly causal advances, not another ordinary moment. It also covers a common origin and an actual middle stage of clock zero. No full reverse order, nonnegative weights, or real-clock ordering is used.

## 1. A local six-row statement and the actual transfer

Write \(L(X)=42X^4-84X^3+56X^2-14X+1,\ H=XL\). The previous chart gives \(F_5=\langle e_2,e_3\rangle+p\mathcal P_{\le2}(c)\) and \(Q(c_i)p_i=H(c_i)\) at each nonterminal live stage, with \(\deg Q\le2,\ Q\ne0\). Both \(p,Cp\) are genuinely pure through grade four, vanish at the old origin and both ghosts, and each ghost indicator is separately pure through grade three. For \(q=10\), the [root-fibre theorem](../erk10-adjacent-invisible-root-fibres/README.md) gives \(\gcd(Q,L)=1\). All ten middle rows 4 through 13 are active at distinct clocks; none can lie at a root of \(L\), since \(Qp=H\) there.

It is enough to prove this **local obstruction**: physical 4 through 9 cannot have six distinct \(p\)-active clocks all disjoint from \(L\). This local statement does *not* assume coprimality, nor that all four pole masses below are nonzero. Write \(x_1,\ldots,x_6\) for these clocks, \(p_i\) for their nonzero amplitudes, and
\[
                         r_i=x_i/p_i=Q(x_i)/L(x_i).
\]
This is valid even at \(x_i=0\): \(Q(0)=0\) there, and no division by \(x_i\) is used.

Use the six genuine old grade-four inputs \(p,Cp\) and the clock powers \(C^k\) for \(1\le k\le4\), subtracting the actual two ghost coordinates of each power using \(e_2,e_3\). They vanish on physical 1,2,3. Their models are \(0,0,X,\ldots,X^4\). Their advances have precisely these polynomial primitives plus a quadratic multiple of \(p\) on the live rows. On middle rows divide by the **nonzero amplitudes** and use the single strictly lower matrix \(T_{ij}=A_{i+3,j+3}p_j/p_i\). The resulting six input columns are \(1,x,r,xr,x^2r,x^3r\); the four power outputs are \(x^k r/(k+1)\) modulo a quadratic in the clock, and the first two outputs are quadratics. These are six tests on the **same** \(T\).

For \(m=4,5,6\) put \(D_m(X)=\prod_{i=1}^m(X-x_i)\). Weight the first \(m\) normalized output rows by \(1/D'_m(x_i)\). All polynomial errors vanish. After exchanging sums, the incoming coefficients on the first \(m-1\) stages have zeroth and first moments zero (the first two inputs). Hence they equal \(V_m(x_j)/D'_{m-1}(x_j)\) for a polynomial \(\deg V_m\le m-4\), by Lagrange interpolation. On the four distinct fixed roots \(\alpha\) of \(L\) in its splitting field, define
\[
 U_{m,\alpha}=\frac{Q(\alpha)}{L'(\alpha)D_m(\alpha)}.
\]
The residues at the roots of \(D_{m-1}L\) and \(D_m L\) give, for \(j=0,1,2,3\),
\[
 \sum_{\alpha}U_{m,\alpha}(\alpha-x_m)V_m(\alpha)\alpha^j
       =\frac1{j+2}\sum_\alpha U_{m,\alpha}\alpha^{j+1}.            \tag{1}
\]
Indeed the two numerators are \(V_m X^j Q\) and \(X^{j+1}Q/(j+2)\), respectively at least two degrees below their denominators. This proof still works if some \(Q(\alpha)=0\); at least one \(U_{m,\alpha}\) is nonzero because \(Q\ne0,\deg Q\le2\). Distinctness here concerns **physical middle clocks**, not their physical order on the number line.

## 2. The forced four-site recurrence

Let \(t=x_4=c_7,\ z=x_5=c_8,\ w=x_6=c_9\). At \(m=4\), \(V_4\) is a constant and cannot vanish: otherwise the first four *positive* moments of \(U_4\) would vanish, which by the nonzero distinct \(\alpha\)'s kills all its masses. Set \(s=1/V_4\ne0\) and \(m_j=\sum U_{4,\alpha}\alpha^j\). Then (1) gives
\[
              (j+2-s)m_{j+1}=(j+2)t\,m_j,\qquad j=0,1,2,3.
\]
Also \(\sum_{j=0}^4 L_jm_j=0\) for \(L(X)=\sum L_j X^j\).

If \(t\ne0\), solve this recurrence **backwards**, never dividing by \(s-2,s-3,s-4,s-5\). Up to a common nonzero multiplier its moments are
\[
 m_j=(j+1)!\,t^j\prod_{h=j+2}^5(h-s),\qquad
 \Phi(t,s)=\sum L_jm_j=0 .
\]
Indeed \(m_4=0\) would successively kill all moments. The quartic \(\Phi\) has constant leading coefficient 5040 in \(t\).

At \(m=5\) the allowed \(V_5\) is affine, so the vector of four entries \(n_{j+1}/(j+2)\), where \(n_j=\sum U_{4,\alpha}\alpha^j/(\alpha-z)\), lies in the span of the two columns \((m_j),(m_{j+1})\), \(0\le j\le3\). This is necessary even if some \(m_j\) vanish. Avoid divisions by a variable at the eliminant:
\[
 \begin{split}
 P(Z)&=\sum_{k=1}^4 L_k\sum_{h=0}^{k-1}m_h Z^{k-1-h},\\
 N_0&=-P(Z),\qquad N_{j+1}=m_j L(Z)+Z N_j .
 \end{split}
\]
At \(Z=z\), \(N_j=L(z)n_j\), by \(P(Z)=\sum_\alpha U_{4,\alpha} L(Z)/(Z-\alpha)\). Form the four-by-three matrix whose row \(j\) is \((m_j,m_{j+1},N_{j+1}/(j+2))\). Every three-row minor vanishes at \(z\). Reduce the four minors modulo \(\Phi\) in \(t\) **before** taking the resultant in \(Z\); they have degree at most two in \(Z\) there. This avoids a spurious common root at infinity. The reduction is exact since the leading 5040 is invertible in characteristic zero.

## 3. Complete finite factor and fibre ledger

The [exact replay](replay.py) uses rational polynomial rings. Let \(f,g\) be the minors on rows \(012,123\) (zero-based), \(r=\operatorname{rem}_{\Phi,t}(\operatorname{Res}_Z(f,g))\). The nonzero \(\operatorname{Res}_t(\Phi,r)\) has degree 192 in \(s\); up to a nonzero constant its exact factorization is
\[
 s^{32}(s+3)(s+4)^2(s+5)^3(s-2)^{19}(s-3)^{24}
                  (s-4)^{41}(s-5)^{58}F(s),
\]
with the irreducible factor
\[
\begin{split}
F(s)={}&12787s^{12}-144232s^{11}+734924s^{10}+17427672s^9
 -85266878s^8-489742856s^7\\
 &+4491878500s^6+17736552616s^5-19724639885s^4-44509666512s^3\\
 &+128399030072s^2-102548132032s+25884898672 .
\end{split}
\]
The resultant is **necessary, not sufficient**. Use every pair of the four minors to restrict \(t\), and all four minors themselves to restrict \(z\). The resulting exact fibres for \(t\ne0\) are:

| \(s\) | restriction | exit |
|---|---|---|
| \(0\) | \(V_4s=1\) | impossible |
| \(5\) | normalized \(m_0,\ldots,m_3=0\) | nonzero four-site mass impossible |
| \(2,3\) | respective gcds in \(t\) are \(t,t^2\) | \(t\ne0\) |
| \(4\) | \(t^3(5t-2)\), then \(z=0\) at \(t=2/5\) | sixth-row test below |
| \(-3,-4,-5\) | respective gcds \((t-1),(t-1)^2,(t-1)^3\), then \(z=1\) | repeated \(t=z=1\); a *single* middle 1 would not suffice |
| \(F(s)=0\) | over \(\mathbb Q[s]/F\) the gcds for \(t,z\) are successively monic **linear** | reconstructed \(L(z)\) has remainder exactly zero |

The last row does not assert that a failed prime-field search excludes a real branch. The linear fibres and the final zero remainder are computed in the characteristic-zero degree-twelve quotient. The [Lean scalar receipt](../../lean/RKCert/ReviewedNative/ERK10AdjacentTenLabelExclusion.lean) independently expands the integer identity showing that the reported rational coordinate \(z\) is a root of \(L\) whenever \(F(s)=0\).

For the **separate \(t=0\) case**, the recurrence forces \(s=k+1,\ 1\le k\le4\), since otherwise the four positive moments would vanish. Normalize \(m_k=1\); every other positive \(m_j\) is zero and \(m_0=-L_k\). Now the four fifth-row minors have monic gcd \(z,1,1,z\), respectively for \(s=2,3,4,5\). Each is impossible because the middle clocks must be distinct and \(t=0\). This separate check is necessary: the backwards scaling used for \(t\ne0\) is not valid here.

Finally the surviving triple \((s,t,z)=(4,2/5,0)\) has \(U_4\) moments proportional to \((0,0,0,1,2)\). The first six \(U_5=U_4/\alpha\) moments, in this normalization, are \((-42,0,0,0,1,2)\). Apply (1) at \(m=6\), where \(V_6\) has degree at most two. In row \(j=1\), the left side moments of \(U_5\) of indices \(1,2,3\) are all zero. On the right, the numerator \(L(w)\sum U_{5,\alpha}\alpha^2/(\alpha-w)\) is \(-42w\), by the same recurrence for \(N\). Thus \(w=0=z\), a genuine repeated physical middle clock. **All** cases are excluded.

For reproduction, run `python3 replay.py` with `python-flint` (checked on 0.9.0). The [portable Lean module](../../lean/RKCert/ReviewedNative/ERK10AdjacentTenLabelExclusion.lean) checks the backwards recurrence scalar, the degree-twelve Lobatto-coordinate identity, and the final second numerator, on **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1**. The factorization, selection of the rational coordinates and genuine graded realization are exact computation/mathematics, not an end-to-end native tableau theorem.
