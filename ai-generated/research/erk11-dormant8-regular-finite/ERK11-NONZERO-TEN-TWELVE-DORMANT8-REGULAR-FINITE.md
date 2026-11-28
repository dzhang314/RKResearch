# Dormant 8 sharing active 9: the complete width topology is finite

> **Later results:** Both actual endpoint-zero masks have been excluded: [left endpoint](../erk11-dormant8-left-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-LEFT-ENDPOINT-EXIT.md) and [right endpoint](../erk11-dormant8-right-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-ENDPOINT-EXIT.md). The two-endpoints-live case remains a finite necessary width system, not an exclusion.

**Scope.** Work in the ordered-field, all-live, half-clock two-carrier, seventeen-stage ordinary ERK11 equality chart with both new boundaries, ten nonzero-first-pool active labels, twelve active noncarriers, and both full plateau pairs. The sole dormant noncarrier is **physical 8** and shares the active singleton clock \(s\) at physical 9. Physical 10 is the distinct active singleton \(z\). Every actual width pair in this topology lies in a finite algebraic set. This does **not** exclude all those widths, prove finite inner tableau parameters at cofactor losses, or change the unrestricted stage interval. The reflected orientation is also covered.

## 1. Homogeneous rows from the actual dormant mass

Use the [live slope pairs](../erk11-dormant8-right-initial-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-INITIAL-EXIT.md), [live weight port](../erk11-dormant8-weight-port/ERK11-NONZERO-TEN-TWELVE-DORMANT8-WEIGHT-PORT.md), and [two actual same-clock temporal rows](../erk11-dormant8-full-moment-rank/ERK11-NONZERO-TEN-TWELVE-DORMANT8-FULL-MOMENT-RANK.md). The widths are \(a,b\), \(d=1-b\), \(S=C_2\), \(s=S/H\), \(z=z_N/z_D\). Use the live homogeneous left row
\[
 \widehat L=\chi L_8,\qquad \chi=a^5 H^3/[s(s-a)].
\]
Its five polynomial components are obtained by dividing \(a^5\ell_X-30\mathscr P(X)\ell_a\) componentwise by \(X(X-a)\), then homogenizing the resulting cubics with \(H^3\) at \(s=S/H\). The two derivative pairings with \(\widehat L\), \(r_0,r_1\), determine a true \(R_{11}^\circ\) direction. The next left slope pair \(\ell_0,\ell_1\) determines a true \(L_7^\circ\) direction. The replay removes whole coordinate contents from these two directions only: a common factor of its coordinates cannot vanish at any actual candidate, since the original scaled row was live.

Write \(A_R=[L_7^\circ,r_d]\ne0\) and \(B_R^H=[L_7^\circ,H^5r_s]\). The actual dormant right row is measured projectively by
\[
 \widehat R=A_R H^5r_s-B_R^H r_d=A_R H^5R_8,\qquad
 D_h=[\widehat L,\widehat R]=\chi A_R H^5D_8,\quad D_8=1/b_8.
\]
In particular, using the same actual physical row,
\[
 \rho=b_8\omega(s)=
 \frac{a^5H^6(H-S)(S-dH)A_R}{D_h},
 \qquad \omega=X(1-X)(X-a)(X-d).
\]
This equality follows by substituting \(S=Hs\) and the chosen live \(\chi\), not by importing an ordinary mass from another chronology.

Let \(m_j=\int X^j\omega\), \(v_k=H^{4-k}S^k\) and \(A=a^5(H-S)(S-dH)A_R\). The three corrected monomial rows, multiplied by their actual live denominator \(D_h\), are exactly
\[
 M_{jk}=D_h m_{j+k}-A H^{2-j}S^j v_k,\qquad 0\le j\le2,\quad 0\le k\le4 .
\]
For the two temporal rows put
\[
 \begin{split}
 A_L&=[\ell_a,R_{11}^\circ],\\
 C_L&=A_L[D_0,\widehat R]-\ell_0[\ell_a,\widehat R],\\
 C_R&=A_R r_0-[L_7^\circ,E_0][\widehat L,r_d].
 \end{split}
\]
Then the actual left and right same-clock rows on the monomial coefficients of \(Q\), up to live scalar, have entries
\[
\begin{split}
 T_{L,k}={}&a^5\ell_1 C_L v_k+
  D_h A_L\bigl((aH-S)\ell_1\delta_{k0}-S\ell_0 a^k\bigr),\\
 T_{R,k}={}&(H-S)(S-dH)r_1 C_R v_k-
  D_h\bigl((S-dH)r_1-(H-S)r_0 d^k\bigr).
\end{split}
\]
For the first row, multiply the original left temporal identity by \(\chi A_RH^5\), using \(\chi a f_L(s)=-a^5H^3s\), then cancel the live \(-s\) and multiply the whole row by \(H\), giving \(H^4 Q(s)\) and the homogeneous affine endpoint terms. For the second, use \(D_h=\chi A_RH^5D_8\), divide only the live \(1-s\), and multiply with \(H^6\). Both real off-diagonals are paid mixed grade five plus five. No \(Q\) endpoint or fitted product is divided by. The replay also constructs the usual actual right outer temporal row against \(\widehat L\), retaining its raw \(1-z\) factor; it is not needed to repair simultaneous losses.

## 2. Exact common second-pool line and finite rank masks

Each three-by-three minor of \(M\) has a factor \(D_h^2\) by determinant multilinearity: only one column-evaluation update can contribute, since all the updated rows have the common direction \(v\). The replay computes its divided determinant directly using at most one such update, then takes the signed cofactors of each matrix formed by the three moments and one true temporal row. This computes the four-by-four cofactors divided by \(D_h^2\) without expanding an artificial high-degree determinant.

After taking the whole coordinate gcd of each polynomial cofactor, the three **primitive vectors agree up to exact nonzero rational scalar**, each with five bidegrees \((29,25)\). Write that common vector as \(q\), and \(q_X(X)=\sum_{i=0}^4 q_iX^i\). The actual left and right cofactor contents, after removing only the thirteen previously earned live mixed width factors, the known exclusions \(a=1,d=0,a=b\), and the live slope/port/diagonal and coordinate-content factors above, are coprime of bidegrees \((21,18),(11,10)\). Denote them by \(G_L,G_R\). They equal, as primitive polynomials, the live-deflated width ports \([\ell_a,\widehat R]\) and \([\widehat L,r_d]\), respectively. This equality is about width equations, not a converse asserting an actual \(Q\) endpoint zero whenever that port vanishes.

Retain both possible causes of a simultaneous cofactor loss:

1. If \(q\) is nonzero at the width but both contents vanish, the pair lies in the intersection \(G_L=G_R=0\).
2. If the primitive vector itself evaluates to zero, both \(q_0\) and \(\sum q_i\) vanish. These two polynomials, of bidegrees \((29,25),(29,24)\), are exactly coprime.

All four displayed polynomials have unit \(b\)-content. Thus each set is finite, by a nonzero \(b\)-resultant and absence of a vertical fibre. This does not assume that a primitive vector is nonzero at every point. Away from those two finite masks, at least one actual temporal cofactor is live and \(q_X\) is the true \(Q\) up to scalar.

If actual \(Q(0)=0\) there, the actual endpoint representer requires \(G_L=0\) and \(q_0=0\); if \(Q(1)=0\), it requires \(G_R=0\) and \(\sum q_i=0\). Removing only the same live factors reduces the endpoint coefficient cuts to bidegrees \((19,16)\) and \((18,17)\), respectively. Each is coprime to its named port marker and primitive in \(b\), giving finite width bounds without larger endpoint norms. These cuts don't replace the independent endpoint representer proofs on the cofactor-loss masks.

## 3. The regular first-pool curve is irreducible and cut by either true ordinary mark

Now retain a live temporal cofactor and both actual \(Q\) endpoints live. Use \(q_X\) in the actual [division-free sparse profile inverse](../erk11-dormant8-neighbor-slope-atlas/ERK11-NONZERO-TEN-TWELVE-DORMANT8-NEIGHBOR-SLOPE-ATLAS.md#4-the-surviving-right-loss-is-finite-in-the-true-dormant-coefficient). The raw first-pool line on each orientation is the true one up to its live scale \(k^2B/w\): both widths and initial slopes are live, and \(B\ne0\) because its own \(Q\) endpoint is live. Thus a common polynomial factor in its two raw line entries may be removed without losing a true width. The two primitive lines have component bidegrees \((51,41)\) on the left and \((47,43)\) on the right. Call them \((P_0,P_1)\) and \((R_0,R_1)\) in their own variables. The exact necessary projectivity is
\[
 \Pi=P_0R_1+P_1(R_0+R_1)=0 .
\]
Its primitive integer polynomial has bidegree \((98,84)\). Its reduction modulo 23 retains both degrees and factors as one irreducible factor of multiplicity one. Therefore it is already irreducible over \(\mathbb Q[a,b]\): in any primitive characteristic-zero factorization the \(a\)-degrees and the \(b\)-degrees add, so preservation of both total bidegrees makes every nonconstant factor remain nonconstant modulo 23. The \(b\)-content is one.

One must still show a genuinely new ordinary width condition. Use the [actual ordinary two-row plateau marks of this chronology](../erk11-dormant8-right-initial-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-INITIAL-EXIT.md#3-the-whole-sextic-fibre-violates-the-ordinary-pair-law). Their proof needs the true \(q_X\), the two calibrated cubic hulls, the exact active-\(z\) mixed scale and the ordinary residual \(b_8\omega(s)\), but no individual fixed moment determinant or choice of derivative cross pivot. They use the actual \(\rho\) above. To make a specific rational expression for each mark, even off \(\Pi=0\), form \(P\) by the left sparse inverse, set \(\kappa=b^2P(1-b/2)/(8Q(1-b/2))\), form the two endpoint-to-plateau affine reads \(X_L,X_R\), and use the three triangular coefficient equations with constant denominator \(Q\) at the respective own origin to form each normalized cubic hull. On a true candidate these are the actual cubics, and on an arbitrary coefficient pair the operations still define rational functions. Recover the affine remainder by interpolating \(X_LX_R/P\) at \(s,z\), and use the true mixed square mass at physical 10 to set
\[
 \Gamma=(I_1-sI_0)Q(z)/(ab\kappa X_L(z)X_R(z)).
\]
All divisions are live on a true regular candidate. This covers constant \(P\), not merely a live first-pool slope.

At the exact coefficient place \((p,a,b)=(17,14,15)\), the reduced \(\Pi\) vanishes and all used widths, shape and scale guards are units. The rational dormant data \((s,z,\rho,\eta,D_8)\) are \((2,8,13,16,6)\); \(q_X=(9,15,15,11,2)\) in increasing coefficients, and both primitive first-pool lines are nonzero constants. The two ordinary compensated plateau differences are **16 and 11 modulo 17**. Hence neither rational width numerator is divisible by the exact primitive \(\Pi\). Indeed the rational formulas are evaluated with coefficients integral at 17 and denominators nonzero at this place. If \(\Pi\) divided one such cleared numerator over \(\mathbb Q[a,b]\), its primitive reduction and polynomial content over the local integer ring would force the numerator zero at this place. This is a nondivisibility proof, not an assertion that a residue width itself corresponds to a tableau.

Since \(\Pi\) is irreducible, its intersection with either actual ordinary width numerator is finite. Together with the two finite cofactor masks and the two finite endpoint masks, this proves finiteness of the **whole stated actual width topology**. No large regular norm, individual rank-pivot case assumption, or global numerical lower bound is used.

Replay with **python3 -B replay_erk11_dormant8_regular_finite.py** and python-flint 0.9.0. The standalone script reconstructs the exact homogeneous rows, coefficient contents, rank masks, modular irreducibility and the ordinary nondivisibility place. The recorded replay took 4.14 seconds. Adjacent core Lean, checked on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, checks the homogeneous dormant-mass scalar identity and the two nonzero ordinary residues. Actual grade payments, elimination and field transfer remain mathematical.
