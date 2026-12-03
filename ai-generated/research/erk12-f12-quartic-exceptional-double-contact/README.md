# Both physical last old clocks obey the exceptional quadratic contact

This is an exact **two-contact** reduction for the guarded \(E=(1-X)Q_4\) F12+7 order-twelve construction chart. It is not an unrestricted stage lower bound. It inherits the independent original lower/high actuator hypotheses, the live raw-cardinal hypotheses and the exceptional slope from the [physical slope and norm calculation](../erk12-f12-quartic-physical-slope-contact/).

Put \(T=1-X\), \(Jf(c)=\int_0^c f\), \(\langle f,g\rangle=\int_0^1XTfg\), and \(\mathcal D P=\int_X^1TP/T(X)\) with the integral in its own integration variable. Use \(J_5=(X-r_0)Q_4+W\), \(\mathcal DW=L W+cQ_4\), \(L=\alpha-T=X+\alpha-1\), and the actual monic old polynomial \(U_5\) on \(\rho,u,x,y,h\), with \(K_6=XU_5\). The old lower plane is \(X\) times the orthogonal complement of \(Q_4,XQ_4,XW\) in polynomials of degree at most four. Write \(B_4=U_5-J_5\) in that complement. The cubic \(W\) and multiple \(c\) are nonzero: if \(c=0\) then the exact affine identity forces a power of \(T\) and positive slope, by the [low-remainder classification](../erk12-f12-quartic-reverse-low-remainder/). In particular this does not silently divide away a legitimate \(\beta=-1,c=0\) case.

## Earlier late receiver, not a formal repeated place

Write \(K_5=XU_5/(X-h)\). The true original high primitive is \(L_h=(JK_5-K_6/6)/K_5(h)\). Actual donor rank forces \(c=(h-r_0)L(h)\) from the prior reduction. Its slope-\(-1\) identity is \(c\mathcal DQ_4=-L\mathcal DW\).

Consider the lower derivative source on which the original \(x\)-read is zero and the original \(y\)-read nonzero. Its physical degree-five derivative is \(A K_5+B K_5/(X-y)\) with \(B\ne0\): it vanishes at the four actual clocks \(0,\rho,u,x\), while the uneliminated \(y\)-read is nonzero. Its primitive agrees with its actual lower target at all five earlier clocks, including \(y\) since the only added \(x\)-tap reads zero. The leading coefficient fixes the \(K_6/6\) term, leaving
\[
 L_{\rm low}=A K_5(h)L_h+B J(K_5/(X-y))-\gamma K_5.
\]
The original two \(Q_4,XQ_4\) moment rows kill both this lower column and the actual high column. Since \(\langle U_5,Q_4\rangle=0\), they give the genuinely necessary shared-row test
\[
 I(T(X-h)Q_4 J(K_5/(X-y)))=0.
\]
This is not a formal count of donor equations: \(B\) is nonzero by a literal independent derivative read.

Set \(V_3=U_5/((X-h)(X-y))\). By Fubini the last test is \(\langle V_3,\mathcal D((X-h)Q_4)\rangle=0\). The actual reverse relation and \(c=(h-r_0)L(h)\) yield
\[
 \mathcal D((X-h)Q_4)=\mathcal D J_5+(h-r_0)(X-h)\mathcal DW/c .
\]
The first term pairs to zero with any polynomial \(P\) of degree at most three: it is \(I(TJ_5 J(XP))\), and \(J(XP)/X\) has degree at most four. For the second, \(R_y=(X-h)V_3=U_5/(X-y)\). Exactly as in the original \(h\) pairing, the actual low bush rows and \(J_5\) orthogonality give
\[
 \langle R_y,\mathcal DW\rangle
   =\big(c-(y-r_0)L(y)\big)\langle R_y,Q_4\rangle.
\]
If \(\langle R_y,Q_4\rangle=0\), the exact \(U_5\) rows force \(R_y\) into the actual low plane. But \(XR_y\) then has all three true early primitive targets zero, since \(y\) occurs later than \(\rho,u,x\). Its unique degree-five derivative would be zero, contradicting two independent original lower sources. As \(h-r_0\ne0\), the physical shared-row test proves \(c=(y-r_0)L(y)\). In particular **distinct** \(y,h\) are the two roots of that quadratic, not any two assignable scalar locations; a double contact is incompatible with this actual topology.

## What the contact pair does suffice for

Conversely, on the prescribed low \(B_4\) plane, if the two distinct actual roots \(h,y\) satisfy these contacts, the two uneliminated high primitive moments and the shared \(y\) test above hold. For the high moments, \(\langle R_4,\mathcal DW\rangle=\langle R_4,T\mathcal DW\rangle=0\) from the actual \(h\)-contact and \(U_5\) pairings, and the slope identity gives \(\langle R_4,\mathcal DQ_4\rangle=0\). Pair \(W=J_5-(X-r_0)Q_4\) on the original high primitive to recover the second actual high equation, including its nonzero monic norm correction. For the shared row, if the actual \(K_5\) pivot \(\langle R_4,Q_4\rangle\ne0\) and the third primitive mark of \(L_h\) is nonzero, choose \(\gamma\) from the first two moment rows of the displayed \(L_{\rm low}\) with \(B=1\), then choose \(A\) from the third. This realizes the required nonzero derivative source killed at \(x\). If the original two derivative evaluations are independent, the shared \(y\)-proportionality equation is then paid on the whole actual two-plane. These are not the two original \(\Lambda_\theta\) pulls, which must still be checked.

Thus, with \(U_5=J_5+\tau F_0+\sigma F_1\), the scalar amplitudes ordinarily solve two true affine equations \(U_5(y)=U_5(h)=0\), rather than a broad scalar fit. This description makes no claim that their two-by-two determinant is universally nonzero. A vanishing determinant is an independent singular possibility; the two original affine equations remain undivided there. All subsequent raw reverse-band conditions are separate.

## Replay

Python 3 and SymPy:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
