# The repeated terminal must use the mixed moving direction

**Exclusion and sign law.** Work in the actual real ordinary width-20 order-14 repeated-exterior-terminal case with the three cleared non-\(C(2)\) masks at \(f_4=4\), ranks \((e_6,e_7,e_{11})=(13,14,20)\), nonzero ordinary moving coupling and invariant adjoint rank two. With the actual reflected clock \(Y=I-C\), write \(\alpha=bw,\ \beta=Ybw\). If \(d\) is the coefficient of \(\beta\) in the terminal repeat's true outgoing row \(\eta_t A\), and \(\epsilon\) the coefficient of \(\beta\) in the actual reflected \(D_5\), then **both are nonzero**. More precisely,
\[
                    {\epsilon\over b_s d}={v^2 r^2\over 5}>0 .
\]
Here \(v\) is the second proper weighted reflected clock, and \(r\) is the first proper clock \(u\) if that first group has a noncanceling mate or weighted alternate before the third event, and otherwise is the third distinct proper clock \(x\). Thus the terminal repeat agrees through grade nine but differs at grade ten; the complete missing-\(\beta\) outgoing subcase is impossible for either sign/pool of the terminal or any actual pole geometry. This is not a complete exclusion of repeated terminals.

## 1. Use the true degree-zero read with the last weight shifted

Use the [actual rank-two repeated-terminal chronology](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-third-cut/README.md). The two repeat differences \(\eta_t,\eta_u\) span \(U_r\subset M_4\). The terminal partner \(p\) occurs after the third distinct proper weighted event in reflected order; initially the actual row at terminal \(s\) is zero in the reflected transpose. The true spaces are \(M_4=U_r+\mathbb R\alpha\) and \(M_5=U_r+\alpha\mathcal P_1(Y)\). Here \(\beta\) is independent of \(\alpha\) modulo \(U_r\). Put \(\widehat\alpha=\alpha-\alpha_s\eta_t\) as in the pinned packet, so all terminal-zero rows in \(M_5\) are in \(\operatorname{span}(\eta_u,\widehat\alpha,\beta)\). Write
\[
  \eta_t A=\ell\eta_u+c\widehat\alpha+d\beta,\qquad
  D_4=\ell'\eta_u+\gamma\widehat\alpha,\qquad
  D_5=\ell''\eta_u+\delta\widehat\alpha+\epsilon\beta .
\]
The terminal \(s\) has \(b_s\ne0\). These are actual decompositions, not assertions about a deleted row.

For the first proper clock \(u\), put \(a=b_{q_u}\lambda\ne0\), where \(\lambda\) is its actual \(\widehat\alpha\) coefficient on \(\eta_u A\). Until its noncanceling mate or weighted alternate occurs, its actual weighted tap to a different proper clock \(y\) is \(a b_iw_i\). If its mate cancels, that shape remains valid wherever the mate occurs. Prior to the genuine second proper clock this tap is always paid by the pinned chronology.

Use the shifted scalar base \(b^*=b-b_s\eta_t\), so \(b_s^*=0\) and \(b_p^*=b_p+b_s\). Since both terminal clocks have \(Y=0\), \(Yb^*=Yb\), and all defects of positive-degree polynomial inputs are unchanged. The actual degree-zero residual instead is
\[
                            Nb^*-Yb^*=-b_s N\eta_t .
\]
At the actual rows through the third new proper event \(p\) has not occurred, so no terminal weight contributes to any \(b^*\)-based read, even on a constant polynomial. This is a different fact from anchoring a polynomial at zero. On a proper exterior row outside the first pair, put \(W_i=aw_i\), and define
\[
   \kappa(Y)=-b_s(c+dY)/a,\qquad G=\gamma/a,\qquad
   \Delta(Y)=(\delta+\epsilon Y)/a .
\]
For a polynomial \(P\) of degree at most four with coefficients \(P_j\), its true read, divided by the nonzero ordinary output weight when using a genuine pivot, is then
\begin{equation}
 JP(y)+W_i\bigl(\kappa(y)P_0+G P_3+\Delta(y)P_4\bigr). \tag{1}
\end{equation}
The original \(D_2=0\) and \(D_3\) local at \(u\) remove the other two coefficients. In a signed difference of two same-clock rows at \(u\), formula (1) holds as well after canceling the local \(\eta_u\) components and normalizing by the nonzero weight difference. This use is made explicitly below.

## 2. Calibrate at the second proper event

Take the first real weighted row \(v\) of the second proper clock. Its older \(u\) tap is paid. The exact \(D_2,D_3\) give \(W_v=-v^3/[6u(u-v)]\). Probe the three polynomials \(F=(X-u)(X-v),XF,X^2F\); every possible proper input through this row is killed, including its actual diagonal. Thus (1) gives
\[
     \kappa(v)=-JF(v)/(W_vuv),\qquad
     G=-J(XF)(v)/W_v=u(u-v)(u-v/2),\qquad
     \Delta(v)=(u+v)G-J(X^2F)(v)/W_v . \tag{2}
\]

## 3. Calibrate the other end in each actual chronology

**A first proper return before the third event.** The returning row is either the literal mate with nonzero ordinary pool or a weighted different-head singleton at the first clock. Subtract from its real row the first proper pivot row times the ratio of their coordinates in \(\eta_u\). The resulting weight difference \(m\) is the nonzero pair pool in the first case, or the nonzero ordinary singleton weight in the second. This subtraction cancels the local parts of the true degree-zero and \(D_3,D_4,D_5\) defects. The input functionals of the subtracted row still use only proper clocks \(u,v\), so \(F,XF,X^2F\) vanish on every input. With effective \(W_u=a(b_iw_i-\ell b_{q_u}w_{q_u})/m\), the analogues of (2) at \(u\) hold, in particular
\[
        W_u=-J(XF)(u)/G={u^2(u-2v)\over 6(u-v)(2u-v)} .
\]
There is no hidden division by zero: if \(v=2u\), then \(G=0\) but \(J(XF)(u)\ne0\), already impossible. If \(u=2v\), the middle probe forces \(W_u=0\) while \(JF(u)\ne0\), again impossible. Thus both denominators and the effective head are nonzero. The slopes of the two affine functions are exactly
\begin{equation}
             \kappa'=-{3(u-v)^3\over u v^2(u-2v)},\qquad
             \Delta'={3u(u-v)^3\over 5(u-2v)} . \tag{3}
\end{equation}

**No first proper disturbance before the third event.** Any canceling mate is harmless. At the actual third row \(x\) the true \(u\) tap is \(a b_iw_i\). Use \(F_x=(X-v)(X-x)\) and \(XF_x,X^2F_x\); their only possible proper input contribution is at \(u\). They give
\[
\begin{aligned}
 W_x[(u-v)(u-x)-\kappa(x)vx]&=JF_x(x),\\
 W_x[u(u-v)(u-x)-G]&=J(XF_x)(x),\\
 W_x[u^2(u-v)(u-x)+(v+x)G-\Delta(x)]&=J(X^2F_x)(x).
\end{aligned}
\]
The middle equation has no solution at \(x=v/2\), when its left coefficient is zero but its right side is not. If \(x=2v\) it forces \(W_x=0\) whereas \(JF_x(x)\ne0\). Hence
\[
                 W_x={x^3(2v-x)\over 6u(u-v)(v-2x)}\ne0 .
\]
The first and last equations calibrate \(\kappa(x),\Delta(x)\); subtraction of (2) now gives
\begin{equation}
            \kappa'=-{3u(u-v)(x-v)^2\over v^2x^2(x-2v)},\qquad
            \Delta'={3u(u-v)(x-v)^2\over 5(x-2v)} . \tag{4}
\end{equation}
All three proper clocks are pairwise distinct and nonzero. The two physical cases therefore both give nonzero slopes and \(-\Delta'/\kappa'=v^2r^2/5\). Since \(\kappa'=-b_s d/a,\ \Delta'=\epsilon/a\), this proves the asserted exact sign law. Because \(d\ne0\), \(\eta_t A\) cannot kill \(E_9\); its degree-nine witness yields the actual grade-ten difference by unary extension. The two pairs still agree through grades already earned, so this is an exact first discrepancy, not merely an upper bound.

## Replay

The separate exact modes check the two signed affine calibrations, all divisions, and the resulting positive invariant. Clock chronology, literal local-tail cancellations and the true \(M_4,M_5\) decomposition are pinned independently.
