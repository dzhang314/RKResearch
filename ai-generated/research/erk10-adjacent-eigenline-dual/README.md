# The adjacent eigenline puts the true reverse seed on at most two clocks

Keep the [two adjacent invisible ghost normal form](../ERK10-ADJACENT-INVISIBLE-KRYLOV-TERMINAL.md) for a fourteen-stage strict explicit order-ten tableau in characteristic zero. Write \(G=\langle e_2,e_3\rangle\), and assume **the eigenline alternative**, not the excluded cyclic one. Clear the two ghost coordinates of the low pure lifts. With \(C=\operatorname{diag}(c)\), there are independent live-supported old pure vectors \(s,p\) of grade at most four such that
\[
 Cs=\theta s,\qquad F_4=G+\langle s,p\rangle,\qquad
 F_5=G+\langle s,p,Cp\rangle.
\]
The vectors \(s,p\) vanish on the original endpoints. In general \(Cp\) costs **grade five** here; no cyclic representation \(F_4=G+p\mathcal P_{\le1}\) is used.

**Result.** The row \(b s\) lies in the genuine old annihilator \(V_2=E_6^\perp\), not merely \(V_3=E_5^\perp\) from its grade-four budget. Consequently the actual reduced reverse quadratic defect \(u\) has at most **two distinct active clocks** (in old coordinates). Either \(u\) is proportional to \(s\), or its second linear room is clock-invariant and
\[
 W_2=\langle s,u\rangle,\quad Cu=\alpha s+\beta u,\qquad
 W_3=\langle s,u,p\rangle .
\]
In the independent case \(A^\vee s\) has a nonzero \(p\)-coefficient. In particular **every \(p\)-active row outside \(\{\theta,\beta\}\) precedes some actual \(s\)-active physical row connected to it by a nonzero old tap**. This is a necessary cut, not an exclusion or a new global floor.

## A paid grade-six test from a grade-four eigenvector

The six genuine columns \(G,s,p,Cp,C^2p\) are independent. A relation for \(C^2p\) in the previous space would make \(F_5\) clock-invariant, contrary to its actual outgoing Hermite gain against \(f_6=7\) (the grade-five argument in the linked equality chart). All six are terminal zero. Since \(e_{14}\in E_5\) has model \(H=XL\) there and \(Ae_{14}=0\), the polynomial numerical column \(JH(c)\), up to sign, is an actual grade-six pure vector. It has nonzero terminal value \(JH(1)=1/30\). Hence
\[
       F_6=G+\langle s,p,Cp,C^2p,JH(c)\rangle .
\]
The eigenclock and the paid tests \(b s= b s^2=b s p=0\) show that \(b s\) annihilates every one of these columns and every clock polynomial (in any degree). The equality \(E_6=F_6+\mathcal P_{\le6}(c)\) proves the claimed inclusion.

Use the actual live weighted transpose \(A^\vee=B_I^{-1}A_{II}^{\mathsf T}B_I\) and \(Y=1-C\); its quadratic seed \(u=A^\vee Y-Y^2/2\) is nonzero at physical 13. The normalized old annihilators \(W_j=B_I^{-1}(V_j|_I)\) have ranks \(1,2,3\), with \(W_1=Ku\) and \(W_{j+1}=W_j+CW_j+A^\vee W_j\) through these two steps (the ghost axes already belong to old \(E_3\)). Thus \(s\in W_2\). If independent of \(u\), it spans \(W_2\) with \(u\); \(Cu\in W_2\) while \(Cs=\theta s\), giving invariance. Away from \(\theta\), \((C-\beta)u=0\); if \(\beta=\theta\), diagonal clock multiplication even forces \(Cu=\theta u\). Since \(p\in W_3\) by its paid grade-four pairings, \(p\notin W_2\) (otherwise the projected and hence full \(F_4\) would be invariant), and \(A^\vee u\in W_2\), it is specifically \(A^\vee s\) that must supply the third direction. Its nonzero value at every off-\(\{\theta,\beta\}\) active \(p\)-row implies the stated literal chronology.

This argument is mathematical from the existing rooted ranks, not an end-to-end native tableau theorem. It neither assumes full order of the reduced reverse nor identifies \(s\) with the outgoing ghost column.
