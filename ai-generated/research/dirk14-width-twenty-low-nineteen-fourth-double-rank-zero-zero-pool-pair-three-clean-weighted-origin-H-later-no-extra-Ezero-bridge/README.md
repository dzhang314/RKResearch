# The \(H\) fifth and sixth without extra origin force the same numerical \(E=0\)

**Exact scope.** Use the original real width-20 DIRK14 tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double, literal weighted exterior origin and two proper exterior cleans, in the \(\Lambda_{\rm clean}=0\) first-proper-clean straddle of the [\(H\)-prefix theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-prefix-cuts/README.md). Assume no additional actual retained origin before the first pole. If that pole is fifth proper, its actual diagonal is zero and the numerical \(E\) below vanishes. If it is sixth proper, its actual diagonal is zero, the actual fifth tap into the pole vanishes, \(E=0\), and the off-pole fifth is itself explicit. These are bridges, not exclusions of fifth or sixth. Actual extra-origin cases and other profiles are not included.

## 1. Paid rows and the common cubic interpolation

Use the actual principal \(T\) dropping only \(s\), not a pooled method. All other exterior cleans are after the first pole, and the literal weighted origin is at clock zero and has no pure head. Strict proper predecessors are singleton raws in \(R\). All four or five proper heads in the asserted prefixes are live: at an earliest dead proper row the four genuine \(w\mathcal P_3\) reads have zero output, eliminating taps from the at most four preceding live proper heads. The omitted \(Ae_s\) tap is proportional to \(v\), so is zero there. The actual diagonal at that nonzero clock cannot alone integrate both original \(C(2)\) and its zero cubic. Also \(w_\rho\ne0\) for the first pole, since the later pole has nonzero ordinary weight, the ordinary weighted pair sum kills \(w\), and the two \(w\) entries are unequal. These arguments use the original rank flags and the parent first-proper straddle, not weights obtained by pooling.

Write \(r,e,t,d\) for the first four proper predecessors, and \(X\) for the actual fifth proper predecessor only if it exists. Write \(P\) for the monic complementary **cubic**. Use the true primitive results of the [\(H\) fourth ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-fourth-ingress/README.md):
\[
 \begin{gathered}
 p_0=x(x-r)(x-e),\quad W_3=(x-r)(x-e)(x-t),\quad p_1=xW_3,\quad
 W_4=(x-d)W_3,\quad p_2=xW_4,\\
 Jp_0-\lambda P=W_3 U,\quad Jp_1-\mu P=W_3 V,\quad
 U=x/4+c,\quad c\lambda\ne0,\quad V(0)=\alpha_0 c .
 \end{gathered}
\]
Set \(U_d=U(d), B=U_d/d,\ A=1+B,\ \eta=V(d)/d\) (the true fourth diagonal). The actual \(K_Tp_0=0\), explicit \(t\), and fourth row equations give \(A\eta=(d-t)B\); there is no earlier extra origin here. The actual pure flags are \(F_4=K_0+\mathbb Rv,\ F_5=K_0+v\mathcal P_1,\ F_6=K_0+w\mathcal P_3,\ F_7=K_0+w\mathcal P_4\). As in the parent proof, clear the actual \(s\) coordinate by \(e_s\in F_3\); the change of error under \(A\) is in \(F_4\). Thus \(T(xv)\) is a true grade-six \(w\mathcal P_3\) vector, the degree-four scalar error is in \(v\mathcal P_1\) and vanishes at the pole, and the degree-five scalar error lies in \(w\mathcal P_3\). No \(F_7\) bound is used for the grade-six interpolation.

Set \(L_3=Jp_0-W_4/4-U_d W_3\). In the cubic \(H\) case **\(\lambda P=L_3\)** identically, a consequence of \(U=x/4+c\). Thus \(\lambda xv=xL_3\) throughout the strict actual prefix because \(v=P\) on its off-pole \(R\) raws, and both inputs vanish at the literal weighted origin by the factor \(x\). At the pole let \(z\) be the actual diagonal. Scalar exactness for \(xL_3\) gives
\[
                      \lambda T(xv)(\rho)=J(xL_3)(\rho)-z\rho L_3(\rho).
\tag{1}
\]
In particular there is **no** additional \(\lambda Tp_2\) term in (1) for this cubic, even when there is a genuine fifth proper predecessor \(X\).

Let \(\Psi_3\) interpolate \((q-\rho)J(xL_3)(q)/P(q)\) at \(q=r,e,t,d\). The four heads are live, and the \(w\)-multiplier of \(\lambda T(xv)\) is \(\Psi_3+(x-\rho)H_1^*\) for an affine \(H_1^*\), by the actual degree-four scalar error at those rows. Thus its pole value equals \(w_\rho\Psi_3(\rho)\). The genuine \(F_6\) error \(Tp_2-Jp_2=wR_3\) has \(R_3(q)=-(q-\rho)Jp_2(q)/P(q)\) at the same four rows, since \(p_2\) is zero through them. Integration by parts gives
\[
 J(xL_3)=\frac{x^2-t^2}{2}Jp_0-
          \left(\frac{d+t}{2}+U_d\right)Jp_1-\frac34Jp_2 .
\]
Indeed \(x^2p_0=p_2+(d+t)p_1+t^2p_0\), and \(J(xJp_0)=x^2Jp_0/2-J(x^2p_0)/2\). At \(r,e,t\) the first two primitives are polynomial multiples of \(P\). At \(d\) the residual after these terms is \(W_3(d)\) times \(\eta U_d(t-d)/(2w_d)=-\eta^2(d+U_d)/(2w_d)\) in the head-normalized interpolation. This follows by inserting \(V(d)=d\eta\) and \((d-t)U_d=\eta(d+U_d)\). The exact \(K_Tp_1\) trace is \(-\eta^2d\,w W_3/w_d\), paid by its cubic grade-six multiplier, the three genuine zero reads, and the first pivot at \(d\). Therefore with \(K=K_Tp_1(\rho)\), (1) is
\[
 J(xL_3)(\rho)-z\rho L_3(\rho)
      =\frac34\big(Tp_2(\rho)-Jp_2(\rho)\big)+\frac A2 K .
\tag{2}
\]
The derivation uses only four interpolation nodes and all actual input taps for (1).

## 2. First pole fifth: nonzero diagonal would force the excluded \(Q_4\)

In this branch there is no proper \(X\) before the pole. Write \(Q=Jp_0(\rho),\ M=Jp_1(\rho),\ p=p_1(\rho),\ E=(\rho-t)Q-AM\). Exact pole scalar integration and the actual commutators give
\[
 Tp_2(\rho)= z(\rho-d)p,\quad
 K=(\rho-d-\eta)(M-zp)-zM,\qquad
 (\rho-t-z)Q=AM-Bzp .
\tag{3}
\]
For the last equality, the \(T^2p_0\) read is \(B(M-zp)+zQ\), because \(Tp_0\) is zero through the explicit third and the only prior later pivot is \(d\). Thus the actual \(d\)-tap, as well as the possible pole self-tap, has been retained.

Substitute (3) into (2), using \(\rho L_3(\rho)=\rho Q-(\rho-d)p/4-U_dp\) and the exact primitive above. After cancelling the two \(-3Jp_2/2\) terms, the equation is
\[
 (\rho^2-t^2-2z\rho)Q-(d+t+2U_d)M-z(\rho-d)p+2zU_dp
                 = A[(\rho-d-\eta)(M-zp)-zM].
\]
Replace \((\rho-t-z)Q\) by (3). The remaining \(M\) coefficient is \(Az\), and the remaining \(p\) coefficient is zero by \(A\eta=(d-t)B\) and \(U_d=dB\). Thus \(0=z[AM-(\rho-t)Q]=z^2(Bp-Q)\). If \(z\ne0\), we get both \(Bp=Q\) and \(AM=(\rho-t)Q\) without dividing by \(p,Q,M\). They imply
\[
                 ((\rho-t)Q-M)p-MQ=0 .
\]
This is exactly the numerical \(Q_4\) expression of the fourth ingress after its true scalar rescaling. It is contradicted by the [completed numerical fourth theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-fourth-complete/README.md), with the same actual first-three cubic remainders. Its proof needs this numerical equality, not the position of the physical pole. Therefore \(z=0\), and (3) now gives \(E=0\). This use of \(Q_4\) does not treat the actual fourth off-pole \(d\) as a fourth pole.

## 3. First pole sixth: two exact later reads force \(E=L(X)=0\)

For this case the first pole diagonal is zero from the actual grade-seven support test. The input \(f=C(P(c)-v)\) is zero throughout the strict retained prefix (at the literal origin by \(C=0\), at all five proper \(R\) raws by their true shape). Its cleared lift has grade five and scalar \(xP\). The commutator \(K_T f\) lies in \(w\mathcal P_4\): use the grade-six primitive error, advance or clock-multiply it into \(F_7\), and cancel the scalar commutator via \(xJ(xP)-J(x^2P)=J^2(xP)\). The five actual live zero reads annihilate its fourth-degree multiplier. At the first nonzero pivot \(\rho\), \(f(\rho)=\rho P(\rho)\ne0\), so \(-z^2 f(\rho)=0\), giving \(z=0\).

At the true fifth off-pole clock \(X\) write \(\delta_X\) for its diagonal. At that row, substitute the actual two polynomial images \(Tp_0=W_3 U,\ Tp_1=W_3 V\) in \(K_Tp_0=0\) using the two nonzero earlier possible pivots \(t,d\); the \(t\)-advance of \(p_0\) is zero. Eliminating their taps gives
\((X-t)U(X)-A V(X)+\delta_X(BX-U(X))=0\).
Here \(BX-U(X)=c(X-d)/d\), and the first two terms have the exact factor \(X-d\) from the true fourth identity. Cancelling only this actual nonzero difference gives the exact affine fifth diagonal
\[
                 \delta_X=L(X)=-t-A\alpha_0+(d/c)(A V_2-1/4)X,
\tag{4}
\]
where \(V_2=[x^2]V=1/5\) in the cubic case. At the explicit pole, put \(Y=T_{\rho X}p_1(X)\). The actual \(K_Tp_0=0\) gives \(E=(U(X)/X-B)Y=-c(X-d)Y/(dX)\). Hence \(Tp_2(\rho)=(X-d)Y=-dEX/c\). The true commutator read
\[
 K=(\rho-d-\eta)M+Y[d+\eta-X-V(X)/X]
\]
uses the \(d\)-tap on \(M-Y\) and both actual advances. Cancelling the factor \(X-d\) via the polynomial quotient \(((d+\eta)x-x^2-V(x))/(x-d)=-(1+V_2)x+V(0)/d\) gives
\(K=(\rho-d-\eta)M+E[(d/c)(1+V_2)X-\alpha_0]\).

Now use (2) with \(z=0\). It gives
\[
 A K=(\rho^2-t^2)Q-(d+t+2U_d)M-\tfrac32 Tp_2(\rho).
\]
The coefficient of \(M\) cancels because \(A(d+t+\eta)-(d+t+2U_d)=0\). Substitution of the true \(K,Tp_2\) expresses the remainder as \(E[L(X)+X-\rho]=0\), using \(3/2=1+2(1/4)\) and \(A=1+1/4+c/d\). This equation does not divide \(E\).

The degree-five input \(p_2\) has \(K_Tp_2\) in the grade-seven \(w\mathcal P_4\) band. Its first four strict zero reads and the actual first input pivot \(X\) give multiplier \(-L(X)^2 X W_4/w_X\). Its actual pole read is \((\rho-X-L(X))Tp_2(\rho)\), since the fifth is the only earlier possible \(p_2\) pivot and the pole is explicit. If \(E\ne0\), the masked relation would give \(L(X)=\rho-X\ne0\) and a zero pole read, contrary to this nonzero multiplier, \(W_4(\rho)\ne0\), and \(w_\rho\ne0\). Thus \(E=0\). Then \(Y=0\), and the same zero pole read forces \(L(X)=0\). This proves the asserted sixth bridge and does not claim that the numerical \(E=0\) system is inconsistent.
