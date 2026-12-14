# Scalar homogeneous ERK6: a terminal nonzero double cannot follow the origin

**Theorem.** Suppose a six-stage explicit tableau over an ordered field has scalar time-dependent homogeneous order six and four clocks, two doubled. If it contains no clock 1, it cannot have chronology \((0,\operatorname{perm}(x,a,b),0,x)\), where \(0,x,a,b\) are distinct. This treats the other double at the origin and a late copy of it at stage 5. It is not a claim about a penultimate singleton or a penultimate nonzero double.

## The common pair and tail reductions

Quadrature gives the same node formulas \(S=a+b=(12x^2-15x+4)/\Delta\), \(T=ab=(15x^2-20x+6)/(5\Delta)\), and \(\Delta=10x^2-12x+3\ne0\) from the general four-clock argument. To see the last guard directly, Cramer's relation at \(\Delta=0\) gives \(12x^2-15x+4=0\), then \(x=2/3\), contradicting \(\Delta=-5/9\). Let \(s=x+S\), \(L=6s-11\). Use the pair-path weights \(W_{ij}\), masses \(m_i\), and their exact formula from the [pair Gram invariant](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md), with singleton clocks \(a,b\).

Apply the affine equal-clock similarity to normalize \(b_6=a_{65}=1\). First normalize \(b_6\) on the \(x\)-fiber and then \(a_{65}\) on the origin fiber. The second normalization does not change \(b_6\); both are possible by the tall path. Set \(t=b_5\). At infinity the penultimate tail is \(t-u/x\), so \(\kappa=xt\) is a root of
\[
 f(u)=u^3+(14-6s-6x)u^2+(30sx-18s-54x+35)u+6sx-12s-12x+22 .
 \tag{1}
\]
At the nonzero double the corresponding cubic is \((u+1)(u+2)(u-L)\). These are \(720Q_0/u,720Q_x/u\) from the same complement-polynomial formula. The no-1 premise is used below only to eliminate an \(x-1\) factor.

For an early nonzero clock \(j\), let \(U_j\) be its origin tap, and let \(V_j=t a_{5,\operatorname{early}(j)}\). Pair summation gives
\[
 V_a=W_{0a}-m_a U_a,\quad V_b=W_{0b}-m_b U_b,\quad
 V_x=W_{0x}-m_0+W_{00}+m_a U_a+m_b U_b. \tag{2}
\]
The last line subtracts the aggregate adjoint weight \(m_0\) going out of the origin fiber. Equivalently \(V_x+V_a+V_b=-W_{00}\), by the stage-5 row sum. These equations do not divide by \(t\). The tap from the early \(x\) to the terminal \(x\) is \(W_{xx}\) because the terminal weight is 1. For a singleton \(j\), the tap from \(j\) to stage 6 is its adjoint mass \(m_j(1-j)\) minus its shared early-column contribution minus \(V_j\). In particular this tap is independent of \(t\) once the early rows are chosen.

Write \(G=a_{32},H=a_{43},J=a_{42}\), and denote the chronological early nonzero clocks by \((u,v,w)\). The five-vertex normalized path sum, when \(t\ne0\), gives
\[
 \frac v{Gu}+\frac J{HG}+\frac{V_v}{V_w H}
    +720HG u\,m_w(1-w)=6 . \tag{3}
\]
Indeed the last two omission terms sum to \((B_1)_4/a_{54}\), and the tall path makes \(a_{54}=1/(720HGu)\). The stage-4 adjoint weight is \(m_w(1-w)\) even when it is the first \(x\). For the monomial \(X_1^3\), the two origins disappear. Its only four possible paths among the four nonzero stages give
\[
 u v G[b_4 H w+a_{63}x]+a_{64}w x(uJ+vH)=1/48 . \tag{4}
\]
This is the same pair of omit-five and mixed-rate tests in all chronologies.

## Zero penultimate weight

If \(t=0\), \(W_{00}=0\). The pair formula gives \(W_{00}=U(x)/[72x^2(15x^2-20x+6)]\), where \(U=30x^4-120x^3+146x^2-66x+9\); the denominator is nonzero by distinct nonzero nodes. Thus \(U(x)=0\). For a singleton \(a\) at stage 2, (2) requires \(W_{0a}=m_a a\). If the first \(x\) is stage 2, (2) instead fixes \(G=a-W_{0a}/m_a,\ H=W_{ab}/m_b,\ J=b-H-W_{0b}/m_b\) and (4) applies. In both cases, the norm of the alleged zero quantity is a rational function with numerator and denominator individually coprime to \(U\). The exact numerator/denominator degree pairs are \((14,14)\) and \((20,16)\), respectively.

## Nonzero weight, first x at stage 4 or 3

At stage 4 the order is \((a,b,x)\), \(G=W_{ab}/m_b\), and the two roots \(\eta,\nu\) of the normalized incoming quotient are nonzero. It gives
\[
 H=\frac{x(x-a)(x-b)}{aG\eta\nu},\qquad
 J=\left(-1/\eta-1/\nu-\frac{Hb}{x(x-b)}\right)\frac{x(x-a)}a.
\]
Apply (3) with \(V_v=V_b,\ V_w=V_x\), and (4) becomes \(abxG[m_b(1-b)-V_b]+x^2W_{xx}(aJ+bH)=1/48\). After multiplying the omitted-path residual by \(V_x H\), the two residual norms have numerator degree pairs \((30,28),(38,26),(38,26)\) and gcd 1 for incoming pairs \((-1,-2),(-1,L),(-2,L)\).

At stage 3 the order is \((a,x,b)\). Its single incoming root \(\eta\ne0\) fixes \(G=-x(x-a)/(a\eta)\); \(J=W_{ab}/m_b\) is fixed. Using (2), \(V_b=W_{0b}-m_b(b-J-H)\) and \(V_x=-W_{00}-V_a-V_b\) are affine in \(H\); \(a_{64}=W_{xb}-m_bH\). Comparing the linear and highest coefficients of the double-\(x\) transfer through \(b,0\) gives
\[
 P(H)=720 H^2Ga V_b x\,a_{64}+(x-b)V_x+(\nu+\omega)H V_b=0
\]
for the two remaining roots \(\nu,\omega\). Multiply (3) through by \(V_bH\) to get a cubic residual \(E\), and use (4) for a quadratic residual \(F\). The norms of the resultants \(\operatorname{Res}_H(P,F),\operatorname{Res}_H(E,F)\) have numerator gcd \(x^4\Delta^7/10^7\) for \(\eta=-1,-2\), and \(x^4\Delta^{12}/10^{12}\) for \(\eta=L\); neither can vanish. Leading-degree drops cause no difficulty since the Sylvester resultant evaluated at any common root is zero.

## Nonzero weight, first x at stage 2: two linear equations

Now the order is \((x,a,b)\) and \(H=W_{ab}/m_b\). Write \(V=V_b\), \(F=V_a=f_0+m_a G\), \(f_0=W_{0a}-m_a a\), \(v_0=W_{0b}-m_b(b-H)\), and \(J=(V-v_0)/m_b\). Put \(A=m_a(1-a)-W_{ab}\), \(B=m_b(1-b)\), and \(h_0=1/(720x^2)\). Then \(a_{63}=A-F,\ a_{64}=B-V,\ V_x=-W_{00}-F-V\). The tall path gives \(GV=\kappa h_0/H\).

Denote the omit-five equation multiplied by \(GVH\) by \(E\), the \(X_1^3\) coefficient residual divided by \(x^2\) by \(C\), and the quadratic and linear transfer coefficient equations by \(P_2,P_1\). Direct substitution yields
\[
\begin{split}
 E &= GF+VJ+HB\kappa G/x+HaV/x-6h_0\kappa,\\
 C &=-aGF-bVJ+c_GG+c_VV+c_0,\\
 P_2 &=(x-b)GF+(x-a)VJ+H\kappa BG-h_0[\kappa^2+(3-L)\kappa],\\
 P_1 &=\kappa[(x-b)(A-F)G+(x-a)(B-V)J]+(x-a)(x-b)V_x-(2-3L)h_0\kappa,
\end{split}
\]
where \(c_G=aA+abW_{ab}/x,\ c_V=b(1-b)-abH/x,\ c_0=-b(1-b)v_0+abHB/x-15h_0\). To obtain \(P_2,P_1\), compare the double-\(x\) transfer through \(a,b,0\) to the cubic with roots \(-1,-2,L\) and leading term \(1/[720x^2(x-a)(x-b)]\).

The crucial point is that \(C+P_2-(x-S)E\) and \(P_1+\kappa P_2\) are **linear in \(G,V\)**. If these equations are \(A_iG+B_iV+C_i=0\), set \(d=A_1B_2-A_2B_1\), \(g_N=B_1C_2-B_2C_1\), \(v_N=A_2C_1-A_1C_2\). Their consequences \(dG=g_N,\ dV=v_N\) hold without assuming \(d\ne0\). Thus the following two expressions must vanish:
\[
\begin{split}
 R_1&=g_Nv_N-d^2\kappa h_0/H,\\
 R_2&=m_a g_N^2+v_N^2/m_b
       +d[(f_0+HB\kappa/x)g_N+(Ha/x-v_0/m_b)v_N]
       -6h_0\kappa d^2 .
\end{split}
\]
The second is the scaled omit-five equation. This removes \(G,V\) entirely; the only new algebra variable is the one infinity-tail root \(\kappa\).

## The two norms and their guards

First reduce \(R_1,R_2\) in the monic cubic algebra over the singleton quadratic algebra, with \(\kappa\) satisfying (1). Compute the determinant of multiplication in basis \(1,\kappa,\kappa^2\). If the expression vanishes at the actual root then its multiplication determinant must vanish there, including repeated roots; equivalently the norm is the product over the three roots with multiplicity. No determinant from the linear system is inverted. Take the second norm by exchanging \(a,b\) in the quadratic \(a^2-Sa+T=0\); for \(p+qa\) it is \(p^2+S p q+Tq^2\). The two rational numerators over \(\mathbb Q[x]\) both have degree 204 and their exact gcd is \((x-1)^8\). This is impossible without clock 1.

All norms are evaluated where both conjugate expressions are defined. The four distinct clocks pay \(x,a,b,a-b,x-a,x-b,N'(i)\), and their shifted quadrature form gives \(a m_a,b m_b>0\) (test \(t\) times a squared quadratic cardinal polynomial). The base \(\Delta\) is paid above. Every divided adjacent tap is nonzero by the tall path; \(H=W_{ab}/m_b\) or \(G=W_{ab}/m_b\) and its conjugate are nonzero when used, since in that case the singleton edge is adjacent. The required incoming roots are nonzero because the incoming quotient has constant 1. The stage-4 maximum-degree calculation does not assume the conjugate of \(V_x\) is nonzero: the check clears its explicit denominator before taking the norm. Thus no extra field extension or root ordering assumption enters. The checker uses rational polynomial gcds, not a clock sample or numerical fit.
