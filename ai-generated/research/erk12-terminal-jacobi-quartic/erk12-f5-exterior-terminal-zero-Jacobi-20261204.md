# Terminal blindness and a universal Jacobi trace in the exterior F5 chart

This is a separate continuation of the exact actual grade-seven filter. It assumes the same real rank-one exterior F5 architecture, actual order twelve, and the generic common-factor branch where \(S_7^\perp=T(T-\zeta)P_3/(KP')\) on the honest clocks. Neither the coprime simultaneous degree drop nor a lower-rank common-factor branch is covered without further analysis. The scored retained reflected-zero endpoint \(w\) remains a nonzero-score physical stage with its separate mirror tap; the conclusion \(L_w=0\) only concerns the rough extension \(L=B e_r\) in the base rows.

## Terminal blindness

The actual grade-seven space contains \(L,TL\). Its four annihilator rows therefore imply, on the eleven honest nonendpoint nodes,
\[
              (T_i-\zeta)L_i=p(T_i),\qquad
                   p(1)=0,\quad \deg p\le6.
\]
Indeed the annihilator equations on both \(L,TL\) say that the divided vector \((T_i-\zeta)L_i/(T_i-1)\) is orthogonal to barycentric rows of degrees zero through four, hence is the evaluation of a polynomial of degree at most five. This representation includes the possible coincident honest node \(T_i=\zeta\); it does not assume a division by \(T_i-\zeta\) there.

The two exact signed square conditions give \(\langle L,(T-\zeta)L\rangle=0\), and the exact \(L\) moments through degree six give \(\langle L,p\rangle=0\). Here \(\langle u,v\rangle=\sum\lambda_i u_i v_i\) uses the scalar honest/old-origin/terminal weights, with the equal signed rough corrections canceled. Only the terminal can distinguish the two expressions, so
\[
                 \lambda_w L_w\bigl(-\zeta L_w-p(0)\bigr)=0.
\]
If \(L_w\ne0\), the relation with \(p\) extends to the terminal, as well as the old origin where both sides vanish. Test it against \(p/(1-T)\) using the signed \(L\) moments and the exact degree-eleven scalar rule. This gives \(\int_0^1(1-T)(p/(1-T))^2=0\), forcing \(p=0\). Then \(L\) can be supported only at the clock \(\zeta\), which contradicts its exact zeroth moment and nonzero first honest value. Thus **\(L_w=0\)**.

## The universal polynomial and fixed terminal score

With \(L_w=0\), test the polynomial relation on \(Tq\) for each \(q\in P_4\). The omitted terminal vanishes in this moment. Thus \(p=(1-T)k\), where \(k\) is orthogonal to \(P_4\) for the positive weight \(T(1-T)\). The polynomial is nonzero by the same one-clock argument. Up to its nonzero scale,
\[
 k(T)=(2T-1)(66T^4-132T^3+84T^2-18T+1),\qquad p(T)=(1-T)k(T).
\]
All five roots of \(k\) are simple in \((0,1)\). Comparing the zeroth and first \(L\) moments with this relation gives \(\lambda_w p(0)=\int p\), hence \(\lambda_w=1/42\). This is a terminal **score**, not a tap: the separate mirror transmission remains \(-a/\lambda_w=-42a\ne0\).

Terminal blindness does **not** give an extra \(L\) moment. The weighted eleven-clock numerator for \(\lambda_i L_i\) has degree at most three. The twelfth scalar moment is still free at this level; the seven-node Lobatto functional is one useful choice because its moment twelve is \(1/13+1/9513504\). In the more general construction below, changing this moment changes the quartic leading coefficient of the signed numerator.

On the eleven honest nonendpoint nodes, define
\[
       g(T_i)=\lambda_i p(T_i)P'(T_i),\qquad
       h(T_i)=\lambda_i L_i P'(T_i).
\]
These have degrees at most four and three respectively, and \(g=(T-\zeta)h\). Away from the exceptional \(\zeta=1\) and interior Jacobi coincidences, the signed square and \(\langle L,[p(T)-p(\zeta)]/(T-\zeta)\rangle=0\) imply \(h(\zeta)=0\) by partial fractions. Thus \(g\) has a double root at \(\zeta\). At a nonterminal honest/Jacobi coincidence the same conclusion follows: the local error relative to the polynomial quotient \(p/(T-\zeta)\) can live only at that node; the signed square forces either zero error or zero \(L\) there, and zero error everywhere would contradict the positive \(T\)-weighted moment. Consequently that node has \(L_i=0\), again giving \(h(\zeta)=0\). An interior Jacobi root which is not an honest clock is impossible, since the polynomial quotient alone gives the same positive contradiction. The additional endpoint \(\zeta=1\) is a separate case; the double-root claim is not made there.

In the nonresonant case the polynomial rule is practically useful: prescribe the values of \(P\) at the five Jacobi roots \(\sigma_j\) by
\[
       g(\sigma_j)
          = m_j(\sigma_j-1)k'(\sigma_j)P(\sigma_j),
\]
where \(m_j\) are the interior weights of the seven-node Lobatto rule. A prescribed quartic \(g\) with its double root uses the scalar moment twelve obtained from Lobatto by adding
\[
                   \mu_{12}-\mu_{12}^{\rm Lobatto}=-g_4/132,
\]
where \(g_4\) is the coefficient of \(T^4\) in \(g\) for the displayed normalization of \(p\). Indeed \(\sum_i \lambda_i T_i^6p(T_i)=g_4\) by barycentric interpolation, while \(\int T^6p=1/72072\) and \(p\)'s leading coefficient is \(-132\). These facts leave the cubic \(g_4=0\) a convenient sufficient scalar subfamily, not a necessary gate.

The first literal honest clocks \(b,x=-b/(2(1+b)),y\) determine the quotient ratios of \(L\) and hence \(\zeta\) and a finite cubic in \(y\). This is a construction route, not an existence claim for the remaining raw rows.

The order-eleven marked common-root witness in `erk12-f5-exterior-marked-common-root-audit-20261204.py` verifies the lower preparation only; it does not pass this terminal/Jacobi grade-seven extension or the higher original pairings.