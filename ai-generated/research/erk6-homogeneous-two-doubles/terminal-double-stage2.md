# The terminal-origin, penultimate-double branch closes

**Theorem.** A six-stage explicit tableau of scalar homogeneous order six over an ordered field with four clocks and two doubles cannot end in the origin. The [terminal-origin, penultimate-singleton branch](terminal-origin.md) is a separate verified calculation. If the penultimate stage is the other double \(x\), the stage 3 and 4 possibilities for its first copy are excluded in the [companion proof](terminal-double-stage34.md). The calculation below excludes the final chronology \((0,x,a,b,x,0)\), where \(0,x,a,b\) are distinct.

Reuse the pair weights \(W_{ab}\), clock masses \(m_a\), and the root notation and normalizations of the stage 3/4 proof. In particular \(b_6=a_{65}=1,\ t=b_5=-\lambda/x\ne0\); the three roots \(\lambda,\eta,\nu\) are \(-1,-2,L\) in any order, where \(L=6(x+a+b)-11\). Put \(V=W_{xx}\), \(H=a_{43}=W_{ab}/m_b\), \(G=a_{32}\), and \(K=t/(720 Hx)\). By the tall path, \(t a_{54}=K/G\). The pair weights give
\[
 a_{42}=(W_{xb}-K/G)/m_b,\quad t a_{53}=F=W_{xa}-m_aG,\quad t a_{52}=V .
\]

## Three scalar identities and the origin residual

At the \(x\)-pole the transfer from stage 2 to stage 5 has quadratic quotient with roots \(\eta,\nu\). Compare its linear coefficient to its highest coefficient. The three terms in the quotient, up to the same nonzero scale, are \(a_{52}\), \(a_{53}G/(x-a)+a_{54}a_{42}/(x-b)\), and \(a_{54}HG/[(x-a)(x-b)]\). After clearing denominators this gives the quartic \(P=0\) in \(G\):
\[
 P=(x-b)FG^3+(x-a)(K W_{xb}G-K^2)/m_b+(\eta+\nu)K H G^2 .
\]
Unlike the earlier incoming-root formulas, this coefficient comparison permits \(\eta\) or \(\nu\) to be zero.

The same two scalar requirements as in the stage 3/4 proof give polynomials \(E_4,F_4\). They are, respectively, the five-vertex normalized sum minus 6 times \(KH G^2\), and the residual of \(X_1^3\) times \(G^2\):
\[
\begin{split}
 E_4&=(F+tH m_b(1-b))G^3-6KH G^2+K(Ha/x+W_{xb}/m_b)G-K^2/m_b,\\
 F_4&=(x^2 aF+abxH m_b)G^3-G^2/48
       +abxHK G+x^2 b(KW_{xb}G-K^2)/m_b .
\end{split}
\]
For the omission sum use \((B_1)_4=m_b(1-b)\) at the singleton. For \(X_1^3\), the four ordered triples among the early nonzero stages give \(abxH(m_bG+t a_{54})+x^2(aFG+b t a_{54}a_{42})\). Subtract \(P/(x-b)\) from \(E_4\), and \(ax^2P/(x-b)\) from \(F_4\), to obtain two cubics \(E_3,F_3\).

There is also a quadratic identity \(O=0\) that avoids a large elimination. Set \(\kappa=r_5=1-(1-x)t\). Since the origin and \(x\) are the only repeated clocks, \(r_6=-1,r_1=1,r_2=-\kappa\), and all other entries vanish. The identities \(r\mathbf q=0\) and \((rA)_1=-2q_6\) give
\[
 W_{00}=\kappa\bigl((a_{51}-x)+2(q_5-q_2)\bigr)
       =\kappa\bigl((2x-1)a_{52}+(2a-1)a_{53}+(2b-1)a_{54}\bigr).
\]
The first equality uses \(W_{00}=a_{61}\); the second uses the stage-5 row sum and the equal \(x\) clocks. Multiplying by \(tG\) gives
\[
 O=\kappa\{(2x-1)VG+(2a-1)FG+(2b-1)K\}-tW_{00}G.
\]
This does not divide by \(\kappa\).

## Exact polynomial check

The two resultants \(\operatorname{Res}_G(E_3,O),\operatorname{Res}_G(F_3,O)\) must vanish even if a degree drops at the actual clocks. As in the companion proof, take their norms by interchanging \(a,b\) in the rational quadratic algebra \(a+b=S,ab=T\). All denominators are defined for both assignments: \(\Delta\ne0\) by four-clock quadrature; \(N'\), the clock differences, and \(x,a,b\) are nonzero; the singleton masses are nonzero by the shifted Gram form; \(H=W_{ab}/m_b\) and its conjugate \(W_{ab}/m_a\) are nonzero since the stage-4 tap is adjacent; \(t\ne0\) by the separate symbolic zero-case proof. In particular the resultant denominators in the displayed formulas are regular under the candidate specialization.

The exact replay, using rational polynomial gcds and no candidate grid, gives the following primitive numerator degrees and monic gcds for those two norms:
\[
 \begin{array}{c|c|c}
 \lambda&\text{degrees}&\text{gcd}\\\hline
 -1&(58,62)&1\\
 -2&(52,54)&1\\
 L&(102,100)&M(x)^4/60^4
 \end{array}
\]
Here \(M(x)=60x^3-110x^2+60x-9\) and \(L=M(x)/\Delta\). The last gcd cannot vanish since \(\lambda=L\ne0\). The [joint checker](terminal-origin-double-check.py) reuses its exact pair and norm arithmetic for all three positions. Thus all terminal-origin chronologies in the two-double family are excluded, without excluding the remaining nonzero-terminal branches.
