# Real DIRK14 width 19, the M₅ chart with two reverse axes has no zero forward core

This is a **complete exclusion of the scoped \(k=2,z=0\) face**, not of the general reverse-core-bearing chart or of width 19. Use the literal real terminal-one \(C(2)\), full-\(E_{11}\) rank shape
\[
 (\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19),\qquad
 (k,z)=(\dim U_r,\dim U_f)=(2,0).
\]
All the corresponding true low forward/reverse strips and endpoints are those of the [M₅ zero-forward residual](../dirk14-m5-zero-forward-nine-head-residual/README.md). In particular \(M_j=\operatorname{Ann}E_{13-j}\), \(M_4\subset U_r+\mathbb Rq\), \(d\in M_3\subset U_r\), \(M_5=U_r+q\mathcal P_1\), \(M_6=U_r+q\mathcal P_2\), and \(M_7^0=U_r+q\mathcal P_3\). The proof does not assume \(f_5=3\); the previously known saturated-fifth exit is compatible but unnecessary here.

That residual supplies exactly 17 literal physical classes (nine head, eight clean), two excess physical copies in any arrangement, and \(B_\infty=\operatorname{Ann}U_r\) exactly their class space. Write \(G=xD\), \(D=L_7'/56\) for the fixed Lobatto derivative, and \(H=L_6+L_7\) for the fixed grade-eight scalar leak. The forward cubic and its true square satisfy \(h=wH_f(c)\), \(h^2=wP_4(c)\), with \(\deg H_f\le1\), \(\deg P_4\le4\), and \(P_4\) coprime to \(G\). The true terminal is
\[
 e_s=G(c)+wS(c),\quad
 H_f^2G+SP_4=\gamma H_*,\quad \gamma\ne0,
\]
where \(H_*\) is the degree-nine squarefree head hull and \(\deg S\le5\). The ordinary **class pools** on the eight clean classes are the positive Lobatto weights \(\beta\), and every head ordinary class pool is zero. Individual physical weights in any class may be positive, negative or zero. The genuine signed reverse reads already yield \((qw)_{\rm pool}(\xi)=\eta/H_*'(\xi)\) on the head clocks and \(q_{\rm clean}(r)=-\eta\gamma/[P_4(r)G'(r)]\ne0\) on the seven clean \(G\)-classes. Only the clean terminal has zero pooled \(q\). All uses of these formulas below are at their paid physical classes, allowing numeric coincidence of a clean and a head clock.

## 1. If \(M_4\ne U_r\), the true grade-nine products force a forbidden cubic fit

In this case \(M_4\subset U_r+\mathbb Rq\) has a member with nonzero \(q\)-component. For every polynomial \(R\) of degree at most four the actual \(h\odot wR(c)\) costs grade \(3+6=9\), since \(F_6=w\mathcal P_4\). It is constant on each of the actual physical classes. The \(U_r\)-part of the annihilating row therefore vanishes on it, so its \(q\)-pairing is zero:
\[
 \sum_{\xi\text{ head}}\frac{h(\xi)R(\xi)}{H_*'(\xi)}=0
                   \qquad(\deg R\le4).
\]
The nine-node interpolation polynomial of the actual head \(h\)-values consequently has degree at most three: if its degree were \(j\in\{4,\dots,8\}\), choose \(R=x^{8-j}\), so the displayed highest divided difference is its nonzero leading coefficient. Denote the fit by \(V\); it is nonzero since the true \(h\) is nonzero and zero off the head. At each head clock \(H_f G+SV=0\) by the true terminal identity, also at any active forward pole without division. This polynomial has degree at most eight, so its nine head zeros make it an identity. If \(H_f\) is constant, \(V\mid G\) of degree at least two; otherwise \(V\) is a cubic divisor of \(H_fG\) with at least two distinct \(G\)-roots. Thus \(V(c)-h\) is a genuine grade-three clean contrast with at most six supported labels and a nonzero scalar model. Its localization budget is at most eight. The [literal clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md) proves it impossible, irrespective of duplicate placements or individual signed weights.

## 2. The first two ordinary clean pivots fix the forward projective quartic

For the rest assume \(M_4=U_r\), so the genuine \(E_9\) is now the class space. Construct the actual grade-four \(\Theta=P_4(c)-H_f(c)h\). It is zero on all head rows by the genuine square, including at an active pole, and equals \(P_4(c)\) on all clean rows. Let \(u,v\) be the first two distinct interior clean clocks in true ordinary physical chronology, using the earliest physical representative at each. They do exist among the six fixed proper \(D\)-roots; the ordinary origin is at zero and the literal terminal is last. The model \(P_4\) is nonzero at both.

The first pivot \(c\Theta\) has zero diagonal at \(u\) by its true grade-seven commutator \(K_A=CA-AC-A^2\); at a first pivot that diagonal read is minus its square times the input. The second pivot \(c(c-u)\Theta\) has commutator through \(F_8\); it is literally zero at the earlier \(u\), killing its only scalar \(H\)-line since \(H(u)\ne0\). Thus the actual diagonal at \(v\) is zero as well. Earlier copies at the first clock are killed in the second pivot input. The first two primitive inputs \(c\Theta,c^2\Theta\) at \(u\), and \(c(c-u)\Theta\) at \(v\), are all exact through \(F_7\), so the ideal primitives are zero. The two highest inputs \(c^3\Theta,c^2(c-u)\Theta\) have primitive errors through \(F_8\) with a common scalar \(H\)-coefficient, because their difference costs only grade six before advancing. We have the five true equations
\[
 \begin{aligned}
 J[xP_4](u)&=J[x^2P_4](u)=J[x(x-u)P_4](v)=0,\\
 J[x^3P_4](u)+\lambda H(u)&=J[x^2(x-u)P_4](v)+\lambda H(v)=0,
 \end{aligned}
\]
with \(J\) based at zero in the ordinary clock. The five-by-six homogeneous coefficient matrix on the five coefficients of \(P_4\) and \(\lambda\) has rank five. For example adding the **synthetic** row \(J[x(x-u)(x-v)P](1)+\lambda H(1)\) gives a nonzero determinant for all 30 ordered fixed pairs. This row is a rank witness only, not a tableau order condition. Let \(\widehat P\) be the first five entries of its signed maximal-minor vector. This is a nonzero scalar multiple of the actual \(P_4\); it is evaluated explicitly by the replay, at every fixed pair \((u,v)\).

## 3. On the true reverse quotient, the only unknown cubic tap cancels

Read the actual reversed transpose \(N\) in reverse physical order with \(y=1-c\), \(Y\) its clock diagonal and \(v_{\rm phys}\) the ordinary weights in that order. The genuine scalar primitive \(N(v_{\rm phys}P(Y))-v_{\rm phys}(JP)(Y)\) lies in \(M_{\deg P+1}\). In this section \(J\) integrates from zero in the reverse clock. Quotient by the within-class zero-sum rows \(U_r\) using **the last** real reverse representative of each physical class. Thus \(\pi\) takes the class sums, \(E\) inserts at those last reps, and \(\pi N E=:N'\) is lower triangular in their order. Indeed if a retained column is later than a retained row, it is later than every row being summed. The removed projection \(Q=I-E\pi\) has image \(U_r\), commutes with \(Y\), and \(\pi\) commutes with clock polynomials. This quotient is a device to evaluate true weighted reverse reads, not a claimed reflected rooted RK method.

Put \(\beta=\pi v_{\rm phys}\), \(W=\pi q\). All retained head rows have scalar base \(\beta=0\); the actual retained ordinary bases are the nonzero clean Lobatto pools. Hence a row sum on \(\beta P\) uses only prior/current clean clocks (any number of intervening head-only rows is allowed). For \(\deg P\le3\), the genuine reverse error through \(M_4\) is killed by \(\pi\), so the only correction is \(-\pi NQ(v_{\rm phys}P)\). Since \(U_r=M_4\), \(\pi N U_r\subset W\mathcal P_1\), and \(N d\in M_4=U_r\), this image has rank at most one. It is nonzero: otherwise the exact \(y,y^2\) primitives on the first nonzero scalar-base clock would force its single own diagonal to be both \(y/2,y/3\) by causality. It is therefore a line \(W L(y)\), for affine \(L\), and there is one linear functional \(\ell\) on \(\mathcal P_3\) with
\[
    N'(\beta P)-\beta JP = W L(y)\ell(P),\qquad \deg P\le3 .
\]
For \(P=y^4\) the primitive error now genuinely in \(M_5\), and the same correction in \(\pi M_5\), give
\[
                  N'(\beta y^4)-\beta y^5/5=W B(y),\quad \deg B\le1 .
\]
Neither statement assumes signs of the raw \(b_i\) or of \(q\).

Let \(a,b,c\) denote the first three **nonzero** clean base clocks in the retained reverse chronology. They are distinct interior \(D\)-roots (the literal forward origin belongs to the clean \(y=1\) class whose last reverse representative is literal last). At each of these define
\[
  V_x=\widehat P(1-x)\,G'(1-x)\,\beta_{1-x}.
\]
These are nonzero. By the actual residue formula and the common scaling of \(\widehat P\), we may rescale the reverse head \(W\) by one common nonzero factor so that \(W_x/\beta_x=1/V_x\). Affine \(L,B\) absorb that normalization.

The polynomial \(P_1=y(y-a)\) is zero throughout the scalar input prefix including \(a\), with \(JP_1(a)=-a^3/6\ne0\). Thus \(\ell(P_1)\ne0\); normalize it to one, scaling \(L\) accordingly. The row on \(yP_1\) gives \(\ell(yP_1)=a/2\). The same nodal test \(P_2=y(y-a)(y-b)\) at \(b\) gives, with \(K(x)=L(x)/V_x\),
\[
        K(a)=a^3/6,\qquad K(b)=-J P_2(b)/(a/2-b).
\]
The only half-clock divisor here is nonzero on the exact fixed grid, as checked at the split places; no donor clocks have been substituted. Thus the needed \(L(a),L(b)\) are fixed by \(V_a,V_b\). On anchored cubics all remaining freedom of \(\ell\) is
\[
         \ell(P)=\ell_0(P)+s\,P(a)/a,\qquad
         \ell_0(y)=0,\quad\ell_0(y^2)=1,\quad\ell_0(y^3)=3a/2 .
\]
This follows immediately by using \(\ell(y)=s\) in the two preceding relations. It retains any sign and placement of the late physical weights.

For \(x=a,b,c\), let \(R_x\) be the anchored polynomial of degree \(1,2,3\) respectively matching \(y^4\) on the prefix clean proper nodes through \(x\). These are the elementary remainders modulo \(y(y-a)\), \(y(y-a)(y-b)\), or \(y(y-a)(y-b)(y-c)\), respectively. Thus at this actual numerical row \(N'(\beta y^4)=N'(\beta R_x)\) with all head-only rows automatically zero. The previous two primitive identities give
\[
 B(x)=V_x\bigl(JR_x(x)-x^5/5\bigr)+L(x)\ell(R_x).
\]
Since \(R_x(a)=a^4\) at all three rows, the free tap component is identically \(s a^3L(x)\), an affine function of \(x\). It cancels from the three-point affine comparison. The wholly fixed algebraic necessity is that the three values
\[
 B_0(x)=V_x\bigl(JR_x(x)-x^5/5\bigr)+L(x)\ell_0(R_x),
                \qquad x=a,b,c
\]
are affine, with \(L\) evaluated via \(L(a)=V_aK(a),L(b)=V_bK(b)\). This condition does not depend on donor support, ratios, completions, or the number of physical copies in a class.

## 4. Exact replay, with no unknown tableau specialization

For each of the 30 ordinary ordered pairs \((u,v)\) and 120 reverse ordered triples \((a,b,c)\), the script constructs \(\widehat P\) via integer/rational cofactor formulas, \(\beta\) from the fixed scalar cardinals, and the exact algebraic necessity
\[
   (b-a)\bigl(B_0(c)-B_0(a)\bigr)
       -(c-a)\bigl(B_0(b)-B_0(a)\bigr)=0 .
\]
The cleared expression has **no division by any \(\widehat P(1-x)\)** and divides no unknown physical tableau coefficient. All 3,600 values are nonzero at each of the completely split primes 202751 and 202987; their products are respectively **29895** and **178144**. The replay checks six simple \(D\)-roots, nonzero denominator guards and the synthetic six-row determinants at both places. Every fixed expression is integral at a prime above either place after the tested divisions. All ordered assignments are included, so the product is a symmetric expression in the six fixed algebraic roots. A single vanishing genuine real value would force its full product zero and hence zero in the checked reduction. Hence the necessary quartic affinity cannot occur. This excludes \(M_4=U_r\), finishing the specified \(k=2,z=0\) face together with §1.

    python3 -B replay.py
    lean -j1 AffineTap.lean
    sha256sum -c SHA256SUMS

Arithmetic and the donor-free cancellation are replayed exactly. The stock Lean module verifies the denominator-free tap identity and the affine cancellation; the roots, true flagged grades, and chronological tableau argument above are mathematical, not an end-to-end native theorem.
