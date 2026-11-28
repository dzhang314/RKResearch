# Eight-clock all-dirty strict SDIRK8: double-fibre rank and the canceled pure covector

Assume a strict ten-stage SDIRK tableau over a characteristic-zero field, of ordinary order at least eight, with every physical quadratic defect nonzero and exactly eight different clock labels. Use the [all-dirty complete intersection](../sdirk-eight-all-dirty-clock-census/README.md) and its [exact fibre residues](../sdirk-eight-all-dirty-clock-census/FIBRE-RESIDUES.md). In diagonal-one centered coordinates \(t=x-m,\ 2m=1/\gamma\), write the two paid equations
\[
 U=L_4(t)-g(A_2(t)+Bg),\qquad
 V=L_3(t)-g(D_3(t)+F(t)g).
\]
Here \(B\ne0\), \(\deg(A_2,D_3,F)\le(2,3,1)\), \(P=BD_3-FA_2\), and \(Q=BL_3-FL_4\). The notation \(F\) here is the coefficient polynomial of \(g^2\) in the relation, not the forward zero-profile space. There are exactly two doubled labels \(d_1,d_2\) and six singleton labels: every label has at most two distinct physical pairs, and there are ten physical pairs. All literal weights are nonzero. This packet gives structural and chronological necessary conditions; it does not exclude the entire eight-label branch.

## Reduced graph and grouped masses

Let \(D(t)=(t-d_1)(t-d_2)\). The exact elimination relations give
\[
 P=D\pi,\qquad Q=D\theta,\qquad
 W=D^2S,\quad S=L_4\pi^2-A_2\pi\theta-B\theta^2 .
\]
In particular \(0\ne\pi\) has degree at most one and \(\theta\) has degree at most three. The exact clock decic \(W\) has exactly the physical multiplicities, so \(S\) has degree six, its six simple roots are the singleton labels, and \(S(d_i)\ne0\). At a singleton \(s\), \(\pi(s)\ne0\) and the actual defect is \(\theta(s)/\pi(s)\ne0\).

* If \(\pi\) is constant, \(\theta\) is cubic: otherwise \(S\) has degree at most four.
* If \(\pi\) is linear, it is coprime to \(\theta\). Otherwise \(\theta=\pi R\) for a polynomial of degree at most two; all six singleton labels would be roots of the polynomial \(L_4-A_2 R-BR^2\) of degree at most four. Its vanishing identically would contradict \(S\ne0\).

Let \(\boldsymbol\nu=\mathbf b\odot\mathbf g\), and \(H_3=I(L_3^2)=4m^6/175\), with \(I\) the normalized centered ordinary moment. The pure Cauchy fractions are
\[
 \sum_i\frac{\nu_i}{T-t_i}=\frac{BH_3\pi(T)}{D(T)S(T)},\qquad
 \sum_i\frac{\nu_i g_i}{T-t_i}=\frac{BH_3\theta(T)}{D(T)S(T)}.
\]
At each D label \(d\) the two grouped masses are respectively \(BH_3\pi(d)/(D'(d)S(d))\) and \(BH_3\theta(d)/(D'(d)S(d))\). Thus there is at most one canceled pure clock mass, and it occurs exactly when the root of a linear \(\pi\) is one of the two doubled labels. Singletons do not cancel. At a canceled D the individual two \(\nu\)'s are precisely nonzero opposites and the grouped next residual moment is nonzero.

Set \(\mathbf e=\pi(\mathbf t)\odot\mathbf g-\theta(\mathbf t)\). It vanishes at the six singletons. At either double its two physical entries obey
\[
 e_1 e_2=-S(d)/B\ne0,\qquad
 \nu_1 e_1+\nu_2 e_2=0,\qquad
 \nu_1e_1^2+\nu_2e_2^2=\frac{H_3\pi(d)}{D'(d)} .
\]
The first assertion uses \(g_1g_2=-L_4(d)/B\), \(g_1+g_2=-A_2(d)/B\); the second uses the pure Cauchy fractions; the third follows by reducing each \(e_j^2\) using the two-value quadratic. No \(1/\pi(d)\) is needed. In particular the two entries agree at a canceled double, where they both equal \(-\theta(d)\ne0\).

Let \(\mathcal C\) be the eight-dimensional space of all clock-constant columns and use the nondegenerate diagonal bilinear pairing with entries \(\nu_i\). Then
\[
 \mathcal C^{\perp_\nu}=\langle\mathbf e,\ \mathbf t\odot\mathbf e\rangle .
\]
Indeed the orthogonal complement consists of a separate one-dimensional zero-mean line at each double, and \(\mathbf e,\mathbf t\odot\mathbf e\) are independent by the two distinct labels and the nonzero physical \(e\)'s. The two localized generators
\[
 \mathbf e_d=\frac{\mathbf t-d'\mathbf1}{d-d'}\odot\mathbf e,\qquad
 \{d,d'\}=\{d_1,d_2\},
\]
are orthogonal, with the norms just computed. When neither aggregate cancels, \(\mathcal C\) and its complement split orthogonally and are each nondegenerate. When \(d\) cancels, the intersection is exactly the line of its two-copy indicator \(\mathbf1_d\); their sum is the codimension-one space constant on that literal pair. Its annihilator is the literal difference covector, proportional to \((\nu_i\,\mathbf1_d(i))_i\). This is a rank loss on a doubled label, not a zero physical weight.

## Exact graded clock sweeps and leading-prefix pivots

Let \(E_j\) denote the actual weighted-degree-at-most-\(j\) evaluation space at the physical pairs, and \(\Pi_j\) the scalar polynomial clock evaluations of degree at most \(j\). The tied all-dirty ranks through \(j=6\) are \(1,2,4,6,8,9,10\). By ordinary pure polynomial tests \(E_j\perp_\nu E_{5-j}\), with equality of annihilators by these complementary dimensions. In particular \(E_4=E_1^{\perp_\nu}\), \(E_5=E_0^{\perp_\nu}\).

The two differences of values at the doubled labels have rank two on \(E_3\): the columns \(\mathbf g,\mathbf t\odot\mathbf g\) give a two-by-two Vandermonde times the two nonzero defect differences. The map has kernel precisely the clock-constant vectors. Thus \(E_3\cap\mathcal C=\Pi_3\), and \(E_4\cap\mathcal C,E_5\cap\mathcal C,E_6\cap\mathcal C\) have dimensions six, seven, eight respectively. Here is an explicit frame for each:

* If \(\pi\) is constant, \(\boldsymbol\zeta=D(\mathbf t)\odot\mathbf g\) equals the scalar degree-five polynomial \(D\theta/\pi\) on **every** clock, including both doubles. Its successive multiples by \(\mathbf t\) give a nonzero new top degree. Consequently \(E_4\cap\mathcal C=\Pi_5,\ E_5\cap\mathcal C=\Pi_6,\ E_6\cap\mathcal C=\Pi_7\).
* If \(\pi\) is linear, \(\boldsymbol\zeta\notin\Pi_6\). If a scalar polynomial of degree at most six represented it, that polynomial would vanish at both doubles and have the form \(D q_4\). Then \(\pi q_4-\theta\) would have degree at most five and six distinct singleton roots, contradicting coprimality. Thus \(E_j\cap\mathcal C=\Pi_j\oplus K\boldsymbol\zeta\) for \(j=4,5,6\), where \(K\) is the coefficient field.
* In that linear case write \(\xi\) for the root of \(\pi\). If \(\xi\) is external to the physical clocks, divide \(D\theta\) by \(\pi\): \(\boldsymbol\zeta\) is a scalar degree-four polynomial column plus a nonzero multiple of \((\mathbf t-\xi\mathbf1)^{-1}\), entrywise. If \(\xi\) is the canceled double, \(D\theta/\pi\) instead is a polynomial of degree at most four. Its evaluation equals \(\boldsymbol\zeta\) except at that double, where \(\boldsymbol\zeta=0\) on both physical copies and the polynomial value is nonzero. Thus the extra direction is the literal two-copy indicator \(\mathbf1_\xi\).

By \(E_5=E_0^{\perp_\nu}\), every other clock indicator first occurs in \(E_6\), since its grouped \(\nu\)-mass is nonzero. The canceled indicator first occurs in \(E_4\): it is not in \(\Pi_3=E_3\cap\mathcal C\).

There is a separate useful prefix statement. Restriction of \(E_2\) to **any four singleton labels** is injective: an \(E_2\) polynomial has the form \(q_2(t)+a g\); four singleton zeros give \(\pi q_2+a\theta=0\) identically by degree at most three. If \(\pi\) is linear, use its coprimality with \(\theta\); if constant, use the cubic degree of \(\theta\). Both force \(a=0,q_2=0\). Similarly the restriction of \(E_3\) to **any five singletons** has kernel precisely \(\langle\mathbf e\rangle\): for \(q_3(t)+q_1(t)g\) its equation is \(\pi q_3+\theta q_1=0\), of degree at most four. In the linear case \(q_1\) must be a constant multiple of \(\pi\); in the constant case \(q_1\) must be constant. The asserted span follows. In particular the earliest literal D, if preceded by four or more singleton rows, has leading pivot grade exactly three; if the first copy at a D follows at least five singletons and an earlier occurrence of the other D, its pivot grade is exactly four using the localized generator \(\mathbf e_d\). These are prefix restrictions, not permission to sort the stages by clock.

## A trace expression retaining the canceled branch

For later scalar projections the [normalized nilpotent trace](../sdirk-eight-all-dirty-seven-constant/README.md#the-trace-gate-and-its-normalization) remains
\(\sum_i 1/g_i=m\sum_i b_i/g_i\). At a D label \(L_4(d)\ne0\) by the consecutive Legendre coprimality and \(Q(d)=0\). Its contributions to the two sums are respectively
\[
 \frac{A_2(d)}{L_4(d)},\qquad
 \frac{BH_3\big[\pi(d)(A_2(d)^2+B L_4(d))+B A_2(d)\theta(d)\big]}
      {D'(d)S(d)L_4(d)^2}.
\]
The second formula follows from \(g^{-1}=(A_2+Bg)/L_4\) at the double and reduction of \(g^2\) with \(U\). At a singleton \(s\) the contributions are respectively
\[
 \frac{\pi(s)}{\theta(s)},\qquad
 \frac{BH_3\pi(s)^3}{D(s)S'(s)\theta(s)^2}.
\]
No \(L_4(s)\ne0\) is used, and there is no division by \(\pi(d)\). At a canceled D the ordinary aggregate is
\[
 \sum_{i:t_i=d} b_i =-\frac{BH_3}{D'(d)\theta(d)L_4(d)}\ne0.
\]
If \(F=0\), this is exactly the three-node Gaussian mass there, since \(D'(d)\theta(d)=B L_3'(d)\); the familiar monic three-term recurrence gives the mass \(-H_3/[L_3'(d)L_4(d)]\).

## A literal implication when \(F=0\)

If \(F=0\) then \(Q=BL_3\). Thus \(\theta\) is linear with root \(\rho\) the unused third Gaussian clock, and \(\pi\) is nonconstant and coprime to \(\theta\). The unused clock \(\rho\) cannot occur at a singleton, which would give a zero defect. The resulting Möbius residual is injective among singleton clocks, so neither literal star prefix can have its two later stages both singleton, since their two actual defects would be equal.

Neither end can begin with **five consecutive singleton clocks** in this chart. At the start use \(\mathbf e\in E_3\) with scalar trace \(-\theta\). The [actual prefix integration rule](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md#proof-of-necessity-and-sufficiency) gives
\[
 A\mathbf e=-J\theta(\mathbf t)+
      \mathbf g\odot(p_2(\mathbf t)+a\mathbf g),\qquad
 (J\theta)(t)=\int_{-m}^{t}\theta(s)\,ds .
\]
If the first five rows are singleton, lower triangularity and their zero \(\mathbf e\) values give first five zeros of \(A\mathbf e\). Multiplying their equations by \(\pi^2\) gives five roots of the degree-at-most-four polynomial \(\pi^2 J\theta-\pi\theta p_2-a\theta^2\). It vanishes identically. At the root of \(\pi\) we have \(\theta\ne0\), so \(a=0\); coprimality then forces \(\theta\mid J\theta\). But if \(\theta(t)=c(t-\rho)\), then \(J\theta(\rho)=-c(\rho+m)^2/2\ne0\), since \(c\ne0\) and \(L_3(-m)=-2m^3/5\ne0\). This is a contradiction. The true weighted mirror preserves \(F=0\): with reflected clocks and a nonzero residual scaling, the transformed unique \(V\) still has zero \(g^2\)-coefficient. Thus the last five rows also cannot all be singleton.

The [Lean scalar gates](../../lean/RKCert/Research/SDIRKEightAllDirtyEightClockRank.lean) state the shifted two-atom, inverse-moment, and linear primitive identities. The companion passes Lean/Mathlib 4.36.0 with standard axioms only; see the [audit transcript](lean-4.36.0-replay.txt). The saturation, exact evaluation-space arguments, causal application and chronology restriction are source proofs, not a complete Lean theorem. All \(F\ne0\) cases and the remaining interleaved \(F=0\) placements, as well as eight-label exclusion, remain open in this packet.
