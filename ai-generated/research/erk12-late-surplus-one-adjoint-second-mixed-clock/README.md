# The second nonzero clean abscissa repeats the fourth dirty abscissa

**Theorem.** Assume the hypotheses of the [fourth dirty abscissa theorem](../erk12-late-surplus-one-adjoint-fourth-dirty-clock/README.md), together with \(\dim F_5=5\) and at least five distinct dirty abscissae. In units of the first nonzero clean abscissa, the first three distinct dirty abscissae are \(x,y,1\); that first clean stage repeats 1. The **second** distinct nonzero clean abscissa is the **fourth** distinct dirty abscissa \(t\), and it already occurs clean **before the fifth distinct dirty abscissa**. This requires two different numerical abscissae with both statuses, even if earlier stages repeat arbitrarily. No scalar donor or clean-label catalogue is assumed.

**Consequence.** In the real neutral aligned full-spread late-surplus nineteen-stage chart with one length-one adjoint escape and a single-clock second adjoint, **fourteen abscissae force a solitary dirty abscissa**. In particular the entire formerly open multidirty fourteen-abscissa branch, without any restriction on the number of recipient pools of any donor, is excluded. The solitary-dirty fourteen-abscissa case and smaller clock counts are not excluded here; unrestricted real ERK12 is still 19–20.

## Build one input vanishing on all six initial statuses

Use the same normalized defect polynomial \(P(X)\coloneqq1+pX+qX^2\), so \(d_i=\lambda P(c_i)\) on every dirty stage, with \(\lambda\ne0\). The preceding theorem gives a unique affine polynomial \(L\) for which
\[
 G(X)\coloneqq X^2(X-1)-P(X)L(X)                                    \tag{1}
\]
vanishes at the three distinct abscissae \(x,y,t\). It also proves that \(G\) is genuinely cubic. One useful simplification of its two formulas for \(t\) is
\[
             \gamma\coloneqq2+p+q=1/t,\qquad
             P(X)=1-3X/t+(4/t-2)X^2.                                 \tag{2}
\]
Indeed, for \(y\ne0\) substitute \(p=3+3(1-2x-2y)/(2xy)\), \(q=-6-2(1-2x-2y)/(xy)\); for \(y=0\) substitute \(q=-2-4p/3,\ t=-3/p\). In either case \(t\ne0,1\): nonvanishing follows also from those formulas, and distinctness from 1 is part of the fourth-dirty theorem. Once \(\gamma=1/t\), its value and \(1/2+p/3+q/4=0\) imply the formula for \(P\).

Our aim is a scalar primitive that vanishes at old clean abscissae, with a derivative that can be made to vanish also at old dirty stages. Choose
\[
 \begin{aligned}
 J(X)&\coloneqq X^2(X-1)^2(1-\gamma X),\\
 H(X)&\coloneqq 2X+(5\gamma-2q)L(X),\\
 \mathbf v&\coloneqq J'(\mathbf c)+(C-I)H(C)\mathbf d/\lambda .
 \end{aligned}                                                        \tag{3}
\]
On a clean stage, \(\mathbf v\) is \(J'(c_i)\), zero at clean abscissae 0 and 1. On a dirty stage, the identity
\[
  J'(X)+(X-1)H(X)P(X)=(2q-5\gamma)(X-1)G(X)                         \tag{4}
\]
makes it zero at the dirty abscissae \(x,y,1,t\). Equation (4) uses only \(\gamma=2+p+q\); even if \(2q=5\gamma\), nothing is divided by that factor. Thus the actual input vanishes on every repetition of **all six statuses**.

## Eliminate the fifth-grade freedom and identify the next status

The extension \(A\mathbf v-J(\mathbf c)\) belongs to the genuine \(F_5\): the scalar term \(J'\) is quartic, the polynomial multiplying \(\mathbf d\) has degree at most two, and the scalar model of the latter summand is zero. Four independent columns \(\mathbf d,C\mathbf d,C^2\mathbf d,C^3\mathbf d\) vanish on the clean stages. The fifth-grade tall defect \(\mathbf h\coloneqq A^5\mathbf1-\mathbf c^{\odot5}/120\) equals \(-1/120\) at the first clean 1, by the previous theorem. Hence these four columns and \(\mathbf h\) are a basis of \(F_5\). At that clean stage \(A\mathbf v\) vanishes on account of its predecessors, and \(J(1)=0\). Thus the coefficient of \(\mathbf h\) vanishes. In particular on dirty rows \(J(\mathbf c)-A\mathbf v=P(\mathbf c)Q(\mathbf c)\) for one polynomial \(Q\) of degree at most three; on clean rows \(A\mathbf v=J(\mathbf c)\).

At the first representative of each dirty label \(x,y,1,t\), all predecessors belong to the six statuses above. Indeed the prior fourth-dirty theorem excludes any other nonzero clean label before \(t\). Therefore \(J(u)=P(u)Q(u)\) for those four distinct dirty \(u\). The unique cubic-or-lower fit is
\[
 Q(X)=-\gamma(X-1)(X-t)L(X).
\]
To check it, the residual is exactly
\[
              J(X)-P(X)Q(X)=-\gamma(X-1)(X-t)G(X).                  \tag{5}
\]
The three roots of the genuine cubic \(G\) are \(x,y,t\); no degree has dropped and \(\gamma\ne0\). The fit is unique since \(P\) is nonzero at every dirty label.

Take the first stage whose (abscissa, clean or dirty) pair lies outside those six. It exists no later than the first occurrence of the fifth distinct dirty abscissa. Its original input \(A\mathbf v\) is still zero. If the stage were dirty, (5) would force its abscissa to be \(x,y,1\) or \(t\), an existing dirty status. If it is clean, the roots of \(J\) allow only \(0,1,t\), of which only clean \(t\) is new. This proves the asserted ordering, without assuming a fixed number of stages per status or strict positivity of the abscissae.

## Count the two mixed abscissae at fourteen clocks

Two, three and four dirty abscissae are already impossible throughout the named chart by the donor-independent [local rank argument](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md#fifteen-local-dimensions-even-when-numerical-clocks-coincide). If there is more than one, there are at least five; the same established low ranks \(f_3=2,f_4=3,f_5=5\), the nonzero \(c_2\), and a clean stage at every fixed abscissa give the hypotheses above. On each mixed numerical fibre the restrictions of \(\mathbf1,\mathbf d\) are independent, since that fibre contains both zero and nonzero \(d_i\). Hence two distinct mixed fibres require the sum of the local feature dimensions to be at least \(14+2=16\), whereas its exact value is fifteen. This contradiction concerns the whole multidirty branch, not the single dirty fibre, and needs no four-point quadrature assumption.

This is an original-stage proof with exact rational symbolic replay, not a new Lean certificate. In particular the replay checks (2), (4) and (5) as identities, not on selected abscissae.
