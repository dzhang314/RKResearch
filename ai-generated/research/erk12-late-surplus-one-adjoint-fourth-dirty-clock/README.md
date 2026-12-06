# The fourth dirty stage has a prescribed abscissa

**Theorem.** Retain the [first-clean theorem](../erk12-late-surplus-one-adjoint-maximal-clock-exclusion/README.md): the explicit tableau has \(c_2\ne0,\ F_3=\mathbf d\mathcal P_1(C),\ F_4=\mathbf d\mathcal P_2(C)\), and a nonzero clean stage. Divide \(A,\mathbf c\) by its first nonzero clean abscissa \(w\); the defect \(\mathbf d=A\mathbf c-\mathbf c^{\odot2}/2\) is understood in these normalized units. Before that first clean stage the three distinct dirty abscissae are \(x,y,1\), in that order. A **fourth distinct dirty abscissa must precede any second distinct nonzero clean abscissa**. If a fourth dirty abscissa \(t\) occurs, whether or not there is a second nonzero clean, its value is unique:
\[
 t=\frac{-2xy}{2xy-2x-2y+1}\quad(y\ne0),\qquad
 t=-3/p\quad(y=0).                                                     \tag{1}
\]
In the exceptional case \(x=1/2\); \(p\) is the linear coefficient of the quadratic defect polynomial normalized to constant one. Each denominator in (1) is nonzero if that fourth dirty stage exists. Abscissae may have either sign; repeated physical stages are allowed.

**What the degree-five tall tree actually measures.** Before the first nonzero clean stage, the actual column \(A^4\mathbf1\) vanishes identically. Indeed the four-class compression in the preceding theorem is valid through grade **four**, not just three: each rooted-tree stage weight through grade four is constant on a class by \(F_4=\mathbf d\mathcal P_2(C)\), so the same induction on branches applies. The compressed four-by-four strict matrix has fourth power zero. At the clean stage \(w\), in the original units, \( (A^4\mathbf1)_i=w^4/24\) by the grade-four model, while \((A^k\mathbf1)_i=0\) for **every** \(k\ge5\) by applying \(A\) to the zero prefix. Thus its fifth-grade tall defect equals \(-w^5/120\), not just an unspecified nonzero defect.

## A true input whose primitive has only two zeros

Write the nonzero dirty amplitudes as \(\lambda P(c_i)\), where \(P(X)\coloneqq1+pX+qX^2\). The first-clean theorem establishes \(\lambda\ne0\). Let \(m=xy,\ e=x+y,\ \kappa=1-qm\), and define
\[
  F(X)\coloneqq(X-x)(X-y)(X-1)+mP(X),\qquad
  K(X)\coloneqq F(X)-mXP(X)=X(X-1)[\kappa X-(e+pm)].                 \tag{2}
\]
The genuine inputs \(C(P(\mathbf c)-\mathbf d/\lambda)\) and \(F(\mathbf c)-m\mathbf d/\lambda\) both vanish at clean zero and on every earlier dirty label. At the first clean stage 1, their primitives \(\int_0^1 uP(u)\,du\) and \(\int_0^1F(u)\,du\) therefore vanish by \(F_4\). Subtract \(m\) times the first from the second. Equivalently,
\[
             \tfrac12+\tfrac p3+\tfrac q4=0,\qquad
                         e+pm=\kappa/2.                               \tag{3}
\]
Here \(\kappa\ne0\): otherwise \(qm=1,\ e+pm=0\) imply \(P(X)=(X-x)(X-y)/m\), contrary to \(P(x)P(y)\ne0\). By (2) and (3),
\[
                   \int_0^X K(u)\,du=\kappa X^2(X-1)^2/4.            \tag{4}
\]
The actual input whose primitive has this scalar model is
\(\mathbf S\coloneqq K(\mathbf c)+m(C-I)\mathbf d/\lambda\). On dirty rows its component is \((c_i-x)(c_i-y)(c_i-1)\). On clean rows it is \(K(c_i)\), zero at either 0 or 1. Its extension thus differs from (4) by an element of \(F_4\). A clean row at a clock other than 0 or 1 cannot have only those earlier classes, since the actual input would vanish whereas (4) does not. In particular the next new nonzero clean status cannot be obtained merely by changing status at \(x\) or \(y\): a fourth *numerically distinct* dirty stage must already exist.

## A cubic with its first two roots already known

At the first occurrence of that fourth dirty abscissa \(t\), all prior clean stages have abscissa 0 or 1: apply the preceding conclusion if necessary. Thus \(\mathbf S\) still vanishes on its predecessors. The true \(F_4\) identity implies \(X^2(X-1)^2=P(X)Q(X)\) at \(x,y,1,t\) for one polynomial \(Q\) of degree at most two (the factors \(\lambda,\kappa/4\) are nonzero). As \(P(1)\ne0\), \(Q(1)=0\). The affine quotient \(\ell(X)=Q(X)/(X-1)\) is determined by its values \(u^2(u-1)/P(u)\) at \(u=x,y\). Consequently
\[
           G(X)\coloneqq X^2(X-1)-P(X)\ell(X)
\]
has the three distinct roots \(x,y,t\). It is not the zero polynomial: \(P\) is nonconstant by (3) and coprime to \(X(X-1)\) since \(P(0)P(1)\ne0\). Hence \(G\) is genuinely cubic.

If \(y\ne0\), (3) yields
\[
       p=3+\frac{3(1-2e)}{2m},\qquad q=-6-\frac{2(1-2e)}m .
\]
The linear polynomial \(G(X)/[(X-x)(X-y)]\) simplifies to
\[
  -\frac{(2m-2e+1)X+2m}{(2x-1)(2y-1)(3+6m-4e)} .
\]
The displayed denominator is nonzero: \(P(x)=-(2x-1)(3+6m-4e)/(2y)\) and \(P(y)=-(2y-1)(3+6m-4e)/(2x)\) are dirty values after normalization. The polynomial is nonconstant. This proves the first formula in (1). If \(y=0\), (3) instead gives \(x=1/2,\ q=-2-4p/3\). The remaining linear polynomial is \(-(pX+3)/(p+3)\). Its denominator is nonzero by \(P(x)=(p+3)/6\), and \(p\ne0\) by genuine degree three. This proves the second formula. No catalogue of dirty or clean clocks, positivity of weights, or normal-form assumption on the original entries is used.

## Consequence at fourteen abscissae

In the same real neutral, aligned, late-surplus full-spread nineteen-stage order-twelve chart as the maximal-clock exclusion, with one length-one adjoint escape and a single-clock second adjoint, suppose there are fourteen numerical abscissae and more than one dirty label. The [donor-independent local rank count](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md#fifteen-local-dimensions-even-when-numerical-clocks-coincide) gives total local rank fifteen, allows precisely one exceptional fibre of rank two, and excludes two, three or four dirty labels. Thus there are at least five, the low defect spaces have the required polynomial form, and each fixed label contains a clean stage (its nonzero compensated mass kills the defect, which has only one possible nonzero value there). The first-clean theorem shows that the exceptional fibre is exactly the first nonzero clean abscissa \(w\): it contains both statuses. Its entire local space through grade six is spanned by \(1,d\); each class of the same status there has a single profile.

This fibre cannot be fixed. At a fixed fibre every pure feature is killed by the compensated row of nonzero mass, including \(d\). Writing a pure feature there as \(\alpha+\beta d\) would imply \(\alpha=0\); hence every pure feature would vanish at its clean stage, contrary to the fifth-grade tall defect \(-w^5/120\). Thus every fixed fibre has rank one and is truthful through grade six. The genuine fifth-grade tall defect \(A^5\mathbf1-\mathbf c^{\odot5}/120\) is constant on **every numerical fibre**, including the exceptional one: it takes \(-w^5/120\) at both its first dirty and first clean representatives, and the only two profiles there are the two statuses. The analogous sixth-grade tall defect is also constant there.

There must be at least two distinct nonzero clean labels before the first positive fixed stage. The [positive-quartic proof](../erk12-late-surplus-one-adjoint-fifteen-clock-two-clean-prefix/README.md#an-unconditional-determinant-with-no-real-roots) applies to these fourteen clocks: its only inputs are \(AC^j(P(\mathbf c)-\mathbf d/\lambda)\) for \(1\le j\le3\), which vanish at every dirty source regardless of clean peers, and grade-six truth at the fixed target. With no prior nonzero clean label the equations would give zero integral of \(xP(x)^2\) to a positive endpoint. With only one, its abscissa divided by the endpoint would have to be a real root of the strictly positive quartic in the linked proof. This forces at least two nonfixed clean abscissae, including \(w\). There are seven nonfixed numerical labels and only \(w\) is mixed. Consequently there are **five or six dirty abscissae, with respectively three or two nonfixed clean abscissae**. The fourth dirty abscissa in (1) strictly precedes the first positive fixed stage.

The solitary-dirty-label case is separate. This is a restricted mathematical result with exact symbolic replay; it does not change the unrestricted real ERK12 stage interval 19–20.
