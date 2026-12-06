# The tall defect at the second clean abscissa, and the next forced change

**Theorem.** Use the hypotheses of the [second mixed-clock theorem](../erk12-late-surplus-one-adjoint-second-mixed-clock/README.md). Normalize the first nonzero clean abscissa to 1, and denote the second by \(t\) as there. At the first clean physical representative of each abscissa, the true fifth-grade tall defect \(\mathbf h\coloneqq A^5\mathbf1-\mathbf c^{\odot5}/120\) takes the values
\[
           h_{\rm clean,1}=-1/120,\qquad
           h_{\rm clean,t}=-t^3(6t^2-15t+10)/120.                    \tag{1}
\]
They are both nonzero for every admitted real \(t\). If moreover \(\dim F_6=7\), a fifth distinct dirty abscissa must precede any *third* distinct nonzero clean abscissa. These statements concern original individual rows, not merely weights pooled by abscissa.

## Compute the second value without choosing the scheme's remaining free entries

The first three distinct dirty abscissae are \(x,y,1\); the fourth is \(t\). Before its first clean occurrence the only clean abscissae are 0 and 1. On all dirty labels \(d_i=\lambda P(c_i)\), where
\[
 P(X)\coloneqq 1-3X/t+(4/t-2)X^2,\quad
 m\coloneqq xy,\quad e\coloneqq x+y=\tfrac12+(1+1/t)m .
\]
The expression for \(e\) follows from the fourth-clock equation; when \(y=0\) it says \(x=1/2\) and remains valid. Let \(B\coloneqq2t-1-2m,\ D\coloneqq2mt-4m+t\). Both are nonzero: \((t-x)(t-y)=tB/2\ne0\), and the inlet factor \(1-(4/t-2)m=D/t\) was already proved nonzero. The four dirty abscissae are distinct, \(t\ne0,1\), and \(P(x)P(y)P(1)P(t)\ne0\).

Every member of \(F_4\) is a polynomial of degree at most two times \(\mathbf d\). For a polynomial \(f\), let \(U_f\) be the unique quadratic-or-lower interpolation of \(f(u)/P(u)\) on \(u=x,y,1\). The physical \(A^4\mathbf1\) vanishes at those first three dirty stages. This follows from the four-class inlet compression, and the value stays the same at any later dirty occurrence on the same abscissae by \(F_4\). At any clean 1 the value is \(1/24\), at clean zero it is zero, and at every dirty \(t\) its value is \(S_4/24\), where
\[
              S_4\coloneqq t^4-P(t)U_{X^4}(t)
                     =-t^3(2t-3)B/D .                                \tag{2}
\]
Indeed \(A^4\mathbf1-\mathbf c^{\odot4}/24\in F_4\). For an exact check of (2) the interpolation is just polynomial division by \((X-1)(X^2-eX+m)\), after inverting \(P\) modulo this cubic. The resultant is \(-(t-1)^2D^2/(2t^4)\ne0\). Thus the identity over the rational function field is valid on all actual tuples, including \(m=0,\ t=3/4\), or \(t=3/2\). No conclusions depend on dividing by \(4t-3\) or \(2t-3\).

At the physical first clean \(t\), only the pooled incoming row coefficients on clean 1 and dirty \(t\) can contribute to \(A^5\mathbf1\). Call them \(\alpha,\beta\), respectively. The input \(C(P(\mathbf c)-\mathbf d/\lambda)\) is zero on dirty stages and clean zero, and has value \(P(1)\ne0\) at clean 1. Its extension is exactly its scalar primitive at the clean target, since its residual belongs to \(F_4\). The [quartic input](../erk12-late-surplus-one-adjoint-fourth-dirty-clock/README.md#a-true-input-whose-primitive-has-only-two-zeros) is nonzero among the predecessors only at dirty \(t\), where it equals \((t-x)(t-y)(t-1)\); at a clean target its primitive is \((D/t)X^2(X-1)^2/4\). Hence
\[
 \alpha=\frac{\int_0^t uP(u)\,du}{P(1)}=\frac{t^3(t-1)}2,\qquad
 \beta=\frac{(D/t)t^2(t-1)^2}{4(t-x)(t-y)(t-1)}
                              =\frac{(t-1)D}{2B}.                    \tag{3}
\]
The genuine row now gives \((A^5\mathbf1)_{\rm clean,t}=(\alpha+\beta S_4)/24\). Substitution yields (1). In particular \(6t^2-15t+10=6(t-5/4)^2+5/8>0\). The sign of \(t\) is unrestricted.

## An input with a sixth-degree nonnegative primitive

Because there are at least five distinct dirty labels, \(\mathbf d\mathcal P_4(C)\subset F_6\) has dimension five. The vectors \(\mathbf h,C\mathbf h\) are linearly independent after restriction to the two clean rows: by (1) their determinant is \(h_{\rm clean,1}h_{\rm clean,t}(t-1)\ne0\). Hence together they span \(F_6\) under the stated rank-seven hypothesis.

Put \(J(X)\coloneqq X^2(X-1)^2(X-t)^2\). Choose the unique affine \(L\) such that \(J'(u)+(u-1)(u-t)P(u)L(u)=0\) for \(u=x,y\); all the divided factors are nonzero. Define
\[
          \mathbf v\coloneqq J'(\mathbf c)+(C-I)(C-tI)L(C)\mathbf d/\lambda .
\]
The true input is zero on clean \(0,1,t\) and dirty \(x,y,1,t\). Its extension \(A\mathbf v-J(\mathbf c)\) is in \(F_6\): the scalar part is quintic and the other input is a cubic times the quadratic defect. At the first clean 1 and first clean \(t\), it is zero, since \(J\) and the entire prefix input vanish. Thus its two coefficients on \(\mathbf h,C\mathbf h\) are zero. Consequently \(A\mathbf v=J(\mathbf c)\) on **all clean stages**. At a clean stage outside \(0,1,t\) the right side is strictly positive. Some prior stage outside the original seven statuses is required. The first such stage therefore cannot be a new clean abscissa: it is a fifth distinct dirty abscissa. This proof does not yet determine its value.

## Consequence at thirteen numerical abscissae

In the real neutral aligned, late-surplus full-spread nineteen-stage, length-one single-adjoint, single-clock-second-adjoint chart, assume thirteen numerical abscissae and more than one dirty label. The genuine low ranks and prior invariant-intermediate argument imply at least five dirty labels. Total local dimension is fifteen. The two mixed labels already required exhaust the full excess of two; they have rank exactly two and all other numerical fibres have rank one. On each mixed fibre every feature through grade six is therefore an affine function of the local \(d_i\). At a fixed Lobatto label every pure and \(d\) have zero evaluation against its compensated row of nonzero mass; so each pure has zero value on any clean member of a fixed rank-two fibre. Formula (1) excludes this for **both** mixed labels. All seven fixed labels are consequently rank one and individually truthful. There are six nonfixed numerical labels, two of them mixed, so five or six labels are dirty and there are respectively three or two nonfixed clean labels. No individual transfer positivity was used. The solitary-dirty branch, unrestricted 19–20 stage interval, and other charts are unchanged.

The accompanying arithmetic is an exact symbolic verification in rational functions with stated nonzero denominators, not a new Lean formalization.
