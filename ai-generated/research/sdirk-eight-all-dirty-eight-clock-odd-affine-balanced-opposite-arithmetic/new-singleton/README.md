# New fourth singleton: trace-rank loss and the lower projection factor

This packet concerns strict ten-stage SDIRK tableaux over characteristic-zero fields, with order at least eight, all physical quadratic defects nonzero, exactly eight different clocks, distinct doubled endpoints, linear \(M\) in the singleton graph \(M(t)g=N(t)\), and true arithmetic three-row openings at both ends. Each opening sees just its own D. The physical fourth row is a new singleton. The paper argument and exact replay exclude the zero slope in the front-three trace fit and the complete regular bidegree \((5,3)\) factor. They leave one regular bidegree \((37,25)\) factor, not a stage bound. No conclusion is drawn over arbitrary positive-characteristic fields.

## A rank-safe trace fit from the front three physical rows

Use [the affine mirror and trace ingress](../LINEAR-INGRESS.md), with scaled \(X=KA_2\), \(J=BK^2\), \(z=-\beta_u/(\kappa(u)C(u))\), and \(\vartheta=Jz^2=B/4\). The identity \(Kz=1/2\) is the first physical read, not a graph read at a D. Let \(\chi_i\) be the ratio of each front physical defect to its first value \(1/2\). The measured \(\chi\)'s are \(1,\kappa,-\kappa C/D_0\). Let \(\mathsf F\) be the quadratic interpolant of \(L_4(t_i)/\chi_i\) and \(\mathsf U=2T_2\) the quadratic interpolant of \(\chi_i\) at \(-h,x_u,y_u\). Then the three actual paired/nodal equations \(U=0\) and polynomial uniqueness give
\[
                  zX=\mathsf F-\vartheta\mathsf U.
\]
This includes the actual first D read and makes no assumption on the other copy or on a D pure aggregate. Put \(E=2u^2\kappa C\), \(d=D_0(u)\), \(\widehat F=E\mathsf F\) and \(\widehat U=d\mathsf U\), with numerators given explicitly in `chart.py` by Newton interpolation. Write the scaled trace as \(C_{\rm tr}+c_0 X(0)+c_2[t^2]X=0\). Then
\[
 \vartheta E H_D=d H_N,\quad
 H_D=c_0\widehat U(0)+c_2[t^2]\widehat U,\quad
 H_N=Ez C_{\rm tr}+c_0\widehat F(0)+c_2[t^2]\widehat F.
\]
All named phase and label factors are genuine units in the coefficient field. The prior degree-seven trace pivot is valid here by [its independent closure](../pivot-closure/README.md); the present slope \(H_D\) is different and initially allowed to vanish.

At the rear three actual rows the original ratios \(2g\) are respectively \(a/b_i\), where \(a=\beta_v\kappa(u)C(u)\), and \(b_i=\beta_u\kappa(v)C(v),\ \beta_u C(v),\ -\beta_u D_0(v)\). These follow from the true weighted mirror in `LINEAR-INGRESS.md` and preserve nonunit affine scales: no step supposes \(\lambda=1,-1\), no sign/order, and no equality of the two gaps. At the actual clocks \(h,-x_v,-y_v\) define
\[
 r_i=\widehat F(t_i)a b_i-E L_4(t_i)b_i^2,
 \qquad s_i=d a^2-\widehat U(t_i)a b_i.
\]
The true rear reads imply \(d r_i+E\vartheta s_i=0\). Thus pairwise affine minors vanish, including at trace rank loss. The exact nominal resultant of guarded \(H_D,H_N\) in \(u\) has just one irreducible univariate factor of degree 62 after the true \(h\)-guards. At its simple place \(p=19,h=14\), both equations keep degrees 3 and 5 and have unique common reduction \(u=13\). The reflected graph in \(v\) retains its full degree 5 there. Its gcd with all three guarded rear affine minors is one. So \(H_D=0\) is impossible at a genuine point, independent of any fourth test.

## Exact regular scalar equation at the physical fourth singleton

Let its centered clock be \(s=w-h\). It is distinct from both D and the two measured front S, and \(N(s)M(s)\ne0\). Put \(B_s=\alpha_u+\beta_us\), \(\Xi_s=-\kappa(u)C(u)n(s)\). Thus the actual original ratio \(\chi=2g\) at the singleton equals \(\Xi_s/B_s\). Using \(\vartheta=d H_N/(E H_D)\), its paid \(U=0\) is
\[
 H_D\bigl(E L_4(s)B_s^2-\Xi_s B_s\widehat F(s)\bigr)
 +H_N\bigl(\Xi_s B_s\widehat U(s)-d\Xi_s^2\bigr)=0.
\]
The actual fourth primitive equation is also mandatory. In offset \(w\), set \(a=-(u-2)(u^2+u-1)\), \(b=(u-2)(u-1)^2/2\), \(f=(u-2)(4u^2+u-2)\), \(q=u^5-6u^4+8u^3+8u^2-3u-2\), and
\[
  R(w)=(d/2-a)w+(a/2-b)w^2+(b/3)w^3-a/2+b/3 .
\]
The cleared primitive condition is \((\kappa f+qw)\Xi_s-6\kappa R(w) B_s=0\). Each polynomial has exact factors \(s-x_u,s-y_u\) from the already measured rows. Remove only these known labels and factors supported by genuine phase and singleton guards. Their reduced degrees in \(s\) are 4 and 2. The exact nominal \(s\)-resultant, after stripping only true \((h,u)\) guards, has precisely two irreducible factors of bidegree \((5,3),(37,25)\). Nominal resultants are used as necessary conditions even when leading coefficients vanish, so this includes all actual degree and rank drops.

On the lower \((5,3)\) factor the two fourth equations both have the root \(s=-h\); that is a D, not the physical new singleton. Pseudo-division is unnecessary: subtract each polynomial's value at \(-h\) and exactly divide by \(s+h\). The two equations on the factor reduce to degree at most one and three in \(s\). Their exact nominal \(s\)-resultant has bidegree \((35,29)\); project against \((5,3)\) in \(u\). After true \(h\)-guards the degree 201 result factors as follows:

| Irreducible degree | Multiplicity | Complete exclusion of the remaining fibre |
|---:|---:|---|
| 103 | 1 | Simple place \((p,h,u)=(19,1,16)\); full \(u\) degrees 3,29 and \(v\) graph degree 5; unit gcd with the actual rear readings |
| 7 | 2 | Simple place \((13,3,11)\); the same full degrees and unit gcd |
| 12 | 2 | Exact \(\mathbb Q[h]/f\) fibre is a line forcing \(A\alpha_u^2-R_n\beta_u^2=0\), against graph coprimality |
| 3 | 4 | Exact line forces \(C(u)=0\) |
| 12 | 4 | Exact line forces \(C(u)=0\) |

The modular rows in this table include the paid opposite endpoint and both actual singleton reads, with no removal of a merely modular zero. For clarity, a simple place of an irreducible exact \(h\) polynomial is selected by adjoining its lifted root in \(\mathbb Q_p\). Any putative actual \(u\) has an algebraic embedding over that choice and is integral because a necessary polynomial in \(u\) has full nominal degree modulo \(p\). The reduction of \(u\) is uniquely forced by the gcd. The same degree stability for the \(v\) graph makes every putative \(v\) integral in a further finite extension. The unit gcd applies in the algebraic closure of the residue field. Only exact true-guard factors are removed before reduction, and every rational denominator in the reduced coefficients is explicitly tested. Thus no nonexistence claim is derived from an unexplained prime-field search or from a modular guard which could vanish under reduction.

## A physical fourth coefficient never vanishes at a new clock

Independently of the trace, \(\kappa f+q w\ne0\) for the actual distinct new offset \(w\notin\{0,u,2u\}\). If it vanished, the paid primitive forces \(R(w)=0\). A Bézout identity with constant 192 for \(f,q\) makes \(q\ne0\). Substituting \(qw=-\kappa f\) into \(6q^3R\) gives the product
\[
 -2 u^3(u-2)^2(u-1)^3(4u^2+u-2)
 (2u^3-8u^2+u+2)(u^5-9u^4+14u^3+16u^2-6u-4).
\]
If \(f=0\) this gives the forbidden \(w=0\). The \(u=1\) factor gives \(w=u\) directly. For the last two factors use the exact identities for \(2uq+\kappa f\) and \(uq+\kappa f\) from the [primitive pivot proof](../pivot-closure/REGULAR-FOURTH.md) to get \(w=2u,u\), respectively. Therefore the actual fourth defect is the known rational function \(g_4=3\kappa R(w)/(\kappa f+qw)\), independent of the centering parameter \(h\). Its numerator is nonzero at an all-dirty point. These facts allow higher actual reads without an assumed graph or affine-rank pivot.

Run **`PYTHONDONTWRITEBYTECODE=1 python check_small_charts.py`** with Python-FLINT 0.8 and SymPy 1.14. The portable [Lean scalar companion](../../../lean/RKCert/Research/SDIRKEightSingletonFourthRank.lean) covers the trace updates, affine minors, factor and the full new fourth coefficient exclusion. It and the stock axiom audit were checked on pinned Lean 4.36.0 against the repo Mathlib cache. The exact factorisations, good places and the transfer from literal rooted order to those inputs are source proofs, not a complete native tableau exclusion. Other Lean versions are not claimed checked here.
