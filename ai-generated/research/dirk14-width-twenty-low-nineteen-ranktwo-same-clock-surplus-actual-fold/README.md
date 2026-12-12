# A same-clock repair folds one physical raw at width twenty

## Statement and hypotheses

Use the normalized real width-twenty order-fourteen DIRK eight-clock rank-two chart of the groups and terminal-chronology packets. The eighteen groups are equality groups for genuine \(E_{10}\) weight vectors on the twenty physical stages. These are physical stages of an actual tableau, not a pooled tableau. Let \(j_1<j_2\) be the two non-earliest raws. The terminal-chronology theorem gives \(j_2=20\), \(b_{j_2}\ne0\), and the true original \(D_2=0\) if \(c_{j_2}=1\). The ingress supplies \(C(2)\) and \(D_1=0\), before the fold below.

The following fold applies to any redundant \(j\) and any later retained recipient \(k\) of the same clock \(a=c_j=c_k\) with \(b_k\ne0\). If
\[
 b_k(D_2)_j-b_j(D_2)_k=0, \tag{1}
\]
then the actual tableau folds to a real nineteen-stage DIRK of order fourteen, contrary to the original width-nineteen exclusion. In particular \(j_1,j_2\) cannot both have clock one. In the ordinary-mark \(\lambda=0\) branch, if the two extras have the same clock \(a\), the only surviving same-clock chronology has \(a\ne1\), the last proper zero-\(u\) debut \(\tau\ne a\) strictly between \(j_1,j_2\), and a nonzero actual tap from \(j_1\) into that debut. No elimination of distinct-clock extras or of this surviving same-clock chronology is claimed.

## 1. The actual matrix repair and its reflected moments

The grade of a tree is its number of vertices minus one; rooted extension applies \(A\) and increases grade by one. The entrywise product at an identified root has the sum of the factor grades. Let \(P\) delete row \(j\), and \(S\) insert a copy of its own group's earliest row \(i<j\) in that position. If \(d=e_j-e_i\), then \(SP=I-e_jd^\top\). The maps intertwine the diagonal clocks: \(CS=SC'\) and \(PC=C'P\). Here \(C'\) is the retained clock matrix. Set
\[
 q\coloneqq S^\top A^\top d,\qquad
 \bar b\coloneqq S^\top b,\qquad
 \bar A\coloneqq PAS+\gamma e'_kq^\top,\qquad
 \gamma\coloneqq b_j/b_k . \tag{2}
\]
The prime on \(e'_k\) denotes its index in retained coordinates. Since \(k>j\), the folded weight at \(k\) is exactly \(\bar b_k=b_k\), and division in (2) uses the stated nonzero weight. The support of \(q\) is in retained rows no later than \(j\): the two original rows defining \(A^\top d\) end by \(j\), and inserting \(S\) can only move the removed column's coefficient back to \(i\). Thus \(\bar A\) is lower triangular.

For every \(x\in E_9\), \(SPx=x\) (both source raws agree on \(E_{10}\)) and \(d^\top Ax=0\) (\(AE_9\subset E_{10}\)). Hence \(q^\top Px=0\). In particular \(\bar A\mathbf1=Pc\) and \(C'\) really is the new clock matrix. Also \(P^\top\bar b=b-b_jd\). Write \(Y=I-C,\ Y'=I-C'\); the original defects are \(D_1=A^\top b-Yb=0,\ D_2=A^\top Yb-Y^2b/2\). Then
\[
\begin{aligned}
 \bar A^\top\bar b-Y'\bar b
   &=S^\top D_1-b_jq+\gamma\bar b_k q=0,\\
 \bar A^\top Y'\bar b-(Y')^2\bar b/2
   &=S^\top D_2-b_j(1-a)q+\gamma(1-a)\bar b_k q=S^\top D_2.
\end{aligned}\tag{3}
\]
The second line uses \(Yd=(1-a)d\) and the clock \(a\) of the actual recipient. In particular \((\bar D_2)_k=(D_2)_k\): the only bundled weight in \(S^\top\) occurs at the earlier source representative \(i\).

## 2. All rooted order conditions through grade thirteen

Induction on rooted extensions and root products proves that, through grade ten, each retained weight vector is the restriction \(Px\) of the original vector. For extension the input has grade at most nine, where \(SPx=x\) and \(q^\top Px=0\). For a product restriction commutes with pointwise multiplication. The ordinary output also agrees through this grade, since the two source raws agree there.

For every grade-eleven weight vector \(z\), let \(\Delta_z=d^\top z\). Its folded vector is
\[
 \bar z=Pz+\gamma e'_k\Delta_z. \tag{4}
\]
For a unary root \(z=Ax\), the grade-ten input agrees at the two source raws, so \(q^\top Px=d^\top Ax\). For a nonunary root, split into the positive-grade branch factors at the root; every factor then has grade at most ten and their product agrees at the two source raws, so (4) holds with \(\Delta_z=0\). The trivial grade-zero unit adds nothing. For every scalar polynomial \(p\), (4) and the common clock \(a\) give
\[
 \bar b^\top p(C')\bar z=b^\top p(C)z, \tag{5}
\]
because the copied-source part loses precisely \(b_jp(a)\Delta_z\) and the repair contributes exactly the same quantity.

At grade twelve, both the ordinary output and the clock-weighted output agree. For a unary root \(y=Az\), the ordinary equality follows from \(\bar b^\top\bar A=\bar b^\top Y'\), \(b^\top A=b^\top Y\), and (5). For the clock-weighted equality, the true identities (3) give
\[
 b^\top CA=b^\top(Y-Y^2/2)-D_2^\top,\qquad
 \bar b^\top C'\bar A=\bar b^\top(Y'-(Y')^2/2)-\bar D_2^\top.
\]
The scalar-polynomial parts agree by (5); applying \(\bar D_2=S^\top D_2\) to (4) therefore gives precisely
\[
 \bar b^\top C'\bar y-b^\top Cy
   =\Delta_z\bigl((D_2)_j-\gamma(D_2)_k\bigr)=0
\]
by (1). For a nonunary grade-twelve root, if every branch factor has grade at most ten, the vector restricts exactly and the source pair agrees. The sole remaining partition is \(11+1\), whose smaller factor is \(c\). Equation (5) with \(p=x\) and \(p=x^2\) then gives respectively the ordinary and clock-weighted outputs. This covers the grade-twelve rooted products as well as rooted extensions.

At grade thirteen, a unary root is again handled by \(D_1=0\) on both tableaux, since both the ordinary and the clock-weighted outputs just matched at grade twelve. For a nonunary root, all factors of grade at most ten restrict and agree on the source pair. Otherwise a grade-twelve factor is multiplied by \(c\), giving the matched grade-twelve clock-weighted output, or a grade-eleven factor is multiplied by one grade-two factor or by two grade-one factors. A grade-two weight vector is \(c^{\odot 2}\) or \(Ac=c^{\odot 2}/2\). The actual retained \(Ac\) equals its original restriction by the induction through grade ten; thus the original \(C(2)\) identity is also valid in the fold. The remaining case is therefore (5) for \(p=x^2\), possibly with the scalar \(1/2\). No other positive-grade partition contains a factor of grade at least eleven. All original elementary weights through order fourteen are recovered. This proves the genuine width-nineteen conclusion, not a projected rank test.

## 3. Consequences for the actual two extra raws

If \(j_1,j_2\) both have clock one, use \(j=j_1,\ k=j_2\): both \(D_2\) coefficients are zero in the original tableau by the terminal theorem, so (1) gives the contradiction. For any common clock \(a\), this also excludes the case \(D_2=0\). Equivalently, when \(D_2\ne0\), writing \(\beta_i\) for the earlier packet's two slopes, the exact line \(D_2\in M_2=\ker\beta\) makes (1) equivalent to \(b_{j_1}\beta_1+b_{j_2}\beta_2=0\). Indeed \(D_2\) is a nonzero multiple of \(\beta_2d_1-\beta_1d_2\), and the extra coordinates of the \(d_i\) are independent with the usual unit entries.

In \(\lambda=0\), the late-correction and terminal packets show that both extras are after the sixth proper zero-\(u\) debut. The only possible new nonzero ordinary pool thereafter is the last proper zero-\(u\) group, of clock \(\tau\); the ordinary-bearing origin group has already debuted at the first physical row. Any later otherwise fresh raw with nonzero \(b\) in a group of zero ordinary pool must have a later same-group extra, or it could not cancel its own coefficient. If both extras have clock \(a\), every such raw from \(j_1\) on therefore has clock \(a\). If the final proper zero-\(u\) group has already debuted by \(j_1\), or has \(\tau=a\), every \(b\)-bearing raw from \(j_1\) on has clock \(a\). Lower triangularity and the true \(D_1\) then give at either extra row \(j\),
\[
 (D_2)_j=(1-a)(A^\top b)_j-(1-a)^2b_j/2=(1-a)^2b_j/2.
\]
Condition (1) holds, a contradiction. Thus the surviving common-clock case has its last proper zero-\(u\) debut \(r(\tau)\) strictly between the extras, with \(\tau\ne a\); its group is a singleton and its raw weight is \(B_\tau\ne0\). From \(j_1\) on this is the only non-\(a\) clock with a nonzero raw output weight. Using \(D_1\) once more, and using that no earlier raw affects the terminal column, gives
\[
 (D_2)_{j_1}-\frac{b_{j_1}}{b_{j_2}}(D_2)_{j_2}
     =(a-\tau)B_\tau a_{r(\tau),j_1}.
\]
A zero tap would meet (1), so this actual tap is nonzero. This last survivor is not excluded, and the unrestricted real DIRK14 bound remains 20–21.

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-surplus-slopes-and-terminal-chronology	5016a509e6fa75b2afb12a1e213aaa813a9c4050c495d42e9a28038f793fe71d
dirk14-width-twenty-low-nineteen-ranktwo-lambda-zero-late-duplicate-correction	2855445b063644d9e366c70087f72e7d03d6f0bb93d2d520194a70aff8322f1a
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-nineteen-original-complete-audit	43323ed1cf99d86771d62780df39e71ddb2169d1225ed95905495074c63124ff

Original \(C(2)\) is the ingress in the last-double two-local-lines equal-support packet, pinned by the correction parent. \(D_1=0\) holds from full \(E_{12}\) as used in the terminal parent. No numerical or Lean run is needed.
