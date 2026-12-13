# The later pole requires two weighted raws, and the terminal two raws are weighted

**Theorem.** In the original real ordinary twenty-stage DIRK14 tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic and active zero-\(\xi\)-pool double, take exactly three actual weighted exterior cleans including the literal origin, and physical interleaving \(i<a<t<j\). Then at least **two ordinarily weighted raws are strictly after the second pole raw \(j\)**. The last two physical raws are both ordinarily weighted and off-pole. These assertions are independent of the first pole's debut and the value of \(\Lambda\). In the separate case that the **original** \(D_2=0\), the last **three** physical raws are ordinarily weighted. No claim is made for other rank tuples, new values of the unrestricted stage bound, or a complete interleaving exclusion. This is source only.

## 1. Original adjoints and the strict suffix

Let \(B=A^{\mathsf T}\), and let grade be rooted size minus one, \(M_k=\operatorname{Ann}E_{13-k}\). Define the three actual adjoint errors
\[
  D_k=B(b\odot c^{\odot(k-1)})-
                 b\odot(1-c^{\odot k})/k,\qquad k=1,2,3 .
\]
For a rooted stage column of grade \(m\le13-k\) with scalar model \(p\), the two weighted pairings give
\(\int_0^1 x^{k-1}\int_0^x p(y)\,dy\,dx\) and
\(\int_0^1 (1-y^k)p(y)/k\,dy\), respectively. The grades are at most \(m+k\le13\); the equal integrals prove \(D_k\in M_k\) by exact order fourteen and linearity.

The [true reverse strip](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md) and [active-pole chronology](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md) give \(M_2=\mathbb Rq\) with \(q=\xi\odot(c-\rho)\) after scaling the nonconstant affine mark. Both \(Cq\) and \(Bq\) belong to \(M_3\) by the inclusions \(CE_{10},AE_{10}\subseteq E_{11}\). The rank \(e_{10}=18\) gives \(\dim M_3=2\), and \(q,Cq\) are independent since at least two distinct off-pole \(R\) labels have nonzero \(q\). Therefore
\[
 D_1=0,\qquad D_2=\lambda q,\qquad
 D_3=q\odot L(c),\qquad Bq\in\operatorname{span}(q,Cq),\qquad \deg L\le1 ,
\]
where \(D_1=0\) uses \(e_{12}=20\), not a normalization. In particular all three \(D_k\) and \(Bq\) vanish at the actual \(j\), regardless of whether \(D_2\) is the nonzero generator.

The ordinary weight \(b_j\ne0\) is paid by the original chronology. The common pole clock satisfies \(\rho\ne1\) by the [numerical pole-one exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-numerical-pole-one-complete/README.md), which does not assume a terminal pole. Every raw strictly after \(j\) is in \(R\) and off-pole, with actual \(q_\ell\ne0\) and pairwise distinct clocks. Indeed the only four raws outside \(R\) are \(O,s,a,t\). The hidden cubic is supported at \(s\); at the first physical nonzero clock \(d_0\), true \(C(2)\) gives the diagonal \(d_0/2\), hence a nonzero cubic defect \(d_0^3/6\). So \(s\) is before the proper cleans. The only repeated label *within* \(R\) is the pole pair. These facts allow a later off-pole clock zero, or a coincidence with an earlier exterior clock; neither creates a repeated label within this suffix.

For any row \(h\) at which \(D_1,D_2,D_3\) vanish, write \(r=c_h\). Combining \(D_2-rD_1\) and \(D_3-2rD_2+r^2D_1\) at this coordinate gives the two actual column equations
\[
 \sum_{\ell>h} b_\ell A_{\ell h}(c_\ell-r)=b_h(1-r)^2/2,\qquad
 \sum_{\ell>h} b_\ell A_{\ell h}(c_\ell-r)^2=b_h(1-r)^3/3.
 \tag{1}
\]
The diagonal disappears under centering. The sums are over physical later rows, not pooled signed weights. Neither equation needs a sign condition.

## 2. Two later ordinary weights are necessary

At \(h=j\) the first equation (1) has a nonzero right side because \(b_j\ne0,\rho\ne1\). So there is at least one later weighted row. If the only later weighted row is \(Y\), its single term in (1) is nonzero, and division of the two exact moments gives
\[
                         c_Y-\rho=2(1-\rho)/3 .
 \tag{2}
\]
In particular \(c_Y\ne1\).

If \(Y\) is the only physical later row, the actual \((Bq)_j=0\) is \(A_{Yj}q_Y=0\), since \(q_j=0\). As \(q_Y\ne0\), the tap is zero, contradicting (1).

Otherwise there is an ordinarily unweighted raw \(z>j\), \(z\ne Y\). At the \(z\) coordinate of \(D_1=0\) the only possible weighted term is \(b_Y A_{Yz}\) if \(Y>z\); thus that term is zero, or absent by causality if \(Y<z\). All terms of \((D_2)_z\) are then zero as well. Since \(q_z\ne0\), this forces the *whole* \(D_2=0\). At the last ordinarily weighted row \(Y\), \(D_1=D_2=0\) now give \(A_{YY}=1-c_Y\) and \(c_YA_{YY}=(1-c_Y^2)/2\), after division by \(b_Y\ne0\). Thus \(c_Y=1\), contrary to (2). No zero-tap inference was made from signed pool cancellation.

## 3. The terminal two physical raws are weighted

Let \(X<Y\) be the last two ordinarily weighted rows. Both are in the strict off-pole suffix of \(j\), as just proved, with distinct numerical clocks \(x=c_X,y=c_Y\). Suppose there is an unweighted raw \(z>X\). There is at most one later weighted row in the actual \(z\) column, namely \(Y\). As in §2, \(D_1=0\) kills its weighted tap, so \((D_2)_z=(D_3)_z=0\). Thus \(D_2=0\) globally since \(q_z\ne0\), and \(D_1,D_2\) at \(Y\) give \(y=1,A_{YY}=0\). Consequently \((D_3)_Y=0\) (there is no weighted row later than \(Y\)). Both \(q_z\) and \(q_Y\) are nonzero, and their clocks are distinct. The affine multiplier \(L\) has both as roots, so \(D_3=0\) globally.

Apply (1) at \(X\), where only the later weighted \(Y\) contributes. Since \(x\ne y=1\), the first moment is nonzero and the ratio gives \(1-x=2(1-x)/3\), impossible. There can be no unweighted raw after \(X\), proving that \(X,Y\) are the actual final two physical raws and \(j\le18\).

## 4. The separate exact \(D_2=0\) tier

Suppose the original \(D_2=0\) globally. Then the final weighted clock is \(y=1\) by the exact \(Y\) calculation, and \((D_3)_Y=0\). Let \(U\) be the third-last ordinarily weighted row; it exists and \(U\ge j\), since \(b_j\ne0\) and there are at least two later weighted rows. If an ordinarily unweighted \(z>U\) occurred, the only possible weighted inputs to its transposed column would be at \(X,Y\), or a subset by causality. The genuine equations \((D_1)_z=(D_2)_z=0\) are the two moments of those actual weighted taps against \(1,c\). Their distinct clocks \(x,y\) make the two-column Vandermonde invertible; in a one-column suffix its constant row suffices. Thus all these weighted taps vanish and \((D_3)_z=0\). Since \(z>U\ge j\), \(q_z\ne0\); also \(q_Y\ne0\) and \(c_z\ne y\). The affine multiplier vanishes at both, giving \(D_3=0\) globally, which contradicted the two terminal weighted clocks in §3. Thus the original last three physical raws are weighted. In this tier \(D_3\) is necessarily nonzero and its affine \(L\) is a nonzero multiple of \(x-1\); this is not an assertion that \(D_2=0\) is automatic in the chart.
