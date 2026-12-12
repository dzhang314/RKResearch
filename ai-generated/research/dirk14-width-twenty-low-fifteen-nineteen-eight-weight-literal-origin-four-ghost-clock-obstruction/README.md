# Clock restrictions on the two-exterior four-ghost prefix

In the normalized real width-twenty DIRK14 seven-pair chart with \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume eight ordinary nonzero weights, a weighted literal first class and two weighted exterior singletons. Use the [actual four-ghost layout](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-four-ghost-prefix/README.md): the four exterior ghost raws have indices \(2,3,4\) and one of \(5,6\).

**Clock exclusion.** At least three distinct nonzero numerical clocks occur on the four ghosts. The physical clocks \(a=c_2,b=c_3\) are nonzero and distinct, and \(c_4\ne b\).

**Conditional Radau lemma.** If the first non-ghost proper row sees just two distinct nonzero ghost clocks \(a,b\) in its strict prefix, its own clock \(r\) is distinct from them. Its diagonal is zero and
\[
                 \{a/r,b/r\}=\{(6-\sqrt6)/10,(6+\sqrt6)/10\}.
\]
This conclusion allows zeros and multiple raw occurrences at the two clocks.

**Interposed corollary.** In the conditional case of that lemma, the prefix must be interposed: the first non-ghost proper row is \(5\), the last ghost is \(6\), and \(c_6\notin\{0,a,b,r\}\). The new-clock branch remains open. These are not an unrestricted stage bound or an exclusion of the entire two-exterior chart.

## 1. Exact rooted duplicates can be deleted

The [genuine low flag](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md#1-all-genuine-fifth-inputs-are-constant-on-each-dirty-fibre) gives \(C(2)\), \(f_3=1,f_4=2,f_5=3\), and \(F_5=F_4+CF_4\) with \(U=F_5+CF_5\). Here \(U\) is the four exterior axes by the [two-exterior invariant-mask argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-invariant-mask-early-live/README.md#1-the-actual-one-clock-cut). In particular \(F_3,F_4,F_5\) vanish at every non-ghost raw.

For a duplicate check, group two candidate equivalent rows and leave other predecessor rows as singletons. If the two actual rows have equal tap sums into each group, counting all unavailable upper-triangular taps as zero, their elementary-weight vector values are equal for every rooted tree. Indeed the leaf values coincide. In an extension, the lower-grade values are equal within the candidate group by induction, so only the two equal grouped tap sums matter, including taps into each row's own diagonal. Rooted sums preserve the equality pointwise. If the later candidate has zero ordinary weight, delete it and add its tap coefficient in each retained row into the earlier candidate's column. The additions are lower triangular, because a retained row with a deleted-column tap is later than the deleted row. At every retained row the original extension value is unchanged by this transfer, using the proven full rooted equality and induction on the reduced tableau. Rooted sums also restrict, and the removed ordinary weight is zero. Thus all elementary weights and the real order are preserved. A deletion contradicts the [original nineteen-stage exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

Write
\[
                  \mathbf g\coloneqq A\mathbf c^{\odot2}
                                      -\mathbf c^{\odot3}/3\in F_3 .
\]
The literal first row is zero. If \(c_2=0\), row \(2\) is a duplicate of the origin: both have zero row sum and read only the origin group \(\{1,2\}\). Thus \(a=c_2\ne0\); \(C(2)\) gives \(A_{22}=a/2\) and \(g_2=a^3/6\ne0\). If \(c_3=0\), \(C(2)\) forces its only proper tap into row \(2\) to vanish, so row \(3\) duplicates the origin. If \(c_3=a\), \(C(2)\) forces the same total tap \(a/2\) into \(\{2,3\}\) at both rows, and their row sums are the same clock \(a\). They are duplicates. Thus \(b=c_3\ne0,a\).

With just the two earlier proper clocks \(a,b\), a row \(4\) sharing \(a\) or \(b\) is a duplicate of the corresponding earlier row if its value of \(g\) also agrees. Indeed \(C(2)\) and equality of \(g\) give the same first two scalar moments of the taps aggregated at the two distinct nonzero clocks \(a,b\). The two aggregated coefficients therefore agree, and the origin coefficient agrees by equal row sum. The comparison is precisely into the repeated pair group and the singleton at the other clock. If \(c_4=0\) and \(g_4=0\), the two moments instead kill both proper taps separately, and row \(4\) duplicates the origin. Thus all these equalities of \(g\) are forbidden.

## 2. The ghost flag forces a clock distinction

Let \(\lambda\ne0\) on \(U\) annihilate the hyperplane \(F_5\). From the genuine \(F_5+CF_5=U\) the rows \(\lambda,\lambda C\) are independent, and
\[
          F_4=\ker_U(\lambda,\lambda C),\qquad
          F_3=\ker_U(\lambda,\lambda C,\lambda C^2).
\]
For the first identity use \(F_4+CF_4=F_5\) and rank two. The support of \(\lambda\) uses at least three distinct numerical clocks: with at most two, the first kernel is clock-invariant by separating its supported clock fibres, contradicting \(F_4+CF_4\) of rank three. The first three clock rows of \(\lambda\) therefore have rank three, and the genuine inclusions \(F_3,CF_3\subset F_4\) give the second identity by dimension. If there are just three support clocks, the last kernel is also invariant by separating its three clock fibres. Hence a noninvariant \(F_3\) requires four distinct ghost clocks with all four \(\lambda\) entries nonzero. On those clocks a nonzero generator \(\mathbf g\) has all four ghost entries nonzero, since any three supported columns of the moment matrix are independent. In that case
\[
                         F_4=\mathbf g\mathcal P_1(C),\qquad
                         F_5=\mathbf g\mathcal P_2(C)
\]
by the two advancing identities and rank.

If \(c_4=b\), the no-duplicate argument gives \(g_4\ne g_3\). Thus \(F_3=\mathbb R\mathbf g\) has nonzero support both at \(a\) (row \(2\)) and at \(b\), hence is not invariant, contradicting the repeated ghost clock. This proves \(c_4\ne b\). If \(c_4=a\), the repeated clock instead forces \(F_3\) invariant, hence its support is at \(a\), with \(g_4\ne g_2\). If \(c_4=0\), then \(g_4\ne0\), so \(F_3\) is noninvariant.

## 3. Two available proper clocks force the exact Radau data

Let \(R\) be the first actual non-ghost proper row with clock \(r\). Suppose its strict prefix has precisely two distinct nonzero ghost clocks \(a,b\). All earlier non-ghost clocks are zero. The exact \(C(5)\) scalar identities at row \(R\) show \(r\ne a,b\): otherwise the clocks available to that row would lie in \(0,r,u\) for one other proper \(u\), where \(x(x-r)(x-u)^2\) vanishes despite its nonzero oriented primitive at \(r\).

Put \(S=a+b,\ p=ab\), and define
\[
 \begin{split}
 Q(x)&\coloneqq x(x-a)(x-b),\\
 \mathbf u&\coloneqq A Q(\mathbf c)-\mathcal JQ(\mathbf c)\in F_4,\qquad
 \mathcal J Q(x)\coloneqq\int_0^x Q(t)\,dt .
 \end{split}
\]
Before \(R\) the input \(Q(\mathbf c)\) vanishes, so \(u_i=-\mathcal JQ(c_i)\) on all those prior raws. At \(R\), the genuine purity of \(\mathbf u\) gives \(\delta Q(r)=\mathcal JQ(r)\) for the actual diagonal \(\delta=A_{RR}\). The degree-four input \((x-r)Q\) vanishes throughout the prefix including \(R\); exact \(C(5)\) gives its primitive at \(r\) zero. Integration by parts yields
\[
                         \int_0^r\mathcal JQ(x)\,dx
                              =-\mathcal J((x-r)Q)(r)=0 .
\]
Here \(\mathcal JQ\) has degree four, so its exact primitive evaluation by row \(R\) is also a genuine \(C(5)\) identity. Since \(A\mathbf u\in F_5\) vanishes there, using the exact values of \(\mathbf u\) before \(R\) gives
\[
           0=(A\mathbf u)_R=-\int_0^r\mathcal JQ(x)\,dx
                                          +\delta\,\mathcal JQ(r).
\]
Thus \(\delta^2 Q(r)=0\) and \(\delta=0\), since \(Q(r)\ne0\). Both \(\mathcal JQ(r)\) and \(\mathcal J(xQ)(r)\) vanish. Their two scalar equations are \(3r^2-4Sr+6p=0\) and \(12r^2-15Sr+20p=0\), whence
\[
                          S=6r/5,\qquad p=3r^2/10 .
\tag{1}
\]
This is the stated Radau condition. The equations tolerate zero or repeated ghost raws and use the actual row \(R\).

## 4. A common affine ratio on the two low-clock prefixes

For the rest of the proof use the same \(Q,\mathbf u,S,p\) in a case where (1) has been earned and \(c_4=0\) or \(a\). Define
\[
        \mathbf v\coloneqq A[(x+S)Q](\mathbf c)
                               -\mathcal J[(x+S)Q](\mathbf c)\in F_5 .
\]
On the first three ghost raws these two pure columns are the negative scalar primitives, since their inputs vanish throughout stages \(1\)–\(4\). In particular \(u(a)=a^3(a-2b)/12\) and \(u(b)=b^3(b-2a)/12\), both nonzero by (1).

If \(c_4=a\), then \(F_3\) is invariant at \(a\) and \(g_4\ne g_2\). The nonzero value \(u(b)\) shows \(\mathbf u\) independent of \(\mathbf g\); hence \(F_4=\operatorname{span}\{\mathbf g,\mathbf u\}\), and \(C\mathbf g=a\mathbf g\) gives \(F_5=\operatorname{span}\{\mathbf g,\mathbf u,C\mathbf u\}\). On the repeated \(a\), \(\mathbf v,\mathbf u,C\mathbf u\) all agree at the two raws while \(\mathbf g\) differs. Thus \(\mathbf v\) has zero \(\mathbf g\)-coefficient in this basis, so \(\mathbf v=(B+DC)\mathbf u\).

If \(c_4=0\), \(F_3\) is noninvariant by §2 and \(\mathbf g\) nowhere zero on the four ghost raws. The ratios \(u/g,v/g\) are respectively affine and quadratic on their clocks, and both vanish at \(c_4=0\); hence \(\mathbf u=\beta C\mathbf g\) with \(\beta=(a-2b)/(2a)\ne0\) and again \(\mathbf v=(B+DC)\mathbf u\).

In either case expansion of the two scalar primitives gives their ratio at \(a\) and at \(b\) by symmetry:
\[
 \frac{v(a)}{u(a)}
       =\frac{(8/5)a^2-2ab-2b^2}{a-2b},
 \qquad
 \frac{v(b)}{u(b)}
       =\frac{(8/5)b^2-2ab-2a^2}{b-2a}.
\]
Their affine interpolation gives
\[
 \begin{split}
 B&=\frac{2S(5S^2-23p)}{5(2S^2-9p)}=4r/5,\\
 D&=\frac{6(S^2-4p)}{5(2S^2-9p)}=8/5 ,
 \end{split}
\tag{2}
\]
by (1). The denominator \(2S^2-9p=9r^2/50\) is nonzero. All ratios here are evaluated on the actual known early ghost raws; in the repeated case their equal \(u,v\) values have already been proved.

## 5. Exclusion of just two nonzero ghost clocks

Suppose the only distinct nonzero ghost clocks are \(a,b\). Then \(\lambda\) has at most three support clocks, so \(F_3\) is invariant at \(a\). By §2, \(c_4\) is neither \(b\) nor zero, so it is \(a\). Since \(\lambda\) must see at least three supported clocks, the last ghost \(l\) has clock zero. The first retained proper row sees precisely \(a,b\) earlier, so §3 applies, including \(r\ne a,b\).

At the last ghost \(l\), the only possible earlier raw on which \(Q\) is nonzero is the first retained proper row \(R\), if it lies in the prefix. Since \(c_l=0\), the two primitive values at \(l\) are zero. Thus \(v_l=(r+S)u_l\) and \(u_l=A_{lR}Q(r)\) if \(R<l\), or \(u_l=0\) otherwise. By (2), \(v_l=B u_l\), and \(r+S=11r/5\ne B\). Hence \(u_l=0\) and any tap into \(R\) vanishes. Since \(F_3\) is invariant at \(a\), also \(g_l=0\). The identity \(A\mathbf g\in F_4=\operatorname{span}\{\mathbf g,\mathbf u\}\) now gives \((A\mathbf g)_l=0\).

Only \(a,b\) can contribute nonzero-clock taps at \(l\). The first two scalar moments vanish by \(C(2)\) and \(g_l=0\); hence the pooled taps to \(a,b\) are both zero. The tap to the singleton \(b\) is zero, and \((A\mathbf g)_l=0\) splits the two zero-sum taps to the repeated \(a\) into zero individual taps because \(g_2\ne g_4\). Row \(l\) therefore reads only the two zero-clock rows, the origin and itself, with total tap zero by its row sum. It is a rooted duplicate of the origin by §1, and its deletion is impossible. This proves the three-clock exclusion.

## 6. The last ghost cannot share the first retained proper clock in the interposed low-clock case

If the first retained proper row sees only two earlier nonzero ghost clocks, §5 means a further ghost must occur later to supply a third such clock. Thus the exact layout is \(R=5,l=6\) and \(c_4=0\) or \(a\), and \(c_6\notin\{0,a,b\}\). Suppose \(c_6=r\). By §3 the two primitives at \(r\) of \(Q\) and \((x+S)Q\) are both zero, and all earlier stage clocks before \(5\) are in \(0,a,b\). Hence
\[
     u_6=(A_{65}+A_{66})Q(r),\qquad v_6=(r+S)u_6 .
\]
But (2) gives \(v_6=(B+Dr)u_6\), with \(B+Dr=12r/5\ne r+S\). Thus \(u_6=0\) and \(A_{65}+A_{66}=0\). If \(c_4=0\), this contradicts \(u_6=\beta r g_6\ne0\) from §4.

If \(c_4=a\), \(F_3\) is supported at \(a\), so \(g_5=g_6=0\); also \(u_5=u_6=0\). Consequently both values of \(A\mathbf g\) there are zero by the \(F_4\) basis from §4. The first two scalar moments at rows \(5,6\) are identical by \(C(2)\) and \(g_5=g_6=0\). Both rows have aggregate zero tap to the clock \(r\) group, for row \(5\) because its diagonal is zero by §3. The two moment equations therefore fix the same pooled taps to \(a,b\) at both rows. Their \(A\mathbf g\) equations split the individual two \(a\) taps uniquely in the same way, using \(g_2\ne g_4\). The origin tap agrees by equal row sum. Thus the two rows have equal predecessor taps and equal grouped taps into the candidate duplicate group \(\{5,6\}\). The rooted induction in §1 uses equality at each preceding grade before combining that group's taps, so the actual, potentially nonzero diagonal \(A_{66}\) does not invalidate the duplicate equality. Transfer every later tap from the unweighted ghost \(6\) to row \(5\) and delete \(6\), again impossible. This proves the remaining clock distinction in the interposed corollary.

## Replay

This is a source-only clock obstruction. The replay verifies its ranked flag, actual layout, and exact deletion endpoints without launching any large arithmetic.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
