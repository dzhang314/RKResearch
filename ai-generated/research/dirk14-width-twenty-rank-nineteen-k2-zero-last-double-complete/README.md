# A causal reordering closes the last double at zero moving coupling

**Theorem (real, scoped).** No original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen has all of
\[
 (e_6,e_7,e_{11})=(13,14,19),\qquad
 \dim U_r=2,\qquad U_r\not\subset M_4,\qquad
 (\dim M_4,\dim M_5)=(3,4)
\]
and zero ordinary weighted moving coupling. Here \(M_j=\operatorname{Ann}E_{13-j}\), with grade equal to tree size minus one, and \(U_r\) is the maximal clock-invariant subspace of \(M_6\). The \(\dim M_5=5\) placement, nonzero coupling, and unrestricted width twenty are not excluded.

We first constrain the forward pure spaces. This will prove equal low-grade profiles on the terminal annihilator's actual support and bound the number of physical stages that could connect the first proper weighted witness to an early origin. We can then apply the order-fourteen terminal trim, after a causal reordering if needed.

## 1. Forward restrictions common to both rank-three fourth placements

Use the original forward clock \(C\), stage weights \(\mathbf b\), weighted multiplication \(B=\operatorname{diag}(\mathbf b)\), and genuine pure spaces \(F_j\). The original scalar grading gives \(B F_j\subset M_j\) by the grade-thirteen pairing and \(A F_j\subset F_{j+1}\) by extension. The [forward core and coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(f_3=2\), the maximal invariant pure subspace \(U_f\) of \(F_6\) with \(z=\dim U_f\le3\), and the actual bands
\[
 F_6=U_f+\mathbf w\mathcal P_{5-z}(C),\qquad
 F_7=U_f+\mathbf w\mathcal P_{6-z}(C),\qquad
 L_7(\mathbf c)=\mathbf u+\mathbf w\odot S(\mathbf c)\in F_7
\]
for \(\mathbf u\in U_f\) and the shifted Legendre polynomial \(L_7\). Its zeros are the seven proper Gauss nodes. The bands have at least \(8-z\) effective head labels. In particular, for \(j=3,4,5\) the genuine \(F_j\) lies in the cap
\[
                  V_j\coloneqq U_f+\mathbf w\mathcal P_{j-1-z}(C). \tag{1}
\]
Here a negative polynomial degree means the zero space. Indeed, advance an excessive numerator by the clock until its first degree above \(5-z\); the resulting degree \(6-z\) cannot agree with a grade-six polynomial on the effective labels.

The [rank-three fourth dispatcher](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md) earns the true local line \(M_2=\mathbb R\mathbf q\), the one-dimensional quotient \(U_r/M_2\), and \(M_4\cap U_r=M_2\). Project only \(\mathbf q\) in reflected physical order, writing \(\pi_r\) for its clock-commuting reduction. Write \(s_0\) for the **original** clock of the complementary local quotient, so its reflected clock is \(\rho=1-s_0\); write \(\overline{\mathbf r}\ne0\) for the retained line. The same dispatcher shows this is a non-Gauss clock, with some genuinely nonzero retained ordinary weight there. In fact \(s_0\ne0\): if \(\rho=1\), the three first distinct retained weighted labels have one value \(1\) and two proper Gauss values. They have no preceding weighted origin and must satisfy the dispatcher's equation
\[
                  2ab(a+b)+c(a^2+b^2-6ab)=0.
\]
The exact check below excludes \(1\) in each of the three chronological positions over \(\mathbb R\).

Zero moving coupling gives \(BF_6\subset U_r\), so define \(\mu:F_6\to\mathbb R\) by
\[
                         \pi_r B\mathbf f\coloneqq
                                      \mu(\mathbf f)\overline{\mathbf r}.       \tag{2}
\]
The reversal in \(\pi_r\) is understood. The map is tested on the original arrays: \(\pi_r\) and \(B\) commute with clock evaluation in their respective indexing. Thus \(\mu\) vanishes on invariant vectors supported away from \(s_0\), and \(\mu(\mathbf w P(C))=P(s_0)\mu(\mathbf w)\) on the band. The vector
\[
                          \mathbf g\coloneqq\mathbf u+S(s_0)\mathbf w
\]
in the lowest cap containing \(U_f+\mathbb R\mathbf w\) agrees with the nonzero constant \(L_7(s_0)\) at **every** original row of clock \(s_0\). Its weighted projection is therefore nonzero, since the retained weight block at this clock is nonzero. In particular \(\mu\) is nonzero on \(U_f+\mathbb R\mathbf w\).

Now \(BF_4\subset M_4\cap U_r=\mathbb R\mathbf q\). Thus \(F_4\subset V_4\cap\ker\mu\); \(V_4\) has dimension four and the true \(f_4\ge3\), so this is equality and \(f_4=3\). If \(\dim M_5=4\) the [paid last-double band](../dirk14-width-twenty-rank-nineteen-k2-last-double-nonzero-complement-exclusion/README.md) also gives \(M_5\cap U_r=\mathbb R\mathbf q\). In that placement the same argument with \(V_5\) gives \(f_5=4\). This latter restriction is not used in the other placement.

## 2. The genuine forward origin makes the core at most two-dimensional

Suppose first that \(z=3\). If \(\mu|_{U_f}=0\), equality at grade four gives \(F_4=U_f\), contradicting the [forward invariant-fourth exclusion](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md). Otherwise \(K=U_f\cap\ker\mu\) is a clock-invariant plane, \(U_f/K\) is supported just at \(s_0\), and \(F_3=K\) by (1), \(F_3\subset F_4\), and \(f_3=2\). Choose \(\mathbf u_0\in U_f\) supported at \(s_0\) with \(\mu(\mathbf u_0)=1\), and set \(\widehat{\mathbf w}=\mathbf w-\mu(\mathbf w)\mathbf u_0\). Then \(F_4=K+\mathbb R\widehat{\mathbf w}\), and the \(L_7\) decomposition holds with the new head and a different \(\mathbf u\in U_f\), because \(S(C)\mathbf u_0=S(s_0)\mathbf u_0\).

Suppose instead that \(z=2,\ \mu|_{U_f}=0\). Now (1) gives \(F_3=U_f\), and \(F_4=U_f+\mathbb R(C-s_0 I)\mathbf w\). Take \(K=F_3\) and \(\widehat{\mathbf w}=(C-s_0 I)\mathbf w\). We show that these two cases are both impossible.

Project the actual invariant plane \(K=F_3\) by earliest same-clock pivots in **forward** physical order. Denote the reduction by \(\pi_f\), zero reinsertion by \(E_f\), and retained operator, clock and base by \(A'=\pi_f A E_f\), \(X_f\), \(\mathbf v_f=\pi_f\mathbf1\). The operator remains lower triangular by the [causal projection argument](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md). Its scalar functional is \(\mathbf b^{\mathsf T}E_f\), not summation. It gives exact scalar quadrature through degree thirteen since \((I-E_f\pi_f)P(\mathbf c)\in K\) is pure. For every degree-three scalar input \(P\), the projected primitive discrepancy belongs to the **constant** line \(\mathbb R\pi_f\widehat{\mathbf w}\): the original error is in \(F_4\), and the projection correction uses only \(A K\subset F_4\).

Choose the first two distinct nonzero **base-live** labels \(a_f,b_f\) using the actual first nonzero entries of \(\mathbf v_f\). They exist by exact scalar quadrature and the positive integral of \(x^2(x-a_f)^2\) if there were at most one such label. If no base-live origin precedes the second, the cubic space \((x-a_f)(x-b_f)\mathcal P_1\) has zero inputs through both rows. Its projected error map has rank at most one, so the primitive determinant \(a_f^2 b_f^2(a_f-b_f)^3/24\ne0\) is a contradiction. Thus there is an actual base-live origin \(o_f\) before the second witness. The cubic \(x(x-a_f)(x-b_f)\) has zero input through both witnesses. Its error at \(o_f\) has no scalar part; a nonzero head at \(o_f\) would annihilate its constant error multiplier and force both proper primitives to vanish. Those two primitives are \(a_f^3(2b_f-a_f)/12\) and \(b_f^3(2a_f-b_f)/12\), not both zero. Therefore
\[
                             (\pi_f\widehat{\mathbf w})_{o_f}=0 .                \tag{3}
\]

For \(z=3,\ \mu|_{U_f}\ne0\), all \(U_f/K\) is at \(s_0\ne0\), so at this **same retained forward row** the projected \(L_7\) identity gives \(L_7(0)(v_f)_{o_f}=S(0)(\pi_f\widehat{\mathbf w})_{o_f}\), contradicting (3). For \(z=2,\ \mu|_{U_f}=0\), projection kills \(U_f\) and the same identity with \(\mathbf w\) gives \((\pi_f\mathbf w)_{o_f}\ne0\). Its head multiple \((X_f-s_0 I)\pi_f\mathbf w\) is then nonzero there, again a contradiction. Consequently \(z\le2\), and at \(z=2\) the functional \(\mu|_{U_f}\) is nonzero.

## 3. Every fibre already has its grade-six numerical trace at grade three

Now \(V_3\) has dimension three and includes \(U_f+\mathbb R\mathbf w\), on which \(\mu\ne0\). Thus \(F_3=V_3\cap\ker\mu\), and \(U_f\cap\ker\mu\subset F_3\) has dimension at most one. On any single numerical fibre, \(F_6\) has the same trace as \(U_f+\mathbb R\mathbf w\).

* At \(s_0\), any vector in \(U_f+\mathbb R\mathbf w\) can be adjusted by a multiple of \(\mathbf g=\mathbf u+S(s_0)\mathbf w\) to belong to \(F_3\). On that fibre \(\mathbf g=L_7(s_0)\mathbf1\), so the adjustment changes only the scalar trace.
* At a different clock, if \(\mu|_{U_f}\ne0\), the same adjustment can instead use \(\mathbf u_0\in U_f\) supported at \(s_0\) with \(\mu(\mathbf u_0)=1\); this does not change the trace there.
* At a different clock, if \(\mu|_{U_f}=0\), then \(z\le1\). The genuine \(F_3\) contains \(U_f\) and \((C-s_0 I)\mathbf w\); the latter recovers the head trace at every clock different from \(s_0\).

Adding the scalar constants on each fibre gives \(E_6|_{\text{fibre}}=E_3|_{\text{fibre}}\) at **every** numerical clock. In the last-double placement, for \(\mathbf v\in E_3\) we have \(\mathbf q\odot\mathbf v\in M_5\) because \(E_3\odot E_8\subset E_{11}\) and \(\mathbf q\) annihilates \(E_{11}\). Its support is in the local \(M_2\) fibre, hence its span is a clock-invariant subspace of \(M_5\subset M_6\). By \(M_5\cap U_r=\mathbb R\mathbf q\), it is a multiple of \(\mathbf q\). Thus \(E_3\) is constant on the physical support of \(\mathbf q\), and the fibre equality proves the same of \(E_6\).

We will also need the support count. A one-clock member of \(M_7\) lies in \(U_r\): the true head polynomial has degree at most four on at least six effective labels and cannot be supported at only one of them. Consequently the space of coordinate differences on an \(m\)-row constant-profile support gives \(m-1\le\dim (U_r)_{\text{local}}\). The nonzero \(\mathbf q\) kills constants, so \(m\ge2\). If its clock differs from the complement, \(m=2\), including when the original terminal clock is a proper Gauss node. If the two local lines are on the same fibre, \(m\le3\); for \(m=3\) those coordinate differences already fill \(U_r\), so the whole raw weighted non-Gauss block, which lies in \(U_r\), is supported on those three rows.

## 4. Apply the terminal trim in the two remaining chronologies

Now restrict to \(\dim M_5=4\). The [nonzero-complement exclusion](../dirk14-width-twenty-rank-nineteen-k2-last-double-nonzero-complement-exclusion/README.md) and [third-origin exclusion](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-third-exclusion/README.md) leave \(\rho=0\), with the first retained weighted origin either before the first proper weighted witness or between the first two. In reflected physical order let \(\alpha=1-c_s\) denote the original terminal's reflected clock, \(N\) the reversed transpose, \(N'=\pi_r N E_r\) the literal retained principal submatrix, \(\widehat{\mathbf b}=\mathbf b-(b_s/q_s)\mathbf q\) the true shifted weights, and \(\mathbf d=N\mathbf q-\alpha\mathbf q\) the true terminal advance. The first reflected row is the original terminal; \(\mathbf d\) is zero there by \(D_1=0\), and \(\pi_r\mathbf d\) is either zero (then \(\mathbf d=0\)) or spans \(\pi_r M_3\). The retained weights are \(\pi_r\mathbf b\) and the head is the genuine line \(\pi_r M_3\).

By the [origin-prefix proof](../dirk14-width-twenty-rank-nineteen-k2-last-double-origin-prefix/README.md), before the fourth proper weighted witness all origins are head-silent, no unweighted row is head-live, and the first proper head is nonzero. If there is a weighted origin before the first proper witness \(a\), the earliest possible nonzero row of \(\mathbf d\) is exactly that first proper row. Its ordinary suffix (the reversed prefix through \(a\)) has a shifted weight at each of the two distinct clocks \(0,a\). If \(\mathbf d=0\), or if that suffix has two such distinct clocks, the [clock-local terminal trim](../dirk14-width-twenty-terminal-clock-local-annihilator-trim/README.md) deletes the original terminal stage with a causal rank-one correction that preserves every original elementary weight through order fourteen. Its profile-agreement premise was proved in §3. This contradicts the unrestricted real width-nineteen exclusion.

It remains to place the first weighted origin \(o\) **after** the first proper witness \(a\) and **before** the second proper weighted witness. There is no weighted row before \(a\). The true leading projected scalar errors on \(1,x\) are \(\mathbf h_0,\alpha\mathbf h_0\), with \(\mathbf h_0=-(b_s/q_s)\pi_r N\mathbf q\), from \(D_1=0,D_2\in M_2\) and clock locality of \(\mathbf q\). At \(a\) the input has no preceding weight and the two reads give \((a-\alpha)h_{0,a}=-a^2 v_a/2\). Thus \(a\ne\alpha\). Both local lines vanish at this proper clock, so \(a\) has exactly one raw weighted row: \(BF_6\subset U_r\) makes all weighted rows there have zero pure \(F_6\) profile, and the difference of any two would be a one-clock relation in \(M_7\) outside \(U_r\). The retained weight at \(a\) is its original weight. We use \(a,o\) also for these specific physical rows.

Every strictly interposed row has zero retained weight, since \(a\) is a singleton and \(o\) is the first weighted origin, and has zero head by the origin-prefix theorem. If such a row \(j\) is outside the support of \(\mathbf q\), it also has zero original weight. The remaining local line is supported only at \(0\), where its retained entries are a nonzero multiple of the retained ordinary weight block. Therefore it too is zero at \(j\), whether or not \(j\) is at \(0\). The true head of \(M_7\) can be lifted from the head of \(M_3/M_2\), since both have the same constant moving numerator modulo \(U_r\); it is zero at \(j\), as \(\pi_r\) changes only a multiple of \(\mathbf q\). Hence every vector in \(M_7\) is zero at \(j\), so \(\mathbf e_j\in E_6\). Its zero ordinary weight makes its scalar profile zero, by the exact real scalar Gram against \(1,\ldots,c^6\). Thus \(\mathbf e_j\in U_f\cap\ker\mu\subset F_3\). There is at most one such interposed row. In particular \(A\mathbf e_j\in F_4\), and \(BF_4\subset\mathbb R\mathbf q\); reading at the raw weighted row \(a\) gives
\[
                        N'_{j,a}=A_{a,j}=0,                    \tag{4}
\]
where \(A_{a,j}\) uses the corresponding forward physical indices.

There is also at most one interposed row in the support of \(\mathbf q\). If the support has two rows this is immediate because one is the removed terminal. If it has three, both local directions are at \(0\) and the entire raw origin block is on these three rows by §3. The two retained rows of that support therefore have opposite shifted weights, both nonzero because a weighted origin survives. Neither can be an unweighted interposed row. This exhausts every terminal clock, without a sign or positivity assumption on individual weights.

Finally the original physical source-block equalities at \(o\) with one preceding proper weighted label give \(((N')^\ell)_{o,a}=0\) for \(\ell=1,2,3\), since the \(a\)-source is a singleton. Thus the direct tap is zero. In the second power all terms involving that tap vanish, and the possible two-edge path through \(j\) vanishes by (4); the only other possible two-edge term, through the one \(\mathbf q\) peer, is zero as well. In the third power all terms with a repeated vertex contain one of these zero shorter path products. There can be only one strictly increasing three-edge path, since there are at most two interposed rows. Its product must therefore also be zero. These are products in \(\mathbb R\), so there is **no directed path** from \(a\) to \(o\) in the principal triangular coefficient graph.

Restrict to the physical reflected interval \([a,o]\). Its directed graph is acyclic, and putting \(o\) before \(a\) in a topological ordering is possible because no \(a\)-to-\(o\) path exists. Permute only this interval accordingly. Rows outside keep their relative positions to the whole interval, and all nonzero entries are still lower triangular in reflected order. Equivalently the corresponding forward permutation preserves lower triangularity of \(A\). Permutation preserves all elementary weights (it commutes with entrywise products), the original terminal row, and the actual vectors \(\widehat{\mathbf b},\mathbf d,\mathbf q\) up to that permutation. Row \(a\) was the only \(\mathbf d\)-live row in \([a,o]\) and none precedes that interval. Thus after reordering the true suffix through its first \(\mathbf d\)-live row contains shifted weights on both distinct numerical clocks \(0,a\). The same terminal trim applies and preserves full order fourteen. There is no need for the reordered tableau to satisfy a finer rank or chronology chart: the contradiction is with the unrestricted real width-nineteen theorem.

## Replay

The exact modes check \(\rho=1\) at all 126 ordered roles at three split primes, by the cubic relation and by the primitive determinant respectively. At each place the degree-seven Gauss polynomial has unit leading coefficient and seven distinct nonzero residue roots, none equal to one. Thus its original roots are integral and reduce bijectively; any real vanishing in one of these roles would reduce to a vanishing already excluded. The modes also verify signed short-interval controls by two paths. The proof supplies the global physical restriction; the controls do not assume sampled coefficients instead of the real argument.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

No Lean-native or unrestricted width-twenty theorem is claimed.
