# The remaining full-eleven M5 and M6 double gains: actual reverse-core and refund dispatch

**Scope.** Consider an original ordinary real lower triangular twenty-stage Runge–Kutta tableau of order fourteen with the original rank sequence
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})
  \in\{(13,15,16,18,19,20),(13,15,17,18,19,20)\}.
\]
The former is the \(M_5\) double gain and the latter the \(M_6\) double gain. This theorem derives the exact lower reverse flags, excludes reverse invariant dimension at least three, and prices the missing reverse-core advance. No assumption of \(C(2)\), a forward literal origin, signs or repetitions of clocks, or an ordinarily invisible head is made.

## 1. Common original terminal and the single escaping reverse head

Use the [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) and the actual reverse one-exit argument in §§1–2 of the [adjacent M4 ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md). The true \(E_{11}\) is full, hence the two reflected defects \(D_1,D_2\) vanish on the original tableau. The actual terminal weight is nonzero by the width-nineteen theorem. Therefore \(c_s=1,\ Ae_s=0\), the terminal-zero part \(M_6^0=M_6=\operatorname{Ann}E_7\), and \(e_s\in E_7\setminus E_6\). The last two equalities use the same width-independent cubic obstruction and the positive \((1-x)\)-weighted scalar Gram, respectively. Grades are rooted order minus one.

In reverse physical chronology let \(v\) be the reversed ordinary weights, \(Y=\operatorname{diag}(1-c)\), \(N\) the reversed transpose, and \(Jp(y)=\int_0^yp(t)\,dt\). All \(M_j=\operatorname{Ann}E_{13-j}\) for \(3\le j\le6\) are terminal-zero. In particular
\[
\begin{array}{c|ccccc}
     &M_3&M_4&M_5&M_6&M_7^0\\\hline
 M_5\text{ double}&1&2&4&5&6\\
 M_6\text{ double}&1&2&3&5&6
\end{array}
\]
lists their true dimensions. The nonzero actual cubic \(d=D_3=N(Y^2v)-Y^3v/3\) spans \(M_3\). The true \(N,Y\) advances preserve these graded spaces and the endpoint zero. The true primitive discrepancy for \(\deg p\le6\) lies in \(M_{\deg p+1}^0\), and ordinary scalar summation is exact through degree thirteen.

The spaces \(M_6,M_7^0\) cannot be \(Y\)-invariant. For clarity, the common detector only uses the last dimensions five and six. If \(W\) is invariant and kills coordinate sum, project along it by clearing its earliest independent coordinate pivots in each clock block. The resulting triangular numerical operator \(T=\pi N E\), where \(E\) reinserts zero omitted coordinates, satisfies \(T\pi-\pi N=-\pi N(I-E\pi)\). It has exact scalar summation moments on \(\beta=\pi v\) because every removed local vector in \(W\) has sum zero. Choose the first three distinct nonzero \(\beta\)-live numerical labels \(a,b,t\); enough exist by the positive integral of a squared vanishing hull. On the family
\[
                            p=y(y-a)(y-b)(y-t)P,\qquad \deg P\le2 ,
\]
the numerical scalar input vanishes through all three actual debuts, while the three primitive values at \(a,b,t\) are independent: \(Jp\) vanishing at all three would have four distinct double roots in degree at most seven. For \(W=M_6\) the projected error range would have dimension one. For \(W=M_7^0\) impose the one cut that the omitted component belongs to \(M_6\); then the projected error is zero on a nonzero subfamily. Both are impossible. In particular \(YM_6\not\subset M_6\) and \(M_7^0=M_6+YM_6\).

Let \(U\) be the maximal \(Y\)-invariant subspace of \(M_6\), \(k=\dim U\). The real symmetric one-exit compression gives a genuine vector \(q\perp U\) and exact bands
\[
                  M_6=U+q\mathcal P_{4-k},\qquad
                  M_7^0=U+q\mathcal P_{5-k}.
\tag{1}
\]
Here \(q\mathcal P_j\) denotes coordinatewise products of \(q\) with polynomial evaluations on the actual reflected clocks, and \(\mathcal P_{-1}=0\). The outgoing three-detector argument along \(U\) yields \(6-k\ge3\), i.e. \(k\le3\), because \(U\subset M_6\) and its omitted advance belongs to \(M_7^0\). The noninvariance of \(M_7^0\) ensures at least \(7-k\) distinct numerical \(q\)-support labels. At each such clock its local restriction is orthogonal to the localized \(U\), so coefficient comparisons are valid separately at those labels. Successive genuine clock advances therefore give
\[
                         M_j\subset U+q\mathcal P_{j-2-k}
                                  \qquad(3\le j\le6).
\tag{2}
\]
All these facts refer to the original tableau. No lower ordinary \(E_8\) or \(E_9\) unit gain is assumed merely from their dimensions.

## 2. The three-dimensional reverse core is impossible in both placements

For the \(M_5\) double, \(k=3\) gives \(M_5=U+\mathbb Rq\) by (2) and dimension. Then \(NU\subset M_6=U+q\mathcal P_1\). The actual projected degree-five scalar and marked primitive bank is affine, the degree-six bank is quadratic, and the degree-five scalar commutator is quadratic. In detail
\[
 T(\beta p-gR)-\beta Jp\in g\mathcal P_{m-4},
 \qquad \deg p\le m,\ \deg R\le m-5,\ m=5,6,\quad g=\pi q;
\]
the omitted correction is in \(\pi M_6=g\mathcal P_1\). The commutator correction, using the exact expansion with \(I-E\pi\), lies in \(g\mathcal P_2\) because \(U\subset M_5\). These are exactly the width-independent signed bank of the [three reverse-core M5 exclusion](../dirk14-m5-reverse-three-core-exclusion/README.md), §§1–2. Its argument needs the displayed genuine ranks, lower triangularity, actual scalar moments and earlier numerical chronology, not the width-nineteen forward flags. All are paid here. Hence \(k=3\) is impossible for this placement.

For the \(M_6\) double, \(M_4\) is not invariant: projecting along invariant \(M_4\) would put all degree-four scalar primitive errors in its one-dimensional extension \(M_5/M_4\), contrary to the two independent primitive reads at the first two proper base-live debuts on \(y(y-a)(y-b)\mathcal P_1\). Thus \(M_5=M_4+YM_4\). If \(k=3\), (2) gives \(M_4\subset U\), so this equality forces \(M_5=U\). Project along \(U\). The true degree-four scalar primitive discrepancies are already in \(U\). The only projected correction is from \(NU\), and \(\dim((NU+U)/U)\le1\) because \(NM_4\subset M_5=U\) and \(\dim M_4=2\). The same two-detector argument is again impossible. This is the reverse-only portion of §1 of the [original M6 low-core exits](../dirk14-m6-original-low-core-exits/README.md), with exactly the same true reverse ranks and no use of the former lower forward dimensions.

Consequently \(0\le k\le2\) for either placement.

## 3. Exact remaining lower flags

The following deductions use only (1)–(2) and the actual clock advances. All relevant displayed polynomial spans are independent by the support comparison after (1).

* \(k=0\). The actual cubic is \(d=qL(Y)\), \(0\ne L\in\mathcal P_1\). Its support includes at least six distinct labels, so \(M_4=d\mathcal P_1\) by dimension. In the \(M_5\)-double case \(M_5=q\mathcal P_3\). In the \(M_6\)-double case \(M_5=d\mathcal P_2\).
* \(k=1,\ d\notin U\). The actual cubic is \(d=u+\alpha q,\ u\in U,\ \alpha\ne0\). Thus \(M_4=d\mathcal P_1\) and \(M_4\cap U=0\). The \(M_5\)-double case gives \(M_5=U+q\mathcal P_2\). The \(M_6\)-double case gives \(M_5=d\mathcal P_2\), with \(M_5\cap U=0\).
* \(k=1,\ d\in U\). Now \(M_3=U\); its line is genuinely clock-local. Some \(0\ne L\in\mathcal P_1\) gives \(M_4=U+\mathbb R(qL)\). At the \(M_5\) double \(M_5=U+q\mathcal P_2\), while at the \(M_6\) double \(M_5=U+(qL)\mathcal P_1\). Both contain the whole actual core.
* \(k=2\). Here \(M_3\subset U\) and \(M_4\subset U+\mathbb R q\). In the \(M_5\)-double case \(M_5=U+q\mathcal P_1\). If \(M_4\ne U\), then \(M_4\cap U=M_3\), and \(YM_3\subset M_4\cap U\) makes \(d\) genuinely clock-local. After choosing \(r=q+u,\ u\in U\), \(M_4=\mathbb R d+\mathbb Rr\). In the \(M_6\)-double case the already-proved noninvariance of \(M_4\) forces precisely \(M_4\ne U\), and \(M_5=M_4+YM_4=\mathbb R d+r\mathcal P_1\); hence \(M_5\cap U=M_3\). The second core direction is **not** refunded at the fifth grade in that placement.

These statements distinguish an actual invariant core from its appearance in a lower graded space. For instance, in the \(M_5\)-double \(k=2,M_4=U\) case the core is fully refunded at grade four, but \(q\) need not belong to grade four; in fact \(q\notin M_4\). The affine marked law \(Tg\in g\mathcal P_1\) from the adjacent M4-double proof is not earned by this rank equality.

## 4. A necessary low scalar correction for the full M4 refund

In the remaining \(M_5\)-double \(k=2,M_4=U\) case, project causally along \(U\) as before. Since \(NM_3\subset M_4=U\), the rank of the omitted advance on \(U\) modulo \(U\) is at most one. Hence for a fixed affine \(L_*\) and linear functional \(\lambda\) on \(\mathcal P_3\),
\[
                T(\beta p)-\beta Jp=g L_*(C)\lambda(p)
                              \qquad (\deg p\le3),
\tag{3}
\]
where the clock in the projected reversed chronology is denoted by \(C\) on the right. The correction has this form because the true discrepancies through grade four are in \(U\), and the omitted advance is in \(M_5/U=g\mathcal P_1\). It cannot be identically zero: the earliest physical retained nonzero scalar-base clock would give the two incompatible diagonals from the exact \(p=y,y^2\) laws. That clock exists by the first scalar moment.

If the genuine cubic \(d\) is clock-local, choose a complementary line to its span in \(U\) which is likewise clock-local, at clock \(\sigma\), allowing the same clock as \(d\). This is possible because \(U\) splits over clocks, has dimension two, and the actual line \(\mathbb R d\) is its first local summand. The omitted component for scalar \(p\) is the omitted component for the constant multiplied by \(p\) at the corresponding local clocks. Since the \(d\)-line has no escaping advance, (3) then has \(\lambda(p)\) proportional to evaluation \(p(\sigma)\), with nonzero coefficient absorbable into \(L_*\). The first nonzero scalar-base clock \(a\) consequently satisfies \(a=2\sigma\) and \(\sigma\ne0\): apply the exact scalar laws on \(y(y-\sigma)\) and \(y^2(y-\sigma)\) at this first-current row. Their earlier inputs are zero even if earlier physical head-only rows are present. The common diagonal gives the equations
\[
 \delta a(a-\sigma)=a^3/3-\sigma a^2/2,\qquad
 \delta a^2(a-\sigma)=a^4/4-\sigma a^3/3 .
\]
Subtracting \(a\) times the former from the latter proves \(a^3(a-2\sigma)=0\). Since \(a\ne0\), the conclusion is earned, and \(\delta=a/6\) follows by substitution. No additional assumption of a local \(d\) is made for the general dispatch in §3; a nonlocal \(d\) in the full-refund case need not have this one-clock correction.

## Replay

The direct pins provide the original width20 terminal and adjacent reverse one-exit arguments, and the two reverse-only width-independent mathematical exclusions. This is a structural reduction and the exact elimination of \(k\ge3\), not closure of either remaining width20 rank tuple or a new whole-tableau Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
