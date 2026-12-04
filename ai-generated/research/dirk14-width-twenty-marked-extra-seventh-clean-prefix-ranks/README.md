# Exact grade-five and grade-six clean-coordinate intersections in the marked two-clean chart

**Scope.** Use the [marked extra-seventh live non-C(2) width-20 chart](../dirk14-width-twenty-marked-extra-seventh-two-clean-mesh/README.md). It has thirteen actual singleton dirty clocks, four literal joint-zero ghost axes \(K\), two nonterminal weighted clean rows, and a true grade-five head \(w\) giving \(F_5=K+w\), \(F_6=K+w\mathcal P_1\), \(F_7=K+w\mathcal P_2+\mathbb R L_7(c)\). This note derives the exact true clean-coordinate intersections in grades four through seven, and upper bounds on the number of original dirty rows before the two clean rows. It does not exclude this chart or the overall real width.

The normalized representative used below preserves the original low data and full order. Let \(a,b\) be the two clean clocks in forward physical order, \(\mathcal H\) the literal coordinate space of the two clean rows together with the terminal, and \(S=K_6+(1/b_s-49)L_7\) their common reference polynomial. It has simple roots, degree six or seven, \(S(1)\ne0\). Set \(P(x)=S(x)/((x-a)(x-b))\), the actual \(w\)-profile on the thirteen dirty rows (scale \(w\) accordingly). It is nonzero at both clean clocks and at one. Take \(w=0\) on \(K\) within its true grade five. Write
\[
          Z\coloneqq P(c)-w-(P(c)-w)\big|_K ,
\]
where the last term is supported on the four literal axes and is genuine in \(F_5\). By the true pointwise \(q w=qP(c)\), \(Z\) is supported exactly on the three \(\mathcal H\) coordinates since \(w\) vanishes on the two clean rows and terminal.

## 1. Exact filtration on the actual clean and terminal coordinates

Throughout, use support on the physical positions, not just cancellation in their pools. For a grade-four ordinary vector supported in \(\mathcal H\), its pure part lies on \(K\) and its scalar polynomial of degree at most four vanishes on all thirteen distinct dirty clocks, hence is zero. Thus the vector itself is zero.

At grade five the dirty trace is \(H(c)+\alpha P(c)\), \(H\in\mathcal P_5\). If it vanishes at all thirteen dirty clocks, \(H+\alpha P=0\) identically. Then cancellation on the four literal ghost axes fixes their pure part, leaving exactly the line of \(Z\) in \(\mathcal H\). At grade six the dirty trace is similarly \(H(c)+P(c)R_1(c)\) for \(H\in\mathcal P_6,\ R_1\in\mathcal P_1\); hence \(H+PR_1=0\) and cancellation on \(K\) gives exactly the span of \(Z,CZ\). At grade seven the three true \(Z,CZ,C^2 Z\) are independent on the three actual distinct clocks \(a,b,1\), by ordinary Vandermonde and the nonzero values of \(Z\) at all three. In summary,
\[
     \mathcal H\cap E_4=0,\qquad
     \mathcal H\cap E_5=\mathbb R Z,\qquad
     \mathcal H\cap E_6=\operatorname{span}(Z,CZ),\qquad
     \mathcal H\subset E_7.
\]
Thus the grade-six proportional relation on clean restrictions is exact: there is no additional independent clean direction below grade seven.

## 2. The actual dirty prefix before the earlier clean has at most six rows

On the dirty rows, \(AZ\) equals the scalar \(JP\) plus the trace \(P R_1\) of a true \(F_6\) remainder, \(\deg R_1\le1\) and \(Jp(x)=\int_0^x p(t)dt\). The polynomial \(JP+PR_1\) is not identically zero: otherwise \(P\mid JP\), so all the distinct \(P\)-roots would be double roots of \(JP\), impossible as \(\deg JP=\deg P+1<2\deg P\). The polynomial has degree at most six. But by actual lower triangularity, \(AZ\) is zero at every dirty physical row before the earlier clean row at \(a\), since \(Z\) is supported only on the two clean rows and terminal. All those clocks are distinct. Hence at most six such dirty rows precede that cleaner (at most five if \(\deg S=6\)).

## 3. The actual dirty prefix before the later clean has at most seven rows

The input \((C-aI)Z\in E_6\) is supported only at the later clean row \(b\) and terminal. Its scalar profile is \((x-a)P=S/(x-b)\). On dirty rows its actual \(A\)-image has polynomial trace
\[
                    J[S/(x-b)] + P R_2+\alpha L_7
                        \quad (\deg R_2\le2),
\]
by the true \(F_7\) remainder. This polynomial has degree at most seven. If it vanished identically, evaluation at the four or five simple roots of \(P\) would force the same ratio \(J[S/(x-b)]/L_7\) at every such root. These are all distinct reference roots different from \(b\), and \(L_7\) is nonzero there by the true reference pencil guards.

For the finite nonzero pencil parameter, this is impossible by the [squarefree moving norm](../dirk14-width-twenty-marked-zero-pool-four-clean-exclusion/README.md): three pairwise coinciding ratios at distinct other reference roots already force multiple vanishing factors, regardless of whether those roots are actual physical rows of the candidate. The allowed \(b\) is not a discarded \(K_6,L_7\) or endpoint root. At the degree-six reference endpoint, the [fixed \(K_6\) ratio certificate](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md#2-on-the-extra-seventh-branch-there-cannot-be-three-clean-rows) rules out even two equal ratios. Thus this dirty polynomial trace is nonzero.

Actual causality makes it zero at every dirty physical row strictly before the later clean row at \(b\). Since their clocks are distinct, at most seven dirty physical rows precede \(b\). These are chronology restrictions earned from the full physical rank and the grade-six supported direction, not an assumption about sorting clocks by value or a new stage-floor claim.

## Replay

Both exact modes verify the Vandermonde intersection dimensions and the two polynomial degree/root bounds in exact arithmetic. The previously pinned moving norm and fixed triple product are used only to refute an identically zero dirty trace.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
