# The terminal-one duplicate folds into a late clock-one recipient

## Exact conclusion

Use the normalized real width-twenty DIRK14 eight-clock rank-two chart. Write \(j_1<j_2=N\) for the two extra raws; \(N\) is the actual terminal and \(b_N\ne0\). Assume \(c_N=1\).

* In \(\lambda=0\), let \(r\) be the last proper zero-\(u\) group debut, with \(\tau=c_r\). The placement \(j_1<r\) and \(\tau=1\) is impossible.
* In \(\lambda\ne0\), the same holds when \(r\) is the last active proper group debut: if \(j_1<r\) and \(\tau=1\), the tableau folds. Both groups at each proper clock have nonzero ordinary pool in this branch.

Thus in these specific late-event placements the clock at the final ordinary proper group must differ from the terminal clock one. The conclusion is not asserted when \(\tau\ne1\), when \(r<j_1\), or when \(c_N\ne1\). The result uses only exact physical chronology in this chart, not scalar-grid arithmetic.

## 1. Criterion for repair at an earlier physical row

Let \(i<N\) be the earliest raw of the terminal group, and \(d_N=e_N-e_i\). Use the same-clock fold construction with \(P\) deleting \(N\), \(S\) inserting at \(N\) a copy of retained raw \(i\), and \(q=S^\top A^\top d_N\). A recipient \(r\) may be earlier than \(N\), and may even equal \(i\): the exact conditions are \(c_r=c_N\), \(\bar b_r=(S^\top b)_r\ne0\), and \(q\) supported on retained physical rows through \(r\). Set
\[
 \bar b\coloneqq S^\top b,\qquad
 \bar A\coloneqq PAS+\frac{b_N}{\bar b_r}\,e'_r q^\top. \tag{1}
\]
Causality of \(q\) makes the implementing tableau lower triangular; the added row respects the original clocks since \(q^\top\mathbf1=0\). The input identity \(q^\top Px=0\) for genuine \(x\in E_9\) uses the terminal pair's equality through \(E_{10}\), independently of where the recipient occurs.

More specifically, every formula in the same-clock fold through grade eleven, including all \(C^m\)-weighted grade-eleven output matches, uses the actual \(\bar b_r\) in (1). The two identities for the repaired \(D_1,D_2\) also hold: \(\bar A^\top\bar b-Y'\bar b=0\) and \(\bar D_2=S^\top D_2\), since the corrections are \(b_N q\) and \(b_N(1-c_r)q\), respectively. Here terminal clock one gives the true *original* \(D_2=0\) by the terminal chronology theorem, so \(\bar D_2=0\) as well, even when \(r=i\). Consequently the grade-twelve ordinary/clock-weighted and grade-thirteen ordinary matches in the same-clock fold follow without any division except \(\bar b_r\ne0\). In particular its \(11+1\), \(12+1\), and \(11+2\) or \(11+1+1\) rooted products use exactly the same common clock and original \(C(2)\) identities. A valid recipient gives a genuine width-nineteen order-fourteen tableau, forbidden by the exact audit.

## 2. The recipient and its causal support at the last proper group

Assume the late event \(\tau=1\) in the statement. Since its group had not debuted by \(j_1\), the real nonzero-slope polynomial \(P_1\) of that earlier extra has the exact root \(1\). Thus every active group at every clock other than 1, including both origin groups, debuted by \(j_1\). After \(j_1\), no physical raw can be a repeat except \(N\). Write
\[
 A^\top d_N=\ell_1d_1+\ell_2d_N+\xi P_2(C)
\]
using the exact low reverse flag \(A^\top L\subset M_4=L+\xi\mathcal P_1(C)\). The true original \(D_1=0\), terminal \(c_N=1\), and \(b_N\ne0\) imply \(a_{NN}=0\) by the actual last column. The \(N\)-coordinate of \(A^\top d_N\) is therefore zero (row \(i\) is earlier). Since the extra coordinates have unit coefficient in their own differences, this also gives
\[
 \ell_2=-\xi_N P_2(1). \tag{2}
\]
In particular the terminal deletion does not transfer a nonzero last-column component into \(q\).

If \(\lambda\ne0\), by hypothesis \(r\) is the last active proper group debut. Thus after \(r\) and before \(N\) there can only be inactive raws: all active groups at other clocks have appeared by \(j_1\), the origin has already appeared, and no other raw can be a duplicate. Any such inactive raw is invisible to \(\xi\). It is also invisible to \(d_1\), whose support ends by \(j_1\). It could only contribute to \(\ell_2d_N\) if it is the earlier terminal representative \(i\); in that event the terminal group itself is inactive, \(\xi_N=0\), so (2) kills the component. If \(i\le r\) its component was already causal. This proves support through \(r\).

For \(\lambda=0\), there is one additional possibility: the live nonzero-\(u\) proper peer group \(G\) of clock 1 may debut *after* \(r\), since \(r\) was the last proper **zero-\(u\)** debut. If it does, evaluate the true \(D_1=0\) on \(\mathbf1_G\). The right-hand side \(b^\top Y\mathbf1_G\) is zero at clock 1. To compute \(b^\top A\mathbf1_G\), first copy from each group's earliest physical raw, as a diagnostic vector only. The copied contribution is zero: groups earlier than the debut of \(G\) have no tap into it, and every group debuting at or after \(G\) has zero ordinary pool. Indeed, every proper zero-\(u\) group debuted by \(r\); the ordinary-bearing origin was first; all live and inactive groups have zero ordinary pool. The earlier extra \(j_1<r\) also has no tap into \(G\). The sole remaining term, from the actual terminal extra, is \(b_N d_N^\top A\mathbf1_G=b_N\Xi_G P_2(1)\), since each \(d_i\) kills a class indicator and the signed pool \(\Xi_G\ne0\). This remains correct if \(G\) is the terminal's own group: its earliest-copy term is multiplied by its zero ordinary pool, not by an individual raw weight. It follows that \(P_2(1)=0\). Thus the late active peer coordinate vanishes in \(A^\top d_N\), and (2) kills its entire \(d_N\) part. If the live peer instead debuted no later than \(r\), there is no later active coordinate before \(N\); only the earlier representative \(i>r\) of a terminal inactive group could have a late \(d_N\) entry, and (2) kills this because \(\xi_N=0\). Again if \(i\le r\), its component is causal already. Thus \(A^\top d_N\), and hence \(q\) after deleting the zero last coordinate, are supported through \(r\) in every stated case.

Finally \(r\) itself cannot be an extra. Since \(j_1<r\), its group is either a singleton (when \(i\ne r\)) or contains exactly \(r,N\) (when \(i=r\)). In the singleton case the folded weight at \(r\) is \(b_r\), its nonzero ordinary pool. In the second case it is \(b_r+b_N\), again exactly that group's ordinary pool. It is \(B_1\ne0\) in \(\lambda=0\), and the relevant individual nonzero group pool at clock 1 in \(\lambda\ne0\). This pays the actual denominator in (1). The genuine fold now gives the contradiction.

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-same-clock-surplus-actual-fold	73cbc6ebe4c8f0d02be84b3001bfb8a9d78968448480274f8207ed8399239955
dirk14-width-twenty-low-nineteen-ranktwo-surplus-slopes-and-terminal-chronology	5016a509e6fa75b2afb12a1e213aaa813a9c4050c495d42e9a28038f793fe71d
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-nineteen-original-complete-audit	43323ed1cf99d86771d62780df39e71ddb2169d1225ed95905495074c63124ff

This source proof entails no arithmetic or Lean run. It does not change the unrestricted real DIRK14 interval 20–21.
