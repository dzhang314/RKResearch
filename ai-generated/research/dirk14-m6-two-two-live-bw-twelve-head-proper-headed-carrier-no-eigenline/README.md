# Real DIRK14: neither actual proper headed carrier axis is a compensated eigenline

**Scope.** Original real ordinary lower triangular RK of order 14 and width 19, full \(E_{11}\), actual \(M_6\) gain, \((k,z)=(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, headed unique proper formal clean \(a\), and genuinely headed proper second reverse clock \(\theta\ne0,1,a\). In either original compensated linear bank, its localized true extra axis \(U\) satisfies \(TU\notin\mathbb R U\). This does not construct or delete any physical RK stage.

## 1. The actual failing eigenline and the true linear test model

Use the [original compensated banks](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-early-headed-carrier/README.md), with lower triangular \(T\), actual scalar inputs \(\beta\), principal profile \(R\), and extra true \(U\) supported at the oriented \(\theta\). Write \(Z\) for the diagonal of oriented numerical clocks, which are \(c\) forward and \(1-c\) inverse. The [charged actual core](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-gap-mask/README.md) lets us take \(U=\pi K_\theta\) forward and \(U=\pi(bK_\theta)\) inverse, with \(K_\theta=(f(\theta)+g(\theta)v)|_\theta\). With \(\kappa=1\) forward and the nonzero constant \(\pi(bv)=\kappa R\) inverse, the actual relation on that clock is
\[
                  U=f(\theta)\beta+\kappa g(\theta) R .
                  \tag{1}
\]
Both \(U\) are nonzero (their original charge is not removed with \(h\) or \(d\)), and \(f(\theta)\ne0\). For other genuine regular weighted rows, the already paid law is \(R/\beta=-f(c)/(\kappa g(c))\) in original clocks, including signed pooled \(d\)-pair rows when present. The only off-carrier exception among actual early nonzero weighted detections is the distinct label \(a\), with both its genuine physical amplitudes nonzero.

The [true grade-seven bank](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md) gives the exact errors
\[
T(\beta p)-\beta Ip\ \in\ R\mathcal P_0,\ R\mathcal P_1,\
   R\mathcal P_2+\mathbb R U,\ R\mathcal P_3+\mathbb R U
                    \quad(\deg p=3,4,5,6),
\]
the same first two low caps and advances as in the third-contact proof, and
\[
                   T(R\mathcal P_2+\mathbb R U)
                                  \subset R\mathcal P_3+\mathbb R U .
                   \tag{2}
\]
In particular the actual grade of \(TU\) in each bank is covered by (2) even when \(f_5=3\) and the carrier later carries both signed directions. No same-clock column has been newly called pure without a band.

Suppose \(TU\in\mathbb R U\). As a **linear test model only**, let \(p\) be the first nonzero actual coordinate of \(U\) in the current compensated order. Subtract \((z_p/U_p)U\) from each tested column \(z\), then drop its zero \(p\) coordinate, giving \(\Pi\); let \(E'\) be zero insertion. These maps commute with powers of the oriented scalar diagonal since \(U\) is supported at just that clock. The subtraction uses only the earliest \(U\) row and cannot reach back into an earlier row, so \(T'=\Pi T E'\) is lower triangular in the literally retained order. Since \(E'\Pi=1-(U/U_p)e_p^\mathsf{T}\), \(TU\in\mathbb R U\) gives the exact intertwining \(T'\Pi=\Pi T\). Thus with \(\beta'=\Pi\beta,\ R'=\Pi R\), *all* just-displayed primitive errors and advances descend to the same caps with \(U\) removed. This is not a quotient claim about componentwise products, rooted-tree stage weights, or an 18-stage tableau.

At every retained live \(\theta\) row, (1) now gives \(R'/\beta'=-f(\theta)/(\kappa g(\theta))\), with \(g(\theta)\ne0\) **earned** if \(\beta'\ne0\); when \(g(\theta)=0\), all those scalar weights are zero. Off \(\theta\), both columns are unchanged. In particular the true at least nine common-live proper off-carrier labels used in the gap theorem still supply the required nonzero head detections. The first five in this descended ordered model have nonzero ratios: if any is \(\theta\) this follows from (1) and \(f(\theta)\ne0\), while the unchanged original weighted reads off \(\theta\) have this property by the original proof (including the true two nonzero eigenvalues at \(a\)). The literal opposing terminal/first-origin row is still last in its respective order and cannot enter the first five. At most one of the distinct labels is the fixed formal mark \(a\). Thus the hypotheses of the **scalar calculation** in the [actual fifth exterior reads](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md) are reproduced: the commutators for the third through fifth are now pure and force their respective literal diagonals zero; the four-head ratios and fifth reciprocal/undivided equalities follow. The [exact scalar interval exclusion](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-exclusion/README.md) applies to these equations, including its constant-denominator exclusions and all five marked placements. If a retained detection has the original \(\theta\) label, it is just a **regular** ratio for this evaluation, not an extra mark. This contradiction proves that \(TU\notin\mathbb R U\).


## 2. Replay

Both standard-library modes verify the canonical inputs and independently check the causal linear compensation identities on signed repeated-clock controls. The written proof gives exact general intertwining, inherits every scalar primitive error through degree six, and then applies the already certified scalar fifth equations. No unknown real coefficient is approximated or reduced and no native Lean claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
