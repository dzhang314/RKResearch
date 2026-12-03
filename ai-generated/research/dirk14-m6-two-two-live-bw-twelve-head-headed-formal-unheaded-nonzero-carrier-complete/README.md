# Real DIRK14: no nonzero unheaded reverse clock with a headed formal proper label

**Scope.** Assume an original real ordinary lower triangular order-14 RK tableau of width 19 with full \(E_{11}\), actual \(M_6\) gain, \(k=z=2\), live numerical \(q,bw\), exactly twelve actual heads, escaping \(F_4\), unique proper formal \(a\) headed, and actual second reverse axis \(e\) at an **unheaded nonzero clock** \(\theta\). These original assumptions are inconsistent. This is an exact dispatch of that local placement, not the full original width-19 result.

## 1. Proper nonterminal unheaded clock

Here \(\theta\ne0,1\); also \(\theta\ne a\) because \(a\) is headed. Choose a genuine grade-four escape \(v=w+u\), \(u\in U_f\). On \(V|_a/U_f|_a\) multiplication by the actual \(v\) is real diagonalizable with two distinct eigenvalues by the original signed local-quotient proof used in the [zero-eigenvalue theorem](../dirk14-m6-two-two-live-bw-escaping-twelve-head-headed-formal-zero-eigen-exclusion/README.md). If one is zero that theorem applies directly. If both are nonzero, the [five-placement marked-pole proof](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral/README.md) applies to the original two causal banks, including every timing of the two physical \(a\) rows, every genuine unweighted carrier return and the constant denominator. Neither split assumes numerical clock order or that the actual pole is the carrier.

## 2. Nonliteral unit block of an unheaded terminal clock

It remains to exclude the original \(\theta=1\), without reducing a numeric-unit repeat to the literal terminal stage. Use the [genuine cube test](../dirk14-m6-two-two-live-bw-escaping-true-cube-unsaturated-transfer/README.md). Since \(\theta\ne0\), its regular-origin premise holds. It forces actual \(e(v^2)\ne0\) and a nonzero \(e\) component of \(bU_f\). Here the true local \(v\) is in \(U_f|_1\) because the entire numeric-1 block is unheaded. The [original terminal relation and live Gram](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md) give the **preterminal** block indicator \(J_1=1_{\{c=1\}}-e_s\in U_f\) (use \(G(1)=1\) and localize the genuine identity). It is nonzero: the local independent \(e\) is nonzero, yet it kills the actual terminal \(e_s\). All pure \(U_f,v,h\) and their pointwise products vanish on literal \(s\).

If \(U_f|_1\) has dimension one, its generator \(J_1\) is idempotent, so \(v^2|_1\) is local core, contrary to \(e(v^2)\ne0\). Otherwise both \(U_f\) dimensions are at 1, and the nonzero genuine cubic \(h=Ac^2-c^3/3\) is there. The true \(h^2\in F_6=U_f+w\mathcal P_2\) belongs to \(U_f\): its head coefficient vanishes at all twelve exterior heads. If \(h,J_1\) independent, their span is a product-closed local space because \(J_1\) is the identity on all its preterminal supported rows and \(h^2\) is in that span. That would again put \(v^2|_1\) in local core. Otherwise \(h\) is a nonzero multiple of \(J_1\). Its actual ordinary product \(bh\in M_3=\mathbb R d\) is supported at 1. The actual \(d\) clock is not 1: in inverse order the first true \(\beta_i(1-c_i)\ne0\) row has diagonal \((1-c_i)/2\) and \(d_i=\beta_i(1-c_i)^3/6\ne0\) by the actual \(D_2,D_3\); actual \(d\) is clock-local by the [original \(M_6\) rank](../dirk14-m6-original-low-core-exits/README.md). Thus \(bh=0\), and every raw preterminal weight on this block is zero. Finally \(U_f\) is supported on this same block and is zero at the literal last raw, hence \(bU_f=0\), contradicting its earned \(e\)-charge. All copies of clock 1 have been retained.

## 3. Frontier and replay

The parts not dispatched by this join are exact: **numeric-origin \(\theta=0\)** and **genuinely headed \(\theta\)**. In the same headed-\(a\) regime with \(\theta\ne a\), any surviving original case has two nonzero weighted quotient eigenvalues by the independent zero-eigenvalue theorem. The coincident headed \(\theta=a\) is excluded separately by the genuine cube test (its regular-origin premise holds because \(a\ne0\)). No such conclusion is transferred to an invariant fourth, another head count or another gain.

Both local stdlib modes check five exact direct input manifests; the three standalone mathematical and arithmetic leaves are independently runnable at their pinned paths. The numerical-unit argument above has no unverified finite census, compiler, or assumed small rank. For the actual attached arithmetic use the marked leaf's standard Arb and independent direct replay.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
