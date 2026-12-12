# In the genuinely coupled case a nonzero terminal marker must be proportional to the clock

**Theorem.** Retain the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1\ne0\). Then \(N_1=\nu X\) with \(\nu\ne0\); neither a constant nonzero \(N_1\) nor an affine \(N_1\) with nonzero intercept is possible. All 16 physical stages \(3,\ldots,18\) are active for \(h\), and their multiset of numerical clocks is the exact denominator of the first nonzero Hankel determinant defined below. Each active clock has at most two active physical peers. The surviving origin-root case is not excluded here. Unrestricted real ERK12 remains **19–20**. Written characteristic-zero proof with symbolic replay, not native Lean.

## 1. A nonzero pair determinant in the original tableau

Use \(p=P_1,\ R=R_3,\ M=M_3,\ N=N_1,\ \eta=\lambda/\mu\), and let \(a=c_4=c_5\). The [first-pair-root theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-first-pair-root-exit/README.md) already excludes \(N(a)=0\). The [actual core identities](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) include \(d=d_2e_2\), the true grades, \(Bv=hp(c)\), \(v^2=vR(c)+\eta p(c)w\), \(h\odot(v-R(c))=\eta Bw\), and \(F(c)-e_{19}=\alpha d+vM(c)+wN(c)\). Literal2 and terminal19 are \(h\)-silent.

Stages 4 and 5 are active. If \(p(a)\ne0\), both distinct \(v\)-values are nonzero (use \(w_5\ne0\) in the square), and the ordinary product forces both \(h\)-reads nonzero since simultaneous vanishing is forbidden there. If \(p(a)=0\), the square gives \(R(a)=v_4\ne0,\ v_5=0\). Then \(b_4=0\) so \(h_4\ne0\); at 5, \(h_5(-R(a))=\eta b_5 w_5\) makes both weights nonzero. At \(a\), \(N(a)\ne0\) makes the marker give \(w\) as an affine function of \(v\) on the active non-dirty peers. The pointwise quadratic obtained from the square then permits at most two \(v\)-values, and the true local \(E_6\) rank forbids identical \(v,w\) features. Thus these are the only two active peers at \(a\). Also \(F(a)\ne0\): for \(p(a)\ne0\) both distinct heads are nonzero roots of the quadratic, so its constant coefficient cannot vanish; when \(p(a)=0\) the fifth actual marker gives \(F(a)=N(a)w_5\ne0\).

Let \(H_j=\sum_i h_iv_i^j/(X-c_i)\), \(H=H_0\), and \(L=\eta pM-NR\). Since the genuine grades of \(h,v,w\) are \(2,3,5\), the scalar moments give decay orders \(11,8,5,2\) respectively for \(H_0,H_1,H_2,H_3\), and order \(6\) for \(H_w=\sum_i h_iw_i/(X-c_i)\). Matching the original pointwise residues and using these decays gives
\[
 NH_2+LH_1=\eta pF H,\qquad NH_3+LH_2=\eta pF H_1,\qquad
 \eta p H_w=H_2-RH_1 .                                    \tag{1}
\]
For the two marker recurrences, multiplier degrees \(1,4,7\) make even the second difference decay by \(X^{-1}\); none is divided by a physical stage value. The third identity follows directly from the pure square and its vanishing polynomial part.

Set \(\Delta=H H_2-H_1^2\). Its double-pole coefficient at \(a\) is \(h_4h_5(v_4-v_5)^2\ne0\). Thus \(\Delta\ne0\) without assuming a global monic scalar fit.

## 2. Exact common denominator from the physical pole budgets

A singleton active fibre contributes at most a simple pole to \(\Delta\), because its double-pole term cancels. At any multistage active fibre the pole order is at most two, so each physical active site can contribute at most one denominator degree. Since \(\Delta=O(X^{-16})\), the denominator degree must be at least sixteen.

If \(h_1=0\), there are at most sixteen eligible physical active sites. Hence equality holds: all \(3,\ldots,18\) are active, each fibre contains at most two active physical sites, and each allowable pole order is realized.

If \(h_1\ne0\), the original first coordinate gives \(p(0)=R(0)=0\); the actual square forces \(v=0\) on *every* numerical origin. Thus \(H_1,H_2,H_3\) are analytic at zero. If origin is an active singleton, \(H_w\) is also analytic there because \(w_1=0\), so the third identity of (1) gives \(H_2(0)=0\). Then \(\Delta\) has no origin pole. With two or more active origins, \(\Delta\) still has at most a simple origin pole because \(H_1,H_2\) are analytic. In either case origin spends at least one physical site beyond its pole order. There are at most seventeen eligible active sites; decay again forces equality. Every eligible site is active, there are at most two active origins, and no other clock has a triple. When there are two active origins the pole there is simple; when there is one it is absent. This removes exactly the contribution of literal1 from the physical denominator.

Consequently in both cases, with no assertion of distinctness of numerical labels,
\[
 T(X)=\prod_{i=3}^{18}(X-c_i),\qquad \Delta=\delta/T,\qquad \delta\ne0.      \tag{2}
\]
The denominator has degree sixteen, and the infinity decay forces a constant numerator.

Consider the two companion determinants \(\Gamma=H H_3-H_1H_2\) and \(\Xi=H_1H_3-H_2^2\). Their double-pole terms at an original singleton also cancel, and they have at most double poles at other nonorigin clocks. In the active singleton-origin case \(H_3(0)=0\): if \(N(0)\ne0\) use the second recurrence of (1) at zero with \(L(0)=0\). If \(N(0)=0\), write \(N=\nu X\), \(p=\kappa X\); the exact \(L=X(\eta\kappa M-\nu R)\) allows cancellation of \(X\) in that recurrence. Evaluating gives \(\nu H_3(0)+(L/X)(0)H_2(0)=\eta\kappa F(0)H_1(0)=0\). In either case \(\Gamma\) loses the origin pole (while \(\Xi\) is already analytic since its indices are positive). A double origin contributes at most a simple pole to \(\Gamma\) and none to \(\Xi\). Thus their denominators both divide \(T\). The exact decays \(O(X^{-13})\) and \(O(X^{-10})\), respectively, yield
\[
          \Gamma=\theta/T,\quad \deg\theta\le3,\qquad
          \Xi=\zeta/T,\quad \deg\zeta\le6 .
\]
Eliminating the highest moment from the two genuine recurrences gives
\[
       L\Delta=-N\Gamma,\qquad N\Xi=-\eta pF\Delta,\qquad
       \delta L=-N\theta,\quad N\zeta=-\eta pF\delta.           \tag{3}
\]
In particular **\(N\mid pM\) and \(N\mid pF\)** as polynomial divisibilities, not merely pointwise relations on active clocks.

## 3. Both nonradial affine shapes are impossible

If \(h_1=0\), the exact origin axis and [clock preimage rule](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#2-local-rank-and-the-two-possible-genuine-quadratic-flags) force \(X\mid M,N\) as in the first-pair-root theorem: \(D_5(c)+e_1-e_{19}\) is pure in \(F_6\), its \(C\)-mark is pure in \(F_6\), and its resulting \(F_5\) expansion gives the factors by directness of the \(F_6\) basis.

* **Nonzero constant \(N\).** The literal origin must be active, so \(p\) is a nonzero multiple of \(X\). Then the last identity of (3) has degree at most six on the left and exactly seven on the right, impossible.
* **Affine \(N\) with nonzero root \(r\).** Again the literal origin is active, so \(p(r)\ne0\). By (3), \(M(r)=F(r)=0\). In particular \(r\ne1\) since \(F(1)=1\). Let the bars denote the exact quotients of \(M,N,F\) by \(X-r\). At an active \(r\)-fibre use the two residues of (1) *after* canceling \(X-r\). They say that the pooled value and \(v\)-weighted value of \(\overline N v^2+(\eta p\overline M-\overline N R)v-\eta p\overline F\) vanish. If there is one active peer the first condition suffices. With two active peers their distinct \(v\)-values follow from the exact double pole of (2), so the two residues separately give the canceled quadratic at each; if there is no active peer no local condition is needed. Since \(p(r)\ne0\), the true square turns it into the pointwise canceled marker. All other active sites already obey that marker by direct cancellation.

In the latter case only literal2 and terminal19 remain to be calibrated, because literal1 was active and all the other original physical entries have been counted. The global numerical identity is
\[
 \overline F(c)-\frac{e_{19}}{1-r}
       =\frac{\overline F(c_2)}{d_2}d+v\,\overline M(c)+w\,\overline N .
\]
This also holds if \(r=c_2\); the \(d\)-term is set by the read, not obtained by dividing by \(c_2-r\). The terminal denominator \(1-r\) was separately earned. The right side is pure of grade at most five, and the scalar polynomial \(\overline F\) has degree five. This would put \(e_{19}\) in \(E_5\), contrary to its [actual degree-six scalar model](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md). Therefore \(N=\nu X\) is the only surviving nonzero shape.

For that surviving shape, (1) already gives genuine reduced recurrences \(H_2=S H_1+U H,\ H_3=S H_2+U H_1\) with \(S=-L/N\) of degree at most three and \(U=\eta pD_5/\nu\) of degree at most six. No further exclusion is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
