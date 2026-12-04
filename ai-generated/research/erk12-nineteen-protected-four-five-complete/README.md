# All real protected four/five full-spread tableaux at width nineteen are excluded

**Theorem.** No real strictly explicit nineteen-stage tableau of ordinary order twelve has the flags
\[
 \mathbf b^\top A=\mathbf b^\top(I-C),\qquad
 (\mathbf b^\top A)_{18}\ne0,\qquad(f_5,f_6)=(5,7),\qquad
 F_6=F_5+CF_5,\qquad(\dim L_4,\dim L_5;r,q)=(4,5;4,5).
\]
This excludes **both** ordinary-weight regimes. The [invariant-advance exclusion](../erk12-nineteen-protected-four-head-invariant-advance/README.md) already treats \(w=Ad\in U\), where \(d=Ac-c^2/2\). Suppose \(w\notin U\). We verify the forward [early-prefix obstruction](../erk12-nineteen-protected-four-head-early-prefix-obstruction/README.md) on the actual coordinates, separately in the two regimes. There is no change to the unrestricted real ERK12 interval.

In both regimes \(K=0,\ F=QP\) with \(Q\) rooted at \(0,e,a\), where \(e\) is the earlier positive \(Q\)-root failure and \(a\) the later one. On the three remaining positive fixed roots \(P=0\). The canonical expressions \(F_5=\langle d,u_*\rangle+w\mathcal P_2(C)\), \(F_6=U+w\mathcal P_3(C)\), \(U=\langle d,u_*,Cu_*\rangle\), the true square \(w^2-P(c)w\in U\), and the true first-through-seventh-stage harmonic identities are the ones in the linked four-head forward inlet. The row \(h=2b^\top(I-C)A-b^\top(I-C)^2=sH(C)\) has \(H\) a nonzero multiple of \(X-a\) and satisfies \(h\operatorname{diag}(P(c)-w)=0\) on original coordinates. The later \(a\)-block has two nondirty raws with distinct amplitudes and nonzero \(u_*\), both strictly before its individually honest failure, plus that failure itself. The initial dirty block has \(d=d_2\ne0,\ c=\theta=c_2,\ w=0\); we will prove it contains only 2. At every clock the localized \(\langle1,U,w\rangle\) is the whole coordinate space, since \(K=0\). The [positive-honest timing theorem](../erk12-nineteen-protected-four-five-escaping-honest-nine/README.md) excludes \(j_0\le9\) for the actual honest at \(e\) in either regime.

## Neutral ordinary weights

Here \(BF_6=0\). The [neutral effective census](../erk12-nineteen-full-spread-neutral-head-census/README.md) and [four/five square and rank theorem](../erk12-nineteen-protected-four-head-neutral-square/README.md#3-original-neutral-fourfive-the-origin-and-firstness-restrictions) give exactly seven individually honest scored stages, one per fixed Lobatto node (including the physical origin and terminal), and exactly nine effective head labels. At each effective \(\xi\), \(s w^\xi\ne0\). One is \(a\); at each of the other eight \(H(\xi)\ne0\), so select a physical index with \(h_iw_i\ne0\). It has \(w_i=P(\xi)\ne0\) by the pointwise identity. These selections are nondirty, disjoint from the seven honest sites and the two \(a\)-raws, and avoid all \(P\)-roots. Do not yet assume that each is the only nonzero \(h\) on its numerical fibre or that its accessory vanishes.

Together the eight selected, seven honest, two later raws and dirty 2 account for eighteen sites. Among the seven honest nodes only the origin can occur strictly before \(j_0\): each is exactly its fixed constant failure, and the neutral four/five theorem explicitly proves that the first *positive* fixed failure is \(e\). Thus all counted predecessors of \(j_0\) vanish on the genuine grade-five column
\[
 z\coloneqq C(C-aI)(P(c)-w)-\frac{\theta(\theta-a)P(\theta)}{d_2}\,d.
\]
However \((Az)_{j_0}=\int_0^e x(x-a)P(x)\,dx\ne0\), in all twenty root orders. Therefore the last physical site is a spare \(k<j_0\) with \(A_{j_0k}\ne0\), nondirty, and with \(\sigma=c_k\ne0,a,\ w_k\ne P(\sigma)\). Here “last” means the remaining uncounted site, not physical stage 19. Thus \(h_k=0\), and there is no other dirty site; in particular \(h_2=0\) by \(hd=0\).

On any of the eight selected fibres the chosen representative now individually kills \(U\): \(hU^\xi=0\), and the only other possible indices on its clock are the spare or dirty 2 (zero \(h\)) and fixed honest stages (zero \(U\)); another selected, or an \(a\)-raw, cannot be there. This proves the original canonical-receiver claim, without assuming the second accessory clock is noneffective, and without discarding an effective clock numerically equal to an honest stage. All seven honest rows already kill \(U\). Its rank three now forces \(u_{*,k}\ne0\): otherwise all of \(U\) would be supported on the one dirty site and on a single line on the two \(a\)-raws (it is zero on their honest peer). Every remaining role before \(j_0\) is exactly the one in the forward obstruction. No fixed \(P\)-root honest stage occurs before \(e\).

## Nonneutral ordinary weights

Here \(BF_6\ne0\). Use the [fixed-root Cauchy identities](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row), [complementary theorem](../erk12-nineteen-protected-four-head-escaping-complementary/README.md), and [three-site later-fibre result](../erk12-nineteen-protected-four-five-escaping-origin-rank/README.md). The coupling \(Bw=sT(C)\) has \(0\ne T\in\mathcal P_2,\ T(a)=0\). Write \(G\) for the monic product of the shared roots of \(F,TQ\). Besides the three \(Q\)-roots it has at most one \(P\)-root \(\mu\), since \(a\) is already a zero of \(T\). With \(\delta=0,1\) accordingly, \(g=\deg G=3+\delta\) and the monic product \(B_N\) of the effective labels has degree \(N=15-g\). A shared \(P\)-root is not effective: its marker with \(Q(\mu)\ne0,\ F(\mu)=0\) puts \(w^\mu\in U^\mu\).

The signed pools of \(h\) have **exactly eleven external poles**, all away from \(a\). In fact the original Cauchy identity \(S(X)=\sum_\xi s1^\xi/(X-\xi)=\nu Q(X)/(G(X)B_N(X))\) gives
\[
       \sum_\xi\frac{h1^\xi}{X-\xi}=H(X)S(X).
\]
There is no polynomial part because \(s1=0\). The \(Q\) cancels its own fixed factors in \(G\); \(H\) cancels the single \(a\)-factor in \(B_N\), as \(a\) is a genuine effective site. No other cancellation occurs. The optional \(\mu\) is distinct from all effective sites and \(N+\delta-1=11\), so all eleven factors are simple with nonzero residues. This calculation concerns pooled \(h\) only, not ordinary nonzero scores.

Choose one nondirty nonzero \(h_i\) on each of these eleven clocks: scattered dirty entries could not by themselves supply any such pole since \(d\) is a fixed nonzero constant on its one-clock support and \(hd=0\). Every representative satisfies \(w_i=P(c_i)\) by the physical pointwise identity; this includes the optional \(\mu\) with \(w_i=0\). The origin, actual earlier honest \(e\), and terminal are distinct from all representatives because their amplitudes are zero at \(0,e,1\) where \(P\ne0\). Nor are representatives on \(a\). Eleven representatives, the three nondirty \(a\)-sites, the three honest sites \(0,e,1\), and dirty 2 thus again give eighteen distinct occupied slots.

All counted predecessors of \(j_0\) vanish on the same \(z\). The nonzero primitive forces the single spare with \(\sigma\ne0,a,\ w_k\ne P(\sigma)\), uniquely preceding \(j_0\). Thus dirty 2 is alone, \(h_2=h_k=0\). The three honest sites have \(h_i=0\) and \(h\) vanishes on the whole \(a\)-fibre. This leaves exactly the eleven external individual representatives. The localized \(hU^\xi=0\) proves \(U_i=0\) on each. The rank-three argument gives \(u_{*,k}\ne0\) exactly as in the neutral case.

If an external representative is at a \(P\)-root \(\mu\), it is individually honest since its amplitude is zero and its full \(U\)-read vanishes. It is precisely that fibre's constant failure: full local feature rank makes the other rows' restrictions to the pure features independent, by subtracting their constant sum times the honest row from a hypothetical relation. This failure must be *after* the one at \(e\). Indeed \(T(\mu)=T(a)=0\) leaves \(T(e)\ne0\) because \(\deg T\le2\) and \(e,a,\mu\) are distinct. An earlier positive failure at \(\mu\) before the \(Q\)-root \(e\) would then force \(K^e\ne0\) by the [later-root implication](../erk12-nineteen-protected-four-head-escaping-complementary/README.md#2-any-positive-later-fixed-q-root-needs-a-local-mismatch), impossible. This uses no assumption on the ordinary residue or its sign at \(\mu\).

## Applying the forward obstruction

In both cases there are now at most two \(a\)-raws and one external spare available in the tested prefix, with the local true square; each actual canonical read there is individual at a fresh clock outside \(\{a,\mu_1,\mu_2,\mu_3\}\), and positive honest \(e\) is at least 10. At \(j_0\) the true \(w=Ad=0\) gives \(A_{j_0,2}=0\). Applying \(A u_*\) shows a nonzero direct coefficient to at least one earlier \(a\)-raw, since \(A_{j_0k}u_{*,k}\ne0\). All forward hypotheses are therefore present on original stages. The [early-prefix theorem](../erk12-nineteen-protected-four-head-early-prefix-obstruction/README.md) excludes both regimes.

Together with [the independent neutral four/four exclusion](../erk12-nineteen-protected-four-four-neutral-complete/README.md) and the nonneutral four/four application in that same early-prefix theorem, this closes **both \(q=4,5\)** at \(r=4\) under the listed original protected full-spread flags. It does not cover other \(r,q\), other forward flags, or the unrestricted nineteen-stage problem. Written mathematical and exact-arithmetic proof; no Lean-native verification is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
