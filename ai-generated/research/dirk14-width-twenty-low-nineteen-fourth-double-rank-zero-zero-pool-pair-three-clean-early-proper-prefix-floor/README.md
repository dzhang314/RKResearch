# An early proper exterior clean forces seven actual predecessor rows

**Exact scope.** Take a real ordinary width-twenty DIRK14 tableau in the actual rank tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), with \(\dim U=0,\ f_5=3\), hidden cubic, and the active zero-\(\xi\)-pool double. There are three ordinary weighted exterior cleans, the literal first clean is the weighted origin, and the two proper cleans \(a,t\) occur in that physical order. Suppose that \(a\) precedes the earlier pole raw \(i\). Then the actual diagonal at \(a\) is zero, and the strict physical prefix before \(a\) has at least seven rows. In particular at least four distinct nonzero off-pole \(R\) clocks precede \(a\); if exactly four do, there is an actual additional \(R\) origin there. This is independent of the clean parameter \(\Lambda\). For the surviving last-proper straddle \(a<i<t<j,\ \Lambda\ne0\), it is a prefix restriction, not a straddle exclusion. No assertion is made in the first-proper straddle \(i<a<j\), for an all-proper exterior allocation, or on the unrestricted stage bound.

## The physical grade-five mask

Use §§1–2 of the [three-clean chronology theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md). The original signed support \(R=\operatorname{supp}\xi\) has fourteen off-pole singletons and two physical pole raws at the common proper label \(\rho\), with indices \(i<j\). Its exterior consists of the three cleans and the sole nonfirst unweighted raw \(s\). The labels \(a,t,\rho\) are distinct and nonzero, and the non-Gauss contrast, after dividing out the literal factor \(x\), gives
\[
                 (x-\rho)(x-a)(x-t)P(x)\ \propto\
                 W(x)=H(x)-\Lambda L_7(x),\qquad
                 H=(L_6+L_7)/x .
\]
Here \(P\) has degree at most four. The genuine \(v\in F_4\) equals \(P(c)\) on off-pole \(R\), and vanishes at the cleans and both pole raws. The actual clean pure flag is \(F_7|_a=0\). The [common hidden-cubic flag, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds), together with the [active-pole census, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#1-protected-local-square-and-the-two-exact-raw-counts), pays original stage order \(C(2)\), the nonzero cubic \(g=Ac^2-c^3/3\in F_3\), and \(Z=K_0=\mathbb R e_s\). The cubic is zero on \(R\) by hypothesis and at the clean rows by \(F_3\subset F_7\), so \(e_s\in F_3\). Moreover \(s\) is the first nonzero actual clock: if \(d\) is that clock, \(C(2)\) gives diagonal \(d/2\) there since every strict predecessor clock is zero, hence \(g=d^3/6\ne0\) there. In particular \(s\) occurs strictly before \(a\).

There is no collision guard between \(a\) and off-pole \(R\) needed. To earn \(P(a)\ne0\), observe that \(W\) is nonzero of degree six or seven and orthogonal to \(\mathcal P_5\) for the positive weight \(x\) on \([0,1]\): this follows by testing \(xW=L_6+L_7-\Lambda xL_7\). If \(W\) had fewer than six sign-changing roots in \((0,1)\), multiplying by the product of their distinct linear factors would yield a nonzero one-sign integrand of the required test degree, impossible. Thus at least six roots have odd multiplicity. All six must be simple (an odd multiplicity \(\ge3\) would require degree at least eight), and the at most one remaining degree cannot give a repeated root. The actual root \(a\) of \(W\) is therefore simple, even if it is external; the displayed quotient gives \(P(a)\ne0\).

Use the actual grade-at-most-five input
\[
       f=C(P(c)-v)-[C(P(c)-v)]_s e_s.
\]
It has scalar model \(p=xP\): \(v\) is grade-four pure, its clock-multiply is grade-five pure, and the true removed coordinate is cleared in the original space using \(e_s\in F_3\). By the strict physical chronology before \(a\), the input is zero there: literal origin by its \(C\) factor, every off-pole \(R\) raw by the equality \(P(c)=v\) (including an actual extra origin or a raw at the numerical clock \(a\)), and \(s\) by clearance. No tap of the original \(A\) is ignored. Both pole raws and the other proper clean are physically later. At \(a\) itself, \(f_a=aP(a)\ne0\).

On true graded inputs \(C\) raises grade by one and multiplies the scalar model by \(x\); \(A\) raises grade by one and integrates the scalar model by \(Jp(x)=\int_0^x p\). These rules also send a pure input to a pure output. Thus
\[
                 Kf=(CA-AC-A^2)f\ \in F_7,
                 \qquad xJp-J(xp)-J^2p=0
\]
(the scalar equality follows by integrating \((x-y)p(y)\)). This uses \(A\) twice on the **cleared** input, so it includes all advances of the pure correction. At the actual first possible nonzero input coordinate \(a\), lower triangularity gives \(Af=0\) on its strict prefix and \((Af)_a=A_{aa}f_a\). The two \(C\)-terms at \(a\) agree, and \((A^2f)_a=A_{aa}^2 f_a\). Clean \(F_7|_a=0\) now gives \(0=-A_{aa}^2 f_a\), hence the actual diagonal is zero.

## Full order of the strict original prefix

Let \(I_a\) be the actual strict prefix of indices and use the tableau
\[
             \widehat A=A_{I_a,I_a}/a,\qquad
             \widehat b_k=A_{ak}/a\quad(k\in I_a).
\]
It retains the original row \(s\) as well as both zero-clock rows if present; the earlier clearance is not a stage deletion. The new matrix is lower triangular and normalization is legitimate for any real \(a\ne0\).

For every rooted tree \(\tau\) of size \(n\le7\), let \(\Phi_\tau\) denote its stage column, of grade \(n-1\), with scalar model \(x^{n-1}/\prod_\nu\gamma(\nu)\), where the product is over its root subtrees, and \(\gamma\) is the usual tree factorial. The original \(A\Phi_\tau\) has grade \(n\), scalar model \(x^n/\gamma(\tau)\), and a genuine pure error in \(F_n\subset F_7\). Its value at the clean row \(a\) is thus exactly \(a^n/\gamma(\tau)\). Since \(A_{aa}=0\) and \(A\) is lower triangular, that value uses only \(I_a\). Stage columns on that original strict prefix are unchanged by restriction, by induction on the tree recursion and lower triangularity. In the normalized tableau they are divided by \(a^{n-1}\), by the homogeneous stage recursion. Therefore \(\widehat b^{\mathsf T}\Phi_\tau(\widehat A)=1/\gamma(\tau)\) for **every** rooted tree through order seven. This is not just a quadrature or palm order assertion.

The native unrestricted lower bound [\(\mathrm{RKCert.dirkRingFloor\_le\_stages}\)](../../lean/RKCert/UniformDIRK.lean) at \(p=7\) gives \(|I_a|\ge7\); its assumptions are lower triangularity and full rooted order over a nontrivial commutative ring, with no required diagonal or individual weight. There are exactly \(k+2+\epsilon\) actual strict rows, where \(k\) counts the nonzero off-pole \(R\) clocks there, the extra two are the literal clean origin and \(s\), and \(\epsilon\in\{0,1\}\) counts the actual off-pole \(R\) origin there. Singleton raw counts, not ordinary weights, give this formula. Hence \(k\ge4\); \(k=4\) requires \(\epsilon=1\); without the extra origin \(k\ge5\). The old assumption \(\Lambda=0\) is not needed for any step of the proof.

The proof is source-only. The Lean input file is pinned with a repository-relative path in LEAN_INPUTS.sha256. No arithmetic selector or new Lean replay is used.
