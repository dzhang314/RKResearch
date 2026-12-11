# The near-full lower marker has no affine square root away from both hosts

**Theorem.** In the real strict width-nineteen, aligned full-spread \((5,7)\), single-clock two-escape core, take \(\lambda=0,\alpha\mu\ne0,h_1=0\). Suppose the lower endpoint marker \(m=a_0d+vM_2(c)\) has two distinct shared roots \(p,q\) of \(D_5\), with \(p=c_4=c_5\). Then the square \(v^2=vR_3(c)+wQ_1(c)\) cannot have a genuinely affine \(Q_1\) whose root \(\tau\) is different from \(p,q\). The [divisible case](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-incomplete-image-divisible-square-complete/README.md) is already excluded; this theorem treats the nondivisible case. In particular it includes an occupied \(\tau\) at a complementary fixed root, even when \(a=\tau\) is the \(h\)-clock. It does not claim exclusion when \(Q_1=0\), when its root is a host, or for the unrestricted interval (real ERK12 **19–20**). Written original-coordinate proof, exact check and prior harmonic certificate, not native Lean.

## 1. Divide the ordinary fifth-head pool with its actual exceptional atom

Put \(P=D_5/M_2\), \(Q_1(X)=k(X-\tau)\), and decompose
\[
 P-R_3=Q_1 S_2+\rho,\qquad \rho=P(\tau)-R_3(\tau)\ne0.
\]
Here \(k\ne0\) and \(S_2\) has degree at most two. The genuine pure grade-five column \(u=w-vS_2(c)\) satisfies
\[
                       Q_1(c)\odot u=v\odot(v-P(c)+\rho).
 \tag{1}
\]
Away from the two hosts and literal stages \(1,2,19\), the lower marker gives \(v_i=P(c_i)\). At a nondirty nonliteral peer at \(\tau\), (1) therefore forces \(v_i=P(\tau)=0\). The three literal exceptions also have \(v_i=u_i=0\). In all cases the pooled \(g\)-read \(\gamma_\tau\) is zero by \(Bv=\beta h+\alpha g\) and the zero pooled \(h\)-read. If \(P(\tau)\ne0\), only the literal exceptions can occur at \(\tau\), so the pooled \(Bu\)-read there is also zero.

Let \(\gamma\) denote the numerical \(g\)-measure. Define a finite signed measure \(G\) by
\[
 G_y=\gamma_y/Q_1(y)\ (y\ne\tau),\qquad
 G_\tau=(Bu)_\tau/(\alpha\rho),
\]
where \((Bu)_y\) denotes the actual numerical pool. On either host \(\xi=p,q\), let \(Z_i=v_i-P(\xi)\) and \(K_\xi=\sum_{c_i=\xi}b_i v_i^2 Z_i^2\). As in the [constant-square theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-incomplete-image-constant-square-complete/README.md), paid powers through three, with and without a clock mark, give
\[
                  \sum_{c_i=\xi}b_i Z_i^j=\omega_\xi(-P(\xi))^j
                         \quad(j=1,2,3).                        \tag{2}
\]
The endpoints have their fixed weights and \(P\) vanishes on every other fixed interior node. In particular \(\sum_\xi b_i v_i Z_i=0\) at either host.

Pooling (1) now gives \(Bu=\alpha\rho G\) as measures, including at the hosts by (2). Also \(Q_1G=\gamma\). The pure grade-five output \(Bu\) gives the first seven zero moments of \(G\); \(Q_1G=\gamma\) and the paid \(\gamma\)-moments through degree eight give the recurrence \(G_{j+1}=\tau G_j\) for \(j=0,\ldots,8\). Thus \(G\) has zero moments through degree nine.

It is nonzero. Otherwise \(\gamma=0\). At every \(v\)-active nonhost clock outside the \(h\)-clock, all nondirty peers have the same \(v=P(c)\) and \(w=(P-R_3)v/Q_1\); such a clock is not \(\tau\). At most one living peer is possible there, by the localized annihilator \(K=\mathbb Rh\); it would have nonzero \(\gamma\). A raw nonorigin \(v\)-peer must be \(h\)-active. Hence if \(\gamma=0\), \(v\) would have only \(p,q,a\) among its active labels. Its genuine marks \(vP_3\subset F_6\) would then localize it into the invariant \(U=\mathbb Rd\), impossible. So \(G\) has at least eleven nonzero numerical pools.

## 2. Both cubic hosts have three living statuses

The actual reverse break must be at \(p\) or \(q\). Away from them, all nonliteral nondirty values \(v=P(c)\) give the earlier effective ratio \(\alpha g=(b+h/(1-a)^2)\odot v\), and hence the genuine repeated-node repair in I, II or III. The exceptional literal raw stage 2 has zero effective \(g,T\), and the first breaking row is zero at literal origin because \(e_1\in E_6\); terminal cannot be a break. This is the exact host identification in the [effective reverse-row theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-incomplete-image-divisible-square-complete/README.md). For the actual host \(\xi\), its earlier nonzero score has \(v=-4P((1+\xi)/2)\). The half-clock avoids the fixed Lobatto labels, and the [fixed cubic check](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-missing-fifth-image-complete/README.md) proves this nonzero value differs from \(P(\xi)\).

At either host \(Q_1(\xi)\ne0\), so \(w\) is determined by \(v\) there. The living local feature rank bounds the number of living \(v\)-statuses by three, as in the divisible-square theorem. If \(K_\xi=0\), (2) gives a fourth moment, and a four-point Vandermonde after weighting by \(Z_i\) forces every status other than \(0,P(\xi)\) to have zero pooled ordinary weight. The observed nonzero score at the actual host cannot come from a canceled status. Indeed equal-feature duplicates must be exactly the \(h\)-pair; if its ordinary weight cancels, calibration at its first reverse \(h\)-score forces \(g=0\) on both (and a raw \(h\)-peer plus just one living peer cannot have zero pooled ordinary weight). Hence the actual host has \(K_\xi\ne0\).

Now the paid moment \(\sum_i b_i(c_i-\tau)u_i^2=0\) kills every exceptional \(\tau\)-contribution. For \(\xi\ne\tau\), (1) and (2) give the pooled identity
\[
      (B u^2)_\xi=\frac{\alpha\rho^2 P(\xi)}{Q_1(\xi)}G_\xi
          +\begin{cases}K_\xi/Q_1(\xi)^2,&\xi=p,q,\\0,&\text{otherwise}.\end{cases}
\]
Indeed \(\sum b_i v_i^2=P(\xi)\sum b_i v_i\) and \(\sum b_i v_i^2Z_i=0\) at either host. At nonhosts this is just the actual read \(u=\rho v/Q_1\). Multiplying by \(\xi-\tau\) cancels the denominator in the main term. Its sum is zero by the \(G\)-moments, since \(P(\tau)G_\tau=0\). Consequently
\[
                   (p-\tau)K_p/Q_1(p)^2+(q-\tau)K_q/Q_1(q)^2=0.
 \tag{3}
\]
The actual host has nonzero \(K\), and both factors are nonzero, so both hosts do. The same status argument as in the divisible-square lemma now gives three distinct living \(v\)-statuses with nonzero ordinary pools, none equal to \(0,P(\xi)\), and nonzero \(g\)-pools at both hosts.

## 3. The only possible zero-read label cannot enter either inlet

If \(P(\tau)\ne0\), then \(G_\tau=0\), each nonzero \(G\)-pool corresponds to a nonzero \(g\)-pool, and there is no extra v-silent nonliteral peer apart from stage 2.

Suppose \(P(\tau)=0\). If \(G_\tau=0\), then \(P/Q_1\) is a polynomial, so summing the preceding squared relation and using \(\sum b u^2=0\) gives \((Bu^2)_\tau=-K_p/Q_1(p)^2-K_q/Q_1(q)^2\). This value is nonzero by (3) and \(p\ne q\). But \((Bu)_\tau=0\), so at least two living sites are needed at \(\tau\). The six host sites, nine other nonzero \(G\)-labels, those two sites and the two endpoints plus raw 2 would already use at least twenty stages. Thus \(G_\tau\ne0\), and this label needs at least one living site, with \(v=g=0\).

In both cases let \(L\) count the nonzero \(G\)-pools. The mandatory inventory has \(L+7\) physical sites: six host peers, one for each other pool label (a living \(u\)-peer at \(\tau\) if that label is counted), and endpoints plus raw 2. Equality \(L=12\) leaves no room for \(h\): all host statuses are distinct, the other pools are singletons, and endpoints and raw 2 are \(h\)-silent. Therefore \(L=11\) with one spare at the \(h\)-clock, which itself belongs to the pool labels. The first reverse ordinary score is literal stage 18: any later living nonterminal ordinary site must have clock 1 and hence \(v=P(1)\ne0,\ g\ne0\), impossible after the last \(h\)-site. Raw stage 2 is early and any other raw site is \(h\)-active.

If there are actual nonliteral \(\tau\)-peers, they cannot precede the genuine break in reverse order except for the first \(h\)-score itself when \(a=\tau\). In the case \(a\ne\tau\), the sole living \(\tau\)-peer has a distinct fixed clock, not the half-clock, host, \(h\)-clock or terminal, and the exact continuing equations allow no ordinary score there. In the case \(a=\tau\) the one spare gives two \(h\)-peers, both \(v=g=0\). The actual \(hw=0\) makes their \(w=u\)-reads equal; \(G_\tau\ne0\) then gives a nonzero total ordinary weight there. At the first score \(T=b+h/(1-a)^2=0\), so at the other \(T\ne0\). Only alternative III is possible (I or II would require a nonzero \(g\)-feature at the \(h\)-clock), and its continuation before the break requires \(T=0\) at that clock. This excludes the other \(\tau\)-peer from that reverse prefix.

## 4. Transfer the same exact harmonic obstruction

There are at least ten nonzero \(g\)-labels (eleven if \(P(\tau)\ne0\)); before the break only the half and host can occur with nonzero \(g\), so the break follows the two early forward \(p\)-peers in physical order. It cannot be at \(p\), by the same three-peer count off \(h\) or five-peer versus four count on \(h\). Thus the actual host is \(q\). Because \(w\) is constant on the \(h\)-support, the effective row transfer applies: if \(Q_1(a)\ne0\) this constancy follows from the square and constant \(v\); if \(a=\tau\) it was just proved from the two-peer pairing. The breaking row has \(R=\kappa Bw+\eta h+gV_2\), and its ratio \(R/T\) is the same affine function of the original \(v,w\) at each numeric clock as in the previous transfer. There is only one earlier nonzero half score and only one earlier host score; all nonliteral nonghost effective reads are nonzero apart from literal 18 and raw 2. The tail is again literal \(15\)–\(19=(q,q,(1+q)/2,a,1)\).

Any extra nonliteral \(\tau\)-peer cannot appear at forward stages 6 or 7. Its clock is a complementary fixed interior root, distinct from \(t=p/2,p,0\) and from any earlier harmonic receiver at those two positions: the first such receiver, by the exact scalar tap equations, has a nonzero cubic read at its new clock. The same equations would give a nonzero cubic read at \(\tau\), contrary to its actual \(v=0\). The analogous effective equations rule out \(\tau\) at 14 or 13: its effective \(T\ne0\), \(V=0\), and its fixed clock is different from the half, paired and zero reflected clocks. These claims use the actual prefix equations before substituting any harmonic-clock candidate, so they also rule out that case when the location of the \(\tau\)-peer is unknown. Hence both seven-site inlets satisfy the very conditions in the effective reverse-row theorem; all remaining new harmonic receivers have the fixed \(P\)-read or are the single eligible opposite-host peer. The same 180 scalar model families and supported middle block comparison then give the exact contradiction.

## Replay

The local exact check verifies the canceled-denominator moment mechanism. The harmonic and fixed-cubic checks are the linked prerequisites.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
