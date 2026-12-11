# The dense localized cubic has eight ordinary head pools and cannot decouple

**Theorem.** Retain the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) one-clock two-escape core with \(\alpha=0,\delta=0\), the dense localized cubic. Let \(R_3\) be the true uniform nonzero cubic fit on the \(v\)-active sites and
\[
 F(c)-e_{19}=a_0d+vM_3(c)+wN_1(c),\qquad F=XD_5.
\]
Then the following hold:

1. \(\mathcal C_{Bw}\) has exactly eight distinct nonzero pools, all supplied by clean sites. There is a polynomial \(S_5\) of degree at most five giving every actual \(w\)-read on the \(v\)-active set, and \(F=R_3M_3+N_1S_5\).
2. In the genuine coupling \(g\odot v=gR_3(c)+\eta h+Bw\,L_1(c)\), the affine coefficient \(L_1\) is nonzero. If \(N_1\) is unshared with \(F\), or its shared root is interior, \(L_1\) is a nonzero scalar multiple of \(N_1\).
3. In the interior shared case there is a nonzero ordinary head pool at that host, and all its actual clean peers have the same \(w\)-read, different from the value of the polynomial quotient \(F/N_1\) at the host.

The coupled dense marker charts remain open. Unrestricted real ERK12 remains **19–20**. Exact original-coordinate proof, not native Lean.

## 1. A nonzero pool and its saturated eight-label count

Use the [dense raw census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-localized-census/README.md) and [zero-multiplier exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-zero-multiplier-exit/README.md). In particular \(N_1\ne0\), \(W=\mathbb Rh\oplus gP_2(c)\oplus\mathbb RBw\), and the maximal invariant row subspace is \(K=\mathbb Rh\). Write \(a\) for the forward \(h\)-clock, \(Bd=\lambda h,\ Bv=\beta h\), \(\lambda\beta=0\). Call a site clean if both \(d,v\) vanish there. The \(h\)-support lies entirely in one of the statuses: \(d\)-active if \(\lambda\ne0\), \(v\)-active if \(\beta\ne0\), and clean otherwise.

Suppose every numerical \(Bw\)-pool is zero. At a label off \(a\) with \(N_1\ne0\), the clean nonterminal \(w\)-read is fixed by its marker. Thus there is at most one such clean peer (otherwise its local axis contrast belongs to \(K\), impossible off \(a\)); a numerical unit peer is counted separately from literal terminal, whose \(w\)-read is zero. All nonclean off-\(a\) weights vanish. Therefore \(Bw\) has no off-\(a\) reads except possibly at the one root of \(N_1\) shared with \(F\). If there is no such nonzero read then \(Bw\in K\) by localization, a contradiction. Otherwise \(N_1(a)\ne0\), so the same-status peers at \(a\) have uniform \(w\), since \(d,v\) also have uniform amplitudes on their active statuses. At least two \(h\)-active peers lie in its one status; the contrast between two such peers belongs to \(K\) and spans it, so there are exactly two peers of that status. Every other status has at most one peer there. If the \(h\)-status is clean, the zero-pooled \(Bw\) on this pair is a multiple of \(h\). If the \(h\)-status is nonclean, its two \(b\)-weights are proportional to \(h\) with one common factor and have the same \(w\), so the possible other clean \(Bw\)-read is zero by the pool condition and the entire fibre again is a multiple of \(h\). Subtract that multiple; a nonzero \(W\)-row supported at the other single label would belong to \(K\), impossible. This proves \(\mathcal C_{Bw}\ne0\).

Its moments through degree six vanish, so there are at least eight labels with nonzero pools. If \(\lambda\ne0\), there are seven raw \(v\)-sites and at least two \(d\)-active \(h\)-peers. If \(\beta\ne0\), there are six off-\(a\) raw \(v\)-sites, at least two living \(v\)-peers at \(a\), and raw literal2 with \(d\ne0\). In either case there are at most ten clean sites, and literal origin and terminal have \(w=0\). Thus there are exactly eight nonzero clean contributions, all at distinct labels, and exactly two \(h\)-active nonclean peers. Their \(w\)-reads agree by \(hw=0\), so their ordinary and \(Bw\)-pools both cancel. If \(\lambda=\beta=0\), there are eleven clean sites and all nonclean weights vanish. If \(a\ne0\), the two \(h\)-active clean sites already identify two of the nine nonorigin nonterminal sites. If \(a=0\) and there are only two physical clean origin peers, they are the two \(h\)-active peers and both have \(w=0\) by \(hw=0\). If there are at least three, two or more of the nine sites are at zero and have at most one nonzero pool among them. In all cases at most eight nonzero pooled labels are possible. This proves exact saturation.

## 2. A polynomial fifth feature and two exact scalar identities

Let \(H_7\) be the seven-label hull of the nonzero pooled \(g\odot v\). The [zero-multiplier proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-zero-multiplier-exit/README.md) gives
\[
 \mathcal C_{g\odot v}=\Gamma/H_7,\quad \Gamma\ne0,\qquad
 g\odot v=gR_3(c)+\eta h+Bw\,L_1(c).
\]
Every \(v\)-active label occurs in this hull. At such a label there is exactly one actual \(w\)-value: there is one raw peer off the \(h\)-clock, and in the nonzero \(\beta\) case the two \(h\)-peers have already been shown to agree. At those labels the marker reads \(N_1 w=F-R_3 M_3\).

If \(N_1\) is constant, the right hand side divided by it is a polynomial of degree at most six. The genuine \(g(v\odot w)=0\), through grade eleven, and the nonzero leading moment \(\Gamma\) at degree six force its degree at most five. If \(N_1\) is affine with root at a \(v\)-active label, the marker there proves exact polynomial divisibility by \(N_1\). If its root is elsewhere, divide \(F-R_3M_3\) by \(N_1\): the degree-five polynomial part has zero pairing against \(g\odot v\), and its simple remainder would pair by a nonzero multiple of \(\Gamma/H_7\) at the root. Thus the remainder is zero. The polynomial quotient in either case is \(S_5\). At a possible \(v\)-active root of \(N_1\), the same pairing now says the one nonzero pool times \(w-S_5\) there is zero, so the actual value agrees too. This proves the fit and the exact polynomial identity.

Let \(\mathcal B=\mathcal C_b-\mathcal C_*\), with \(\mathcal C_*\) the fixed seven-node Lobatto rule, and \(\mathcal W=\mathcal C_{Bw}=\Omega/H_8\), \(\Omega\ne0\), using the eight head labels. Matching the residues of the true product and true marker gives
\[
           R_3\mathcal C_g=\Gamma/H_7-L_1\mathcal W,\qquad
                          F\mathcal B=N_1\mathcal W .             \tag{1}
\]
In the marker identity the two nonclean ordinary images are proportional to \(h\) and have zero pooled contribution, and the literal terminal weight is the fixed unit-endpoint weight. The exact vanishing initial moments remove all polynomial parts. Here and below the \(h\)-pool of any participating clean fibre is zero: either the whole \(h\)-support is clean at its one clock, or none of it is clean.

## 3. The marker coefficient controls the coupling

Suppose \(N_1\) and \(F\) are coprime. The polynomial span \(N_1P_3+M_3P_1=P_4\) holds here, where \(P_j\) denotes degree-at-most-\(j\) polynomials. For a genuinely affine \(N_1\), \(M_3\) is nonzero at its root by \(F=R_3M_3+N_1S_5\); if \(N_1\) is constant, comparison with degree six makes both \(R_3,M_3\) cubic. In either case consider, for \(H=N_1U-M_3V\in P_4\), the actual grade-six input
\[
             (R_3(c)-v)U(c)+(S_5(c)-w)V(c),
                     \qquad \deg U\le3,\quad \deg V\le1 .
\]
It vanishes on the \(v\)-active set; the \(d\)-active sites are \(g\)-silent. On every clean nonterminal the read is \(R_3(c)H(c)/N_1(c)\), with nonzero denominator by the marker. Literal terminal has \(g=0\). Paying the input and its first two marks against \(g\) gives the moments through degree six. The genuine clean part of the coupling then says
\[
          \sum_{x\text{ clean}}\mathcal W_x
                   \frac{L_1(x)}{N_1(x)}x^j=0,\quad 0\le j\le6 .
\]
This includes numerical pooling: the \(h\) part cancels at its single clock. On the eight nonzero \(\mathcal W\)-labels the seven-moment nullspace is one-dimensional and already contains the actual head measure. Thus \(L_1(x)/N_1(x)\) is a constant on those eight labels. Affineness gives \(L_1\) proportional to \(N_1\).

Now suppose the shared root \(\xi\) is interior. All clean peers there have one common \(w\)-read. If the \(h\)-status is nonclean, the eight nonorigin nonterminal clean slots are individually distinct, by saturation. When \(h\) is clean, either its pair at a nonzero \(a\ne\xi\) uses the only nonzero-clock repetition, or at \(a=0\) its zero-read peer uses the only available nonorigin clock-zero slot. Hence \(\xi\ne a\) has at most one clean peer. If \(\xi=a\), there are exactly two clean peers there if present, both \(h\)-active and with equal \(w\) by \(hw=0\). These conclusions are the same physical counting even if a numerical unit copy of literal terminal occurs. Moreover \(\xi\) must belong to \(H_8\): otherwise cancellation of \(N_1\) in (1) leaves no pole there, so the actual ordinary pool at \(\xi\) equals its nonzero fixed weight. That needs a clean site, and saturation makes any such interior clean site supply a nonzero head pool. With the common \(w_\xi\) we have \(\mathcal W_\xi=w_\xi\nu_\xi\) for the actual ordinary pool \(\nu_\xi\). As \(J_5=F/N_1\) is nonzero at \(\xi\), the residue of (1) gives
\[
                      (1-w_\xi/J_5(\xi))\nu_\xi=\nu_*(\xi)\ne0 .
\]
Thus \(w_\xi\ne J_5(\xi)\).

If \(R_3(\xi)=0\), the clean coupling pooled there already forces \(L_1(\xi)=0\). Otherwise \(M_3(\xi)=0\), so \(M_3/N_1\) is a polynomial of degree at most two. The genuine grade-five column
\[
                 S_5(c)-w+(R_3(c)-v)(M_3/N_1)(c)
\]
is zero at every \(v\)-active and every off-host clean nonterminal site. Its pairing with \(g\) is zero, with the \(d\) and terminal reads silent. At the host it has the common clean read \(J_5(\xi)-w_\xi\ne0\). Thus the clean \(g\)-pool there is zero, and again the clean coupling forces \(L_1(\xi)=0\). This proves \(L_1\) proportional to \(N_1\) for each interior shared host.

## 4. Zero coupling is impossible, including an origin marker

If \(L_1=0\), then \(\eta=0\) by the first actual reverse \(h\)-score, where \(g=0,\ h\ne0\). Therefore on every clean \(g\)-active stage its clock is a root of \(R_3\), with no \(v\)-active peer there. Apply the [actual doubled reverse resonance](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md). At its doubled clock the earlier \(g\)-score is clean: an off-\(h\)-clock nonzero ordinary score is clean by the localized ordinary images; on \(h\)'s clock the required new feature has \(\omega=b+h/(1-a)^2\ne0\), whereas the nonclean peers there have \(\omega=0\). Thus the doubled clock is a root of \(R_3\), and all its relevant nonconstant fifth features belong to clean peers.

Off \(h\)'s clock a genuine break needs two clean peers there with different \(w\)-reads, since only \(g,Bw\) can give the two independent local row evaluations and equal clean \(w\)-reads would give a forbidden localized contrast. On \(h\)'s clock, if the \(h\)-status is clean, the required local rank three needs at least three clean peers and forces unequal clean \(w\)-reads (only one invariant contrast is allowed). If the \(h\)-status is nonclean, it cannot be \(v\)-active at this root of \(R_3\); the two \(d\)-active \(h\)-peers have equal \(w=0\) from the literal second site and \(hw=0\). Their only local direction is \(h\) and the other two require distinct clean \(w\)-reads. In every case the marker forces a shared root of \(N_1\) and \(F\), at the doubled clock itself. Literal terminal cannot be there because its reflected clock is zero. The previous section excludes an interior shared doubled clock with differing clean \(w\)-reads.

The doubled clock must consequently be the forward origin. All its stages are clean: \(R_3(0)=0\), and the sole nonzero quadratic clock \(c_2\) is not zero even if there are two quadratic peers there. Off \(h\)'s clock there are at most two clean origin peers because their local features are \(1,w\); on \(h\)'s clock there are at most three by the same local rank plus the one permitted invariant contrast. The actual reverse break needs all two, or all three, respectively; so it must be the last such peer in reverse order, literal1. Before this first break the original continuing equations of the three resonance alternatives give zero \(g\) at every raw \(h\)-silent site: any nonzero continuing off-\(h\)-clock feature is proportional to the score at its measured label, and the raw score is zero. But the dense raw set has nonzero \(g\) on every site, all of them different from literal1. This contradiction excludes \(L_1=0\).

No result above treats the remaining coupled origin-shared cases or concludes that a nonzero marker has to share a fixed root.

## Replay

The exact symbolic replay checks the affine and constant span determinants, fixed marker root conditions, and leading moment normalizations. The census, chronology and coupling arguments above are original-coordinate proofs. Cold replay 0.583s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
