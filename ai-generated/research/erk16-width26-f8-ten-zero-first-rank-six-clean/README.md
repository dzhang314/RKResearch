# Rank-six quadratic flag at the real width-26 rank-ten midpoint

Consider a real strictly explicit original 26-stage tableau of ordinary rooted order sixteen with \(f_8=10\), zero first reverse seed \(\mathbf s=0\), and actual monomial reverse rank \(\dim L_6=6\). Use rooted grade size minus one, \(E_j,F_j\) for the full and pure spaces, and put
\[
 \mathbf c=A\mathbf1,\quad Y=I-\operatorname{diag}(\mathbf c),
 \quad N=A^\mathsf T,\quad
 \mathbf d=2N(Y\mathbf b)-Y^2\mathbf b .
\]
Let \(n\) and \(m\) be the number of distinct numerical labels and physical sites of the original nonzero \(\mathbf d\). Then \(n\ge8\). At \(n=8\) the actual pure ranks obey \(f_6\le7,f_7\le8\), independently of whether the terminal axis belongs to \(E_8\).

The further conclusions below **assume the literal terminal axis is outside \(E_8\)** and **every original \(F_6\) vector vanishes at the literal terminal**. If \(n\le14\), then only
\[
                            (n,m)=(8,16)\quad\text{or}\quad(9,18)
\]
can remain. In the first case the grade-five pure space sits in a fixed invariant carrier of rank nine; its consecutive true marks fill ranks six, seven, eight and nine, and \(f_6=6\), with the carrier meeting \(F_8\) in exactly rank eight. These conclusions do not apply to a terminal direction that is visible in \(F_6\), to an original terminal axis in \(E_8\), or to \(\dim L_6=7\).

## 1. Exact minimal reverse flags and the original terminal

The original literal last coefficient \(b_t\) is nonzero, since deleting a zero-weight actual terminal would give an order-sixteen width-25 tableau, excluded by the [real floor](../erk16-real-stage-floor26/README.md). Since \(\mathbf s=0\), original strictness gives \(y_t=0\), and \(d_t=0\). All original reverse flag rows vanish there; this does **not** assert that the terminal axis \(\mathbf e_t\) is in \(E_8\).

We use the [paid rank-five floor and strict pure growth](../erk-written-even-minimum-width-paid-census/README.md) on the original tableau. The [actual reverse flag](../../lean/RKCert/ReviewedNative/ReverseFlag.lean) has the minimal possible ranks \(\dim L_j=j\) through six, by its paid strict growth from a zero first seed. The true two-seed flags have the same ranks and hence equal the monomial flags through these indices. In particular \(L_1=\mathbb R\mathbf d\) is nonzero. The one-label possibility is excluded by the [paid single quadratic seed calculation](../erk16-paid-physical-weak-ingress/README.md#2-a-fully-paid-exclusion-of-one-quadratic-seed-site): the flags \(L_2,L_3\) cannot be clock-invariant, since their outgoing gain two would exceed one actual next dimension, and this earns the two clock escapes with the exact first four original ranks used there. At two through five labels the completed invariant quadratic band equals \(L_n\), of rank \(n\); it would give outgoing gain two into the rank-one step \(L_{n+1}\), also impossible. All these gains use actual primitive credits through degree three (no higher than index \(n+1\) when \(n\ge2\)).

For \(n\ge6\), write \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf y)\) for the true quadratic marks. Then \(D_5=L_5,D_6=L_6\), and \(N D_5\subset D_6\) by the actual flag recursion. At \(n=6,7,8\), use the original invariant band \(H=D_n\) and target
\[
        Z=D_n+N D_n+\mathbb R\mathbf r_7,\qquad
        \mathbf r_i=(i+1)N(Y^i\mathbf b)-Y^{i+1}\mathbf b .
\]
The source kills the constant because all involved weighted monomials are paid. It is invariant and so kills constants separately on each numerical block; the ordinary reflected quadrature needs at least eight distinct nonzero weight pools, at most one at reflected clock zero. Thus at least four failed nonzero blocks are present for the [arbitrary-target ordered gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean). All primitive credits through degree seven are in \(Z\), since the ones through six are in \(D_6=L_6\). That gain is at least four. But \(ND_5\subset D_6\subset D_n\), so the upper gain is \((n-5)+1=n-4\). This excludes six and seven without any full-annihilator or literal-axis assumption.

At \(n=8\) this comparison is equality. The three additional domain directions \(N(Y^5\mathbf d),N(Y^6\mathbf d),N(Y^7\mathbf d)\) are successively independent modulo \(D_8\), and the new \(\mathbf r_7\) adds one more. Thus
\[
              \dim(D_7+ND_6+\mathbb R\mathbf r_7)=9,\qquad
              \dim(D_8+ND_7+\mathbb R\mathbf r_7)=11 .
\]
The first annihilates \(E_7\) and the second \(E_6\), since the \(D_7,D_8\) mark budgets are respectively \(3+6+7=16\) and \(3+7+6=16\), and the unary budget applies to their \(N\)-parts. Both spaces are terminal-zero. The [endpoint theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean) puts \(\mathbf e_t\) outside \(E_7\) and \(E_6\) using the true live clock-one terminal. The corresponding terminal-zero bounds from graded separation are \(26-(f_7+8)-1=17-f_7\) and \(26-(f_6+7)-1=18-f_6\). Hence \(f_7\le8,f_6\le7\), as claimed.

## 2. The clean terminal-zero fits

Assume now the two further hypotheses in the introduction. By the [midpoint separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean), \(E_8^\perp\) has rank seven. Since \(\mathbf e_t\notin E_8\), its terminal-zero part has rank six and equals \(D_6\). Thus the true weighted rows
\[
                    \mathbf d\odot F_5\subseteq D_6,\qquad
                    \mathbf b\odot F_6\subseteq D_6
\]
are paid: each is in \(E_8^\perp\) by the product budget, and the first vanishes at \(t\) because \(d_t=0\), the second by the additional \(F_6\) assumption. This gives a uniform degree-at-most-five polynomial seed trace of \(F_5\), and every \(F_6\) vector vanishes at individually live offseed sites by the literal pointwise weighted fit. No claim is made that all offseed axes lie in \(E_8\).

For \(n\le14\), all numerical signed quadratic pools vanish by the paid scalar moments through degree thirteen and polynomial interpolation, so \(m\ge2n\). Let \(k=26-m\) be the offseed count, \(z,h\) its individually silent and living counts, and \(r\) the number of seed fibres with a nonzero ordinary pooled output weight. There are \(h+r\ge9\) living sources: otherwise either fewer than eight surviving ordinary pools violate the square-of-the-hull quadrature test, or all eight sources survive separately including the terminal clock one. The latter violates the test \((1-X)\) times the square of the hull of the other seven clocks. This also handles colliding or canceling sources.

A uniform \(F_5\) trace vanishes at each of the \(r\) living seed labels, because its ordinary weighted fit is in \(D_6\) and that signed pool is zero. Thus \(f_5\le z+\max(0,6-r)\). More importantly, let \(G\) be the original invariant space spanned by the silent offseed axes other than the literal origin, and the uniform indicators of every ordinary pooled-dead seed fibre not containing the literal origin. Then
\[
                    F_5\subseteq G,\qquad
                    \dim G\le z+n-r\le k+n-9 .
\]
Indeed the support and seed uniformity earn membership, including zero value throughout any seed fibre containing the literal origin. The carrier need not be individually silent on its seed sites: each actual indicator has zero ordinary signed pool in its entire single numerical block, which suffices. In particular every invariant input subspace inside \(G\) has zero ordinary mass separately on every numerical block. At any nonzero clock carrying nonzero ordinary pooled mass, it cannot match the constant. There are at least seven such clocks, by scalar quadrature. Thus the [paid forward Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) is available for such invariant input spaces using the true degree-at-most-five or degree-at-most-seven discrepancies, denoted by \(\delta_{\le5},\delta_{\le7}\). The [actual forward primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) puts these in \(F_6,F_8\); likewise \(\delta_{\le6}\subset F_7\).

## 3. An invariant carrier of rank at most eight is impossible at \(n=8\)

At \(n=8\) use \(f_6\le7, f_7\le8, f_8=10\). If \(F_5\) were invariant, its true target \(F_5+AF_5+\delta_{\le5}\subset F_6\) would give \(f_6\ge8\). Thus \(W_6=F_5+C F_5\) has rank at least six. If it has rank seven, it equals \(F_6\), which cannot be invariant because the analogous gain into \(F_7\) is at least three. Its next mark then has rank at least eight. If \(\dim G\le8\), this either cannot fit or fills \(G\subset F_7\), giving outright gain four into \(F_8\), which has rank only ten. Thus \(W_6\) must have rank six with \(f_5=5\).

If this rank-six \(W_6\) were invariant, its true target \(W_6+AW_6+\delta_{\le5}\) would have rank at most \(f_6+1\le8\): \(A F_5\) and all the other terms except the one additional domain tap are in \(F_6\). It instead requires rank nine. Hence \(W_7=W_6+C W_6\) has rank at least seven. A rank-eight or larger \(W_7\) fails the same rank-at-most-eight carrier argument. If \(W_7\) has rank seven, it is not invariant: the target \(W_7+AW_7+\delta_{\le7}\) has rank at most \(f_7+2\le10\), since \(AW_6,\delta_{\le6}\) are in \(F_7\), leaving one domain dimension and one new monomial discrepancy. The rank-four gain would require eleven. Therefore \(W_8=W_7+C W_7\) has rank at least eight. If it fills a rank-eight \(G\), then \(G\subset F_8\) and the target \(G+AG+\delta_{\le7}\) has rank at most \(f_8+1=11\), since \(AW_7\subset F_8\). It requires twelve. All cases with \(\dim G\le8\) are excluded, without assuming \(G\subset F_8\) at the outset.

For \(m\ge17\), \(k\le9\) and \(\dim G\le k+8-9\le8\). This excludes \(m\ge17\) at \(n=8\), so only \(m=16\) can remain.

At \(m=16\), \(k=10\), so the surviving \(G\) must have rank nine. All eight signed quadratic seed fibres are opposite pairs. The same mark arguments now earn ranks \(5,6,7,8\) for \(F_5,W_6,W_7,W_8\): if a rank-eight \(W_7\) occurred then \(W_7=F_7\) is noninvariant (gain four would exceed \(f_8\)); its next mark fills \(G\subset F_8\), and the target on \(G\) has cap \(f_8+\dim G-8=11\) versus required thirteen. A rank-seven \(W_6\) would have given such a \(W_7\). The exclusions of invariant rank-six \(W_6\) and invariant rank-seven \(W_7\) are unchanged. If \(W_8\) had rank nine, or if \(G\) lay in \(F_8\) anyway, the target on \(G\) has cap \(f_8+\dim G-7=12\) versus required thirteen. Therefore \(W_8=G\cap F_8\) has rank eight. It is noninvariant: its target \(W_8+AW_8+\delta_{\le7}\) has cap \(f_8+1=11\) using \(AW_7\subset F_8\), rather than the required twelve. Hence \(W_9=W_8+C W_8=G\), an actual subspace of \(F_9\).

Finally \(F_6\subset G\) in this pair case. In fact the actual \(\mathbf d\odot F_6\) rows annihilate \(E_7\) by \(3+6+7=16\), so all eight numerical signed pools are zero by the eight scalar powers through degree seven. This makes \(F_6\) uniform on each opposite pair. The ordinary \(D_6\) fit kills the uniform value at each living seed pair and all live offseed coordinates. Anchoring handles the origin. If \(f_6=7\), invariance is impossible by the gain into \(F_7\), and its mark gives a rank-eight \(F_7\subset G\), just excluded. Thus \(f_6=6\).

## 4. Higher zero-pool counts cannot have nineteen physical seed sites

Assume \(9\le n\le14\) and \(m\ge19\). Thus \(k\le7\). If \(r\le6\), the bound \(5\le f_5\le z+6-r\le k-3\le4\) is impossible. In the remaining case \(F_5\) is supported entirely on the original silent offseed axes, so \(z\ge5\), and \(z\le6\) by the live terminal. Also \(r\ge7\) follows from \(h+r\ge9\) and \(h=k-z\le2\).

There is a simple actual grade-six trace bound. Restrict the terminal-zero part of \(E_7^\perp\) to the physical seed and divide by the individual nonzero \(d_i\). This space contains the degree-at-most-six uniform trace from \(D_7\), of rank seven, and itself has rank at most \(17-f_7\). It contains the genuine \(F_6\) seed trace by the true quadratic product and its terminal zero. All \(r\) living ordinary fibre tests vanish on the true \(F_6\) trace by the \(D_6\) ordinary fit. Their rank on the uniform degree-six space is seven since \(r\ge7\). The offseed kernel has rank at most \(z\), so
\[
                           f_6\le z+17-f_7-7 .
\]
If \(z=5\) then \(F_5\) is the invariant rank-five axis room. It gives \(f_6\ge8,f_7\ge9\), whereas the trace bound gives \(f_6\le6\). If \(z=6\), \(F_5\) cannot itself be invariant: it would give \(f_6\ge8,f_7\ge9\), while the trace bound now gives \(f_6\le7\). Therefore \(f_5=5\) and its true clock advance fills the rank-six silent offseed axis room \(G\subset F_6\). The invariant gain into \(F_7\) gives \(f_7\ge9\), so \(f_6\le7\) by the trace bound. But \(G+AG+\delta_{\le5}\) has rank at most \(f_6+(\dim G-f_5)\le8\), because \(AF_5,\delta_{\le5}\subset F_6\). Gain three from rank six would require nine. This contradiction excludes \(m\ge19\).

Thus all the surviving zero-pool counts in the stated clean branch are precisely the two possibilities listed, without implying either exists. The proof is analytic, not an end-to-end Lean theorem or a new overall stage floor.
