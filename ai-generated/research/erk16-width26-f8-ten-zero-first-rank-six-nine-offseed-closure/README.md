# The remaining nine-label, eighteen-site offseed-extra rank-six chart is impossible

Consider an original strictly explicit real 26-stage ordinary order-sixteen tableau with \(f_8=10\), zero first reverse seed, and \(\dim L_6=6\). Suppose its quadratic seed \(\mathbf d\) has nine numerical labels on eighteen physical sites and that its actual \(P=E_8^\perp\) has a nonzero offseed component. Then this chart is impossible. Neither a literal terminal axis in \(E_8\) nor an invisible ordinary \(F_6\) fit is assumed.

As in the [rank-six calculation](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md), use \(P=D_6+\mathbb R\mathbf h\), where \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf c)\) and \(\mathbf h\) has nonzero offseed restriction, with \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\). The original actual terminal has \(b_t\ne0,c_t=1,d_t=0\), and its axis is outside \(E_7\) by the paid endpoint theorem. All nine seed fibres are opposite signed pairs by the true degree-thirteen scalar moments of \(\mathbf d\).

## 1. A small carrier for the uniform sixth-grade kernel

The true \(\mathbf d\odot F_5\) is seed-supported and lies in \(P\), hence is in \(D_6\). Thus \(F_5\) is uniform on all nine original seed fibres. Let \(V\subseteq F_6\) be the subspace of actual columns with separately uniform seed traces. It contains \(F_5\).

There is an original \(C\)-invariant carrier \(G\supseteq V\) of rank at most eight, killing ordinary weight separately on every numerical block. To see this, write each actual \(\mathbf b\odot v\), \(v\in V\), as a quadratic-band row plus a coefficient of \(\mathbf h\). There are two cases.

* If the coefficient is always zero on \(V\), use the clean physical carrier of silent offseed axes and uniform ordinary pooled-dead seed fibre indicators, excluding an axis or fibre containing the actual origin. A uniform \(V\) vector vanishes at a pooled-living seed fibre by its zero signed-pool \(D_6\) fit, and at every individually live offseed site. The count is \(\dim G\le z+n-r\le k+n-9=8\), with \(k=8\) offseed sites, \(z\) silent among them, and \(r\) pooled-living seed sources. This uses the original ordinary scalar quadrature including the true live terminal to earn at least nine coarse living sources.
* If a \(v\in V\) has nonzero coefficient, the [offseed localization](../erk16-width26-f8-ten-zero-first-rank-six-offseed-census/README.md#1-visible-ordinary-fits-localize-the-offseed-row-at-a-true-clock) applies because both \(\mathbf b\odot v\) and \(\mathbf b\odot C v\) lie in \(P\). Thus the true offseed \(\mathbf h\) support is at one clock \(\xi\), its numerical pools vanish separately, and the live offseed profile of a vector is \(\alpha h_i/b_i\) there and zero at other live offseed sites. Apply the invariant \(\xi\)-carrier construction to \(V\), whose seed traces are all uniform. In the \(\xi\) block require \(B Q+\alpha H_{\rm off}=0\), with \(Q\) the uniform seed value if present, \(B\) its ordinary pooled mass, and \(H_{\rm off}\) the sum of \(\mathbf h\) on the offseed part of that block. The same count earns rank at most \(k+n-9=8\): when no ordinary living seed fibre is present at \(\xi\), the visible profile needs at least two live offseed sites there, as \(H_{\rm off}=0\); otherwise the displayed equation removes a carrier dimension. The ordinary source count \(\ell+r_0\ge8\) with the true live unit endpoint is precisely the one in the localization argument.

In both cases \(G\) need not lie in \(F_8\) a priori. Its blockwise ordinary vanishing ensures that any invariant subspace of \(G\) has all the failed nonzero clock blocks needed for the paid forward gains: scalar quadrature requires at least eight nonzero ordinary pools, at least seven with nonzero clock.

## 2. Sixth-grade rank eight would already force too much

If \(f_6=8\), pure strict growth to \(f_8=10\) gives \(f_7=9\). The terminal-zero part of \(E_7^\perp\) then has rank eight, by actual separation and \(\mathbf e_t\notin E_7\). Restrict it to physical seed sites and divide there by \(d_i\). This trace space contains the rank-seven uniform degree-six space from \(D_7\), and the actual \(F_6\) trace by \(3+6+7=16\) and \(d_t=0\). Thus the nonuniform part of the \(F_6\) trace has rank at most one, so \(\dim V\ge7\).

If \(V\) is invariant, outgoing gain three into \(F_7\) forces \(f_7\ge10\). Otherwise \(V+C V\subseteq G\cap F_7\) has rank at least eight and fills \(G\), so the invariant gain four into \(F_8\) forces \(f_8\ge12\). This proves \(f_6\le7\). The bound \(f_7\le9\) already follows from strict growth.

## 3. The rank-eight carrier is incompatible with these pure ranks

The following uses just \(F_5\subseteq G\), the paid \(f_5\ge5\), \(f_6\le7,f_7\le9,f_8=10\), and \(\dim G\le8\). The true forward discrepancies of input degree at most \(d\) lie in \(F_{d+1}\), denoted by \(\delta_{\le d}\). The ordered gains of three and four use \(\delta_{\le5}\) and \(\delta_{\le7}\), respectively.

If \(F_5\) is invariant, the gain into \(F_6\) gives \(f_6\ge8\). Therefore \(W_6=F_5+C F_5\subseteq G\cap F_6\) has rank at least six. If it has rank seven, it equals \(F_6\) and cannot be invariant (gain three would exceed \(f_7\le9\)). Its next mark then fills \(G\) of rank eight inside \(F_7\), giving the impossible gain into \(F_8\). Thus \(W_6\) has rank six and \(f_5=5\). It cannot be invariant: \(W_6+AW_6+\delta_{\le5}\) has rank at most \(f_6+1\le8\) since \(AF_5,\delta_{\le5}\subset F_6\), whereas the gain requires nine.

It follows that \(W_7=W_6+C W_6\) has rank at least seven, in \(G\cap F_7\). Rank eight would again place all of \(G\) in \(F_7\), already impossible. At rank seven it cannot be invariant, because \(W_7+AW_7+\delta_{\le7}\subseteq F_8\) would require rank at least eleven. Hence \(W_8=W_7+C W_7\) fills \(G\) of rank eight inside \(F_8\). Finally the target \(G+AG+\delta_{\le7}\) has rank at most \(f_8+1=11\) since \(AW_7\subset F_8\). Its invariant gain four requires twelve. This contradiction completes the exclusion.

This proof concerns the original rank-six, nine-label offseed chart, not rank seven or an end-to-end Lean result.
