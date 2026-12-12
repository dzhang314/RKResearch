# A contiguous physical tail for the remaining eight-clock rank-two chart

## Statement

Use the normalized real order-fourteen width-twenty DIRK eight-active-clock rank-two chart. Let \(j_1<N\) be the two true extra raws, with \(N\) terminal. Let \(r\) denote the last proper group debut with nonzero ordinary pool: the last proper zero-\(u\) debut if \(\lambda=0\), and last active proper group debut if \(\lambda\ne0\).

* If \(r<j_1\), all active classes have already debuted by \(j_1\), the extra clocks are distinct, and both extra raw weights are nonzero. Up to a causal order- and rank-preserving modification and permutation, the last two physical raws are \(j_1,N\).
* If \(j_1<r\), set \(\tau=c_r,\ a=c_N\). Then \(\tau\ne1,a\). The sole active group debuting after \(j_1\) is that of \(r\). Up to a causal order- and rank-preserving modification and permutation, the last three physical raws are \(j_1,r,N\). The terminal tap into \(r\) then has the necessary nonzero value
\[
 b_N a_{N r}= B_r(1-\tau)^2/[2(a-\tau)],
\]
where \(B_r=b_r\) is the nonzero ordinary pool of its singleton group. If additionally \(a=1\), then \(c_{j_1}\ne\tau\).

These are genuine normal forms, not an assertion that all original tableaux already had consecutive extra rows. They leave the resulting rank-two tail cases unresolved and do not alter the unrestricted real DIRK14 interval 20–21.

## 1. Invariance and harmless common row changes

The late inactive fold proves that an inactive class debuting after four distinct earlier active nonzero-\(u\) labels has its true indicator \(A\)-invariant. It cannot be singleton. This late threshold is satisfied for any inactive class debut after \(j_1\): the causal polynomial \(P_1\) is nonzero affine, so missing active groups could be at most at one numerical clock, leaving at least six other proper live labels. The first physical nonzero clock is in the other inactive class and strictly earlier, by the actual \(C(2)\) cubic argument of that proof.

For such a late inactive class \(I\), we reuse the common-row change from the late clock-one exclusion: if \(\ell^\top\) is supported on earlier outside raws and kills \(E_5\), then
\[
 A'\coloneqq A+\mathbf1_I\ell^\top \tag{1}
\]
is causal and preserves the actual clocks, forward and pure spaces through grade thirteen, and all order-fourteen elementary weights with the original \(b\). For clarity, weight vectors are unchanged through grade six because \(\ell^\top E_5=0\). Every later vector differs by a multiple of the invariant \(\mathbf1_I\): extension preserves the line, and a product through grade thirteen has at most one changed factor since the first changes can be at grade seven. All other factors in such a product have total grade at most six and are constant on \(I\), so multiplication preserves the line for the difference. The pool \(b^\top\mathbf1_I=0\) then kills every changed output, and \(\mathbf1_I\) is identically present at grade six in both pure flags, so all the corresponding spaces and their reverse annihilators coincide. This preserves the normalized class and clock data as well.

Two useful ways to choose \(\ell\) are:
* If the source raw is \(j_1\), its coordinate difference \(d_1=e_{j_1}-e_{e(G_1)}\) from its own earlier group representative kills \(E_{10}\). Taking a multiple of \(d_1^\top\) in (1) can set the earlier \(I\)-row's tap into \(j_1\) to zero while \(I\) still follows \(j_1\).
* If a source raw \(t\) at a newly introduced active class appears after \(j_1\), all fourteen representatives at the seven other active clocks are earlier whenever \(P_1(c_t)=0\). Evaluation at \(t\) on \(E_5\) is in their span. Indeed its active trace is \(p(c)+u q(c)\), with \(\deg p\le5,\deg q\le1\); vanishing at the two different \(u\)-values of each other clock kills \(q\) and \(p\) at seven distinct labels, hence both polynomials. This works also when \(t\) is the active live origin group: the seven other labels are then all seven proper clocks, so the same two distinct-value and degree proof holds. A resulting \(\ell\), supported there and at \(t\) with any prescribed \(t\)-coefficient, can zero the earlier \(I\)-row's tap into \(t\) while \(I\) follows \(t\).

The earlier invariant-class fold itself, separate from (1), applies to *any* genuine \(E_{10}\)-constant class with zero ordinary pool and invariant indicator when an outside raw of its clock precedes its first extra. The proof uses only these listed properties, together with \(C(2)\); it does not require that the class is inactive. Its actual causal quotient and root-product identities therefore also apply to an active zero-pool class if invariance has been established independently.

## 2. The early ordinary event leaves no late active class

Assume \(r<j_1\). If any active group \(G\) is absent by \(j_1\), \(P_1(c_G)=0\). Every other numerical label already has both groups, and at \(c_G\) the other group must have already debuted: at a proper clock a group with nonzero ordinary pool was present by \(r\), and at zero the literal origin group was first. Thus \(G\) is the unique missing active physical class, and has zero ordinary pool. This covers \(\lambda=0\) live proper peers and the live origin in either branch; in \(\lambda\ne0\) no proper active pool is zero.

If \(G\) is the terminal group, its earliest \(i\) is later than \(j_1\), and its only raws are \(i,N\). No other raw can occur after \(i\): all active classes except \(G\) already debuted, no extra other than \(N\) remains, and a new inactive singleton after \(j_1\) is excluded by §1. The vector \(A\mathbf1_G\) vanishes before \(i\). Its two values on \(i,N\) are \(a_{ii}\) and \(a_{Ni}+a_{NN}\). Since \(b_i=-b_N\ne0\) and \(b^\top(I-C)\mathbf1_G=0\), the actual \(D_1=0\) on this indicator gives
\[
 0=b_i a_{ii}+b_N(a_{Ni}+a_{NN})
   =b_N(a_{Ni}+a_{NN}-a_{ii}).
\]
Thus the indicator is genuinely invariant. Its earlier other active group at the same clock provides the outside anchor in the invariant-class fold. The resulting real order-fourteen width-nineteen tableau is impossible.

If \(G\) is not the terminal group, its only raw \(t\) is a singleton after \(j_1\) and \(b_t=0\). The only possible raws after \(t\) are \(N\) and perhaps its own earlier representative \(i\), which in that case must be inactive. All other active classes have already debuted, and no late inactive singleton can occur. \(D_1=0\) at column \(t\) gives \(a_{Nt}=a_{it}\): for \(i<t\) the second tap is zero, and for \(i>t\) the later group has ordinary pool zero (there are no more ordinary-bearing debuts), hence \(b_i=-b_N\). If \(i<t\), the actual off-diagonal column of \(t\) is already zero. If \(i>t\), both \(i,N\) belong to a late inactive invariant pair. Use the second construction in §1 to remove the common tap from \(t\), preserving the trace spaces and all weights. Now the off-diagonal column vanishes. An unweighted raw with no tap into any other row deletes, contradicting width nineteen. This excludes the only missing active group.

## 3. Early-event tail and its live weights

After \(j_1\), any raw besides \(N\) must now be the earlier inactive representative \(i\) of the terminal group. Indeed, all active groups have appeared, there is no other extra, and a late inactive singleton is impossible. If \(i>j_1\), the terminal group must lie at a private inactive clock: any active class there would have an earlier representative, and the other inactive class has an earlier representative too; a same-clock one would allow the invariant-class fold. This private placement is not itself excluded.

When it occurs, the only final raws are \(j_1,i,N\). Use the first construction of §1 to set \(a_{i,j_1}=0\). Swap the now adjacent \(i,j_1\) by the single simultaneous row/column swap. This keeps lower triangularity: the one entry that would become a later-column dependency, \(a_{i,j_1}\), was zeroed first; the other direction was zero by original chronology. Both actual weight vectors and all genuine spaces are relabeled by the same permutation, so the clock groups and ranks are preserved. Then the two extras are the literal final two raws. This replacement-plus-swap does not claim the originals were already adjacent.

In the consecutive representative the actual \(D_1=0\) in column \(j_1\) implies \(b_N a_{N,j_1}=0\) if \(b_{j_1}=0\). That would make the earlier extra an unweighted sink, which deletes to nineteen stages. Therefore \(b_{j_1}\ne0\); the modification kept both actual weights, so this also holds in the original tableau. Finally, if these two extras have the same clock \(a\), causality and \(D_1=0\) give \((D_2)_j=(1-a)^2 b_j/2\) at \(j=j_1,N\), since all \(b\)-bearing raws at and after \(j_1\) share \(a\) in the consecutive representative. The same-clock fold repairing \(j_1\) at \(N\) applies, a contradiction. Their clocks must be distinct, in both ordinary-mark branches.

## 4. Late-event tail and its actual nonzero terminal tap

Assume \(j_1<r\). The late clock-one theorem gives \(\tau\ne1,a\). Causality makes \(P_1(\tau)=0\), so any absent active group by \(j_1\) has clock \(\tau\). If both groups at \(\tau\) were absent, the pure comparison part of the terminal-chronology theorem would force \(\tau=1\) at exact Lobatto. Therefore the only missing active group is \(G_r\), with its other peer already present. Since there is no fresh inactive singleton after \(j_1\) and only \(N\) as another extra, the only possible raw after \(j_1\) besides \(r,N\) is a late inactive terminal representative \(i\). If present it is at a private inactive clock: all other active clocks already have earlier groups, \(a\ne\tau\), and the other inactive class debuted earlier; any same-clock earlier one would give the invariant-class fold.

Such an \(i\) can be moved before \(j_1\) after at most two changes of type (1). If \(i>r\), the second construction in §1 at source \(r\) zeros \(a_{ir}\) with \(I\) still later. Swap adjacent \(i,r\) only after the zero is paid. The terminal tap into \(r\) has become \(a_{Nr}-a_{ir}\) from the original pair; both rows were changed by the same amount and the earlier source now cannot tap \(r\). If \(i\) now lies between \(j_1,r\), use the first construction in §1 at source \(j_1\) and swap the adjacent pair after its offending tap is zero. That change is supported no later than \(j_1\), so it does not change the terminal tap into \(r\). It follows that the closing block is \(j_1,r,N\), with trace spaces and original order preserved under the transformations. The source exact last-column moments in the late clock-one proof, valid at all \(\tau\ne a\), give the nonzero stated tap. The terminal pair's original difference tap, not necessarily the original individual terminal tap, is what the normal form preserves.

If \(a=1\) and \(c_{j_1}=\tau\), the actual \(D_2=0\) from terminal chronology and the nonzero actual \(b_r=B_r\) provide a valid same-clock fold deleting \(j_1\) and repairing at the later row \(r\). This would produce width nineteen. Thus in the terminal-one subcase the last proper group clock differs from both extra clocks.

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-complete-late-clock-one-exclusion	52f1e9aef8e10f5919ddeda4a2ca3c3463c2910dc6d31f5311f2978f2a0d8432
dirk14-width-twenty-low-nineteen-ranktwo-late-inactive-physical-fold	07926afc707bdb48c9befda35091eed47efc15e786ba169429863db30f16d432
dirk14-width-twenty-low-nineteen-ranktwo-same-clock-surplus-actual-fold	73cbc6ebe4c8f0d02be84b3001bfb8a9d78968448480274f8207ed8399239955
dirk14-width-twenty-low-nineteen-ranktwo-surplus-slopes-and-terminal-chronology	5016a509e6fa75b2afb12a1e213aaa813a9c4050c495d42e9a28038f793fe71d
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-nineteen-original-complete-audit	43323ed1cf99d86771d62780df39e71ddb2169d1225ed95905495074c63124ff

No numerical or Lean execution is needed for this written proof.
