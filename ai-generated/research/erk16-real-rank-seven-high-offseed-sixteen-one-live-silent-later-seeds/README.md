# Later seed taps constrain the mixed and divided one-live septic cases

Consider the [sixteen-seed rank-seven septic one-live supported-silent residue](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-septic-residue/README.md), now with mixed localized or divided extra \(\mathbf h\). The original sixteen quadratic seed clocks are distinct. Let \(p\) be the sole originally living offseed support site of the extra, and \(t\) its last original supported silent site; their common numerical clock is \(\xi\). A survivor must have \(p>t\) and at least six original seed sites **later than** \(t\). In the mixed localized case its unique original seed site \(s\) in the extra support must also satisfy \(s>t\). These are necessary chronological restrictions, not exclusions of all mixed or divided cases.

## 1. Genuine backward support, with all later seed taps included

Original ranks, notation and the clock modes are as in the [original chronology proof](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-septic-chronology/README.md). On the supported silent clock block a living row has coefficients \(A_{ij}=\gamma_i h_j\). This is direct when the silent kernel is the full \(\mathbf h\)-hyperplane at five living sites; at four living sites first discard the already prohibited equal-mode case and use that the actual other silent quotient clock \(\zeta\) is different from \(\xi\), so the \(\xi\)-block hyperplane belongs to that kernel. Original strictness gives \(\gamma_i=0\) for \(i\le t\).

If \(p<t\), the [corrected living read](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-pure-relocation/README.md)
\[
                         B_{ij}=A_{ij}\ (j\ne p),\qquad
                         B_{ip}=A_{ip}-h_p\gamma_i
\]
is already causal. The seed part of \(\mathbf h\) is irrelevant to that read calculation: its input \(J(\mathbf c)-\mathbf w\) from an actual pure lift is zero on all seeds, so the true \(\mathbf h\)-pair is the same signed relation on the original living support and the silent part. The original reflected correction is likewise unchanged because its true seeded contribution is subtracted before taking the supported silent read. We justify below the full scalar consequence of this causality, including literal silent origin. First consider \(p>t\).

Let \(\mathbf d\) be the true original quadratic seed row. The five actual rows
\[
                        N C^k\mathbf d\in P,\qquad 0\le k\le4
\tag{1}
\]
are paid by \(D_5\subset L_5\) and \(N L_5\subset L_6=P\). Also \(N\mathbf h\in P\) by its [early surplus grade](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands). An original offseed read of any of these rows is a scalar multiple of \(h_j\), since the remaining row is in \(D_6\), supported on the original seed sites.

Suppose at most five original physical seed sites follow \(t\).

* For any original living index \(j\) strictly between \(t,p\), the five reads (1) are zero at \(j\), which is outside the original support of \(\mathbf h\). These are the actual equations
\[
                     \sum_{\substack{i>j\\ i\ {\rm seed}}}
                                  d_i c_i^k A_{ij}=0,\qquad 0\le k\le4 .
\]
At most five distinct original seed clocks occur, each with nonzero \(d_i\). Vandermonde gives \(A_{ij}=0\) for every such seed \(i\). The genuine \(N\mathbf h\) read at \(j\) then consists only of \(h_p A_{pj}\), since all supported silent positions are at or before \(t\). It is zero, so \(A_{pj}=0\).
* At \(t,p\), divide the corresponding offseed reads of each original row in (1) by \(h_t,h_p\), both nonzero, and subtract. This gives
\[
                    \sum_{\substack{i>t\\ i\ {\rm seed}}} d_i c_i^k
                      \left(A_{it}/h_t-A_{ip}/h_p\right)=0
                           \qquad(0\le k\le4).
\]
The terms with \(i\le p\) in the second coefficient are zero by actual strictness, so the comparison includes exactly the correct later seed union. Vandermonde shows the two normalized taps agree individually at all these seed rows. Apply the same normalized comparison to the original \(N\mathbf h\). **Every seed summand now cancels**, including in the divided case where the seeded support need not be localized. The only remaining offseed difference is \(h_p A_{pt}/h_t\). It vanishes, so (the supported silent coefficient in the living row) \(\gamma_p=A_{pt}/h_t=0\).

There is a second sufficient route in mixed localization: because the sixteen seed clocks are distinct, there is one original seed support \(s\) at \(\xi\). If \(s\le t\), there are no later seed summands in \(N\mathbf h\) at \(t,p\) or any \(j\) between them. The actual \(N\mathbf h\) read at \(p\) is zero, so its offseed coefficient vanishes; hence the reads at \(j\) and \(t\) give \(A_{pj}=A_{pt}=0\) directly. This does not require a bound on the number of later unsupported seed sites.

Thus in either justified case the correction \(B\) is strictly causal after moving the living read \(p\) just after the original silent physical index \(t\): it has no diagonal correction, its own row reads none of the crossed living indices, and only after \(t\) can a corrected column tap be nonzero. This is only a scalar read order, not a move of the original tableau or its data.

## 2. The exact scalar consequences, including the literal silent origin

The scalar contradiction after such a causal correction is exactly the one in the [relocation proof](../erk16-real-rank-seven-high-offseed-sixteen-one-live-silent-pure-relocation/README.md), whose remaining use of purity was only to earn the relocation (now checked by (1) or by the localized seed position). To make the transfer explicit:

* The true \(J\) seed fit of degree at most two still gives the original formula for the seeded part of \(RJ\). Upon subtracting its exact \(N\)-advance, the degree-at-most-six reflected primitive residual belongs to \(P\). Evaluating it at the original supported silent \(t\), with \(\gamma_i h_t\) its actual taps from living recipients, identifies the signed extra coefficient. At the original living support \(p\), the corresponding correction is exactly the one \(B_{ip}\), and all other living reads are unchanged. Thus the original transpose formula (2) of the relocation proof holds at every living column, not just at a later singleton. In particular the last corrected nonunit living receiver pays the genuine \((1-X)J\) right stop, including when that receiver is \(p\) of clock zero. Division is by its actual nonzero ordinary weight.
* All forward higher-error pairings still use the genuine original \(E_7\) probes \(\mathbf f,C\mathbf f,C^2\mathbf f\) for \(F_8\), and genuine \(E_6\) probes \(\mathbf f,C\mathbf f\) for \(F_9\), with \(\mathbf f=J(\mathbf c)-\mathbf w\) from the actual fifth lift. Their original living values are \(c_i^jJ(c_i)\) and \(\mathbf f\) is zero on the seeds. Thus the non-pure extra's seed restriction contributes nothing to the corrected forward formula or to these original pairings.
* At four living sites, the other silent mode \(\zeta\) and the actual anchors are exactly those of the relocation proof: for literal seeded or living origin, the fixed upper scalar contradiction applies; for literal silent origin outside support, the single remaining mode is killed by \(X\) in the upper silent-origin case; for a literal silent origin in support, either the true quiet \(J,XJ\) errors at numerical zero pay the raw anchor, or the last corrected nonunit zero pays its impossible fixed right primitive. The supported \(p\) is never equated to the original silent origin.
* At five living sites, the remaining silent reads are quiet. Again a literal seeded or living origin gives the complete old lower scalar contradiction. For literal silent origin in the support, the corrected numerical zero is \(p\). If at most two earlier nonzero clocks precede it in the corrected order, its two quiet low forward errors force their coefficients to vanish by Vandermonde; this pays the actual higher-order raw anchor. Otherwise \(p\) is last corrected nonunit, and the exact scalar data are those of the [four-stop pencil](../erk16-real-rank-seven-high-offseed-sixteen-pure-silent-origin-excluded/README.md): the first corrected \(a\) pays both \(J,XJ\) stops, the second \(c\) pays \((X-a)J\), and \(p\) pays the right \((1-X)J\) stop. Their exact rational elimination uses no original extra support condition once those four stops and the hull have been paid.

Consequently every case with a causal correction established above is excluded. The literal chronology conditions \(p>t\), at least six later original seed sites, and in mixed localization \(s>t\), are therefore necessary. The mixed/divided later-seeded complement and the unrestricted real width remain open.
