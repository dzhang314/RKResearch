# Five late seeds still force causal relocation in the last fifteen-seed silent chart

Use the [original rank-one fourth-surplus mixed or divided remainder](../erk16-real-rank-seven-high-offseed-fifteen-mixed-divided-one-live-rank-one-fourth/README.md). In particular the original width is 26, order 16, \(f_8=10\), zero first reflected seed, true \(\dim L_6=7\), with fifteen distinct original seed clocks. There is one original living support \(p\) and two original silent supported sites at clock \(\xi\). Let \(t\) be the later supported silent index. Any such tableau must have **at least six original quadratic seed sites later than \(t\)**. In the four-living case the one quotient clock \(\zeta\) of the actual \(S_0/K_6\) must also differ from \(\xi\). These are necessary conditions on the remaining original chart, not a complete exclusion.

## 1. The late seed vectors have five exact common moments

The [latest-supported-silent exclusion](../erk16-real-rank-seven-high-offseed-fifteen-latest-silent-excluded/README.md) gives \(p>t\); there can still be original seeded support later than \(p\). Let \(I\) denote the original seed sites strictly later than \(t\), and assume \(\#I\le5\). For each original offseed column \(j\ge t\), put
\[
                         U_j=(d_i a_{ij})_{i\in I}.
\]
The actual reverse words \(N(C^k\mathbf d)\) lie in \(L_{k+2}\subset P\) for \(0\le k\le4\), since \(\mathbf d\in L_1\) and each mark or transpose raises the true reverse grade by one. Their offseed parts are \(\lambda_k\mathbf h_{\rm off}\), with \(\lambda_k\) independent of the row index. All possible seed sources into any \(j\ge t\) lie in \(I\) by strictness (automatically filling any later missing indices with zero), so
\[
                         \sum_{i\in I} c_i^k(U_j)_i=\lambda_k h_j
                              \qquad(0\le k\le4).
\]
The five rows on at most five distinct original clocks are injective. At every original outside column \(j\) between \(t\) and \(p\), this gives \(U_j=0\). At the supported sites \(t,p\), with nonzero \(h_t,h_p\), it gives the actual vector identity
\[
                                  U_t/h_t=U_p/h_p .
\]
No division by a clock or a pooled weight is used.

At \(t,p\) the normalized **seeded-input contributions** to \(N\mathbf h\) are therefore equal: each is the same linear form on those normalized vectors, with coefficients \(h_i/d_i\) on the original \(I\). This does not require the seeded restriction of \(\mathbf h\) to be clock-local. Also \(N\mathbf h\in L_5\subset P\) has the same normalized full offseed value at \(t\) and \(p\). At \(p\) its only possible sources are seeded. At \(t\) its only later supported offseed source is \(p\). Subtraction therefore gives \(h_p a_{pt}=0\), or \(a_{pt}=0\). At an outside offseed column \(t<j<p\), all seeded input taps vanish by \(U_j=0\) and nonzero \(d_i\). The full offseed \(N\mathbf h\) entry vanishes there as \(h_j=0\); hence \(a_{pj}=0\) there as well. In particular the row of \(p\) reads none of the original offseed indices it would pass if moved just after \(t\).

## 2. Earn the corrected read and dispose of the short chronology

As in the [exact corrected reads](../erk16-real-rank-seven-high-offseed-fifteen-pure-silent-support-closed/README.md#2-correct-the-causal-living-reads-when-the-supported-silent-part-factors), if the original rank-five sixth kernel contains the supported silent \(h\)-null subspace, the actual living row taps on the supported silent sites are proportional to \(\mathbf h\), say \(a_{ij}=\gamma_i h_j\). For \(i\le t\) we have \(\gamma_i=0\) by the literal tap at \(t\); the identity \(a_{pt}=0\) likewise gives \(\gamma_p=0\). Correct the \(p\)-column on original living rows by \(B_{ip}=a_{ip}-h_p\gamma_i\), leaving other columns unchanged. The new original identities above show that placing \(p\) just after \(t\) gives a strictly causal matrix of scalar living reads.

Although \(\mathbf h\) now has a seeded part, the actual input \(J(\mathbf c)-w\) from a true fifth lift is seed-zero; its supported silent contraction is therefore still exactly \(-h_pJ(\xi)\). The same original marking shows the forward correction is exact. For a needed degree-at-most-six \(G=JR\), subtract its original fitted signed row in \(D_5\). That residual input is supported on the originally living offseed set. At a supported silent column, the original reflected discrepancy has value \(h_j\sum_{i\in L}b_iG(c_i)\gamma_i\); this is its exact \(\mathbf h\) coefficient in \(P\). Subtracting that coefficient at the original site \(p\) gives precisely the same corrected transpose. None of these formulas claim full order or a new original stage ordering.

The [five-clock and four-clock exits](../erk16-real-rank-seven-high-offseed-fifteen-pure-silent-support-closed/README.md#3-use-the-original-four-clock-recurrences-or-five-clock-lower-exits) now use the same actual trace, primitive, and original higher pairing data. At five clocks \(K_6=S_0\) so the support factorization is earned and no silent mode remains; the original nonsilent outside origin persists under relocation. At four clocks, if \(\zeta\ne\xi\), the true \(\xi\)-eigenvectors in \(S_0\) lie in \(K_6\), giving the same supported factorization and leaving just the mode \(\zeta\). An actual outside silent origin is the zero-clock mode with the same original marked inputs. Original nonsilent outside origins use the fixed one-mode tests on the corrected chronology; the original \(E_7/F_8\) and \(E_6/F_9\) probes still pair on the original living values. A literal origin in the support gives \(\xi=0\) and \(\zeta=0\), directly contradicting the fixed first port.

If \(\zeta=\xi\) at four clocks, the diagonalizable quotient \(S/K_6\) is scalar of clock \(\xi\). All original living reads have just a single geometric silent mode in the **original** causal order; no relocation or short-seed hypothesis is needed for this step. An actual nonsilent outside origin uses the earlier fixed one-mode test. An actual silent origin, inside or outside support, forces that common clock to be zero, and gives a fixed first stop. Thus \(\zeta=\xi\) is impossible independently of the late count. The other exits above prove the claimed lower bound of six later original seed sites.
