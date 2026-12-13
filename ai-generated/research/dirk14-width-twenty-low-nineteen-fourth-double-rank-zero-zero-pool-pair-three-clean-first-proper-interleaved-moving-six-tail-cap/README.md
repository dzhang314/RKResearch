# An interleaved moving last clean requires six strict tail rows

**Theorem.** Take the original real ordinary twenty-stage DIRK14 tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double and exactly three actual weighted exterior cleans including the literal origin. Assume the physical order \(i<a<t<j\), with the two pole raws \(i,j\) and the two proper cleans \(a,t\), and \(\Lambda\ne0\) and numerical \(t\ne1\). Then at least six physical raws are strictly after \(t\); equivalently its physical index is at most fourteen. If there are exactly six, their taps in the actual column of \(t\) satisfy the nonzero signed barycentric formula below, and in particular \(A_{j,t}\ne0\). This is a tail restriction, not an exclusion of the six-raw tail, any longer tail, a different exterior allocation, or unrestricted width twenty.

## 1. The actual transpose moments kill a tail of at most five

Use the actual \(\xi\) and \(R=\operatorname{supp}\xi\) of [the three-clean chronology](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md). The only raws outside \(R\) are the literal exterior origin \(O\), the true pure axis \(s\), and the two proper cleans. The axis \(s\) physically precedes both proper cleans: the hidden nonzero original cubic \(g=Ac^{\odot2}-c^{\odot3}/3\) is supported only on this axis by [the common hidden flag, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds). At the first actual nonzero clock \(d\), true \(C(2)\) implies diagonal \(d/2\) and \(g=d^3/6\ne0\) there, proving it is \(s\). Thus every physical raw strictly after \(t\) is in \(R\), with nonzero \(\xi\)-entry. Those tail clocks are pairwise distinct: the only repeated class within \(R\) is the pole pair, and just \(j\) lies after \(t\). An actual extra \(R\) origin if present in the tail is simply one of these distinct clocks. Repeats with an exterior clock do not add another tail raw of that clock.

The exact cyclic bands \(M_5=\xi\mathcal P_4(C),\ M_6=\xi\mathcal P_5(C)\) and \(A^\mathsf{T}M_5\subset M_6\) show for the original actual column of \(t\) that
\[
               \sum_{\ell>t}\xi_\ell A_{\ell,t} c_\ell^k=0,\qquad 0\le k\le4 ,
\tag{1}
\]
where \(\ell>t\) is physical order. Indeed the \(t\) coordinate of the transposed advance is zero since \(\xi_t=0\), its diagonal term also has zero input, and earlier inputs cannot contribute. There is no ordinary weight in (1). With at most five tail raws, the distinct-clock Vandermonde matrix has full column rank, and all actual later taps \(A_{\ell,t}\) are zero.

## 2. Why zero actual later taps give the already rejected reverse numerical operands

Let \(P\) be the true monic complementary quartic and \(h=b\odot P(c)-\xi T_3(C)\) the original grade-four reverse contrast. As in [the after-both reverse-mask proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-mask-design/README.md#1-actual-reversed-commutator-and-the-two-masks), its scalar model is \(P\) modulo \(M_4\), its support is only the genuinely weighted clean and pole raws, its actual \(t\) entry is \(h_t=b_tP(t)\ne0\), and for \(\mathcal B=A^\mathsf{T}\), \(D=I-C\) one has \((D\mathcal B-\mathcal BD-\mathcal B^2)h\in M_6\). This grade statement is independent of physical placement and follows by the two exact scalar reverse advances, scalar integration by parts, and true \(M_4,M_5,M_6\) steps. The \(M_6\) error is zero at the actual clean.

If all later taps in column \(t\) vanish, the \(t\) row of \(\mathcal B\) has just its possible diagonal \(\delta_t=A_{tt}\). It follows on **every** vector, including \(\mathcal B h\), that this row reads only its own input. Thus the commutator has actual value \(-\delta_t^2 h_t\) at \(t\); hence \(\delta_t=0\). Both reverse advances of \(h\) and \(Dh\) at \(t\) vanish, with their exact scalar models \(\mathcal J P(t),\mathcal J[(1-x)P](t)\) after division by the actual \(b_t\ne0\), where \(\mathcal J q(x)=\int_x^1 q\). The crucial support difference is that \(h_j\ne0\) is allowed **after** \(t\); its numerical effect is suppressed by the full actual zero column, not by dropping \(j\) or its possible earlier advances.

These are exactly the two numerical integrals rejected by [the degree-120 reverse norms and p131 receipt](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-reverse-after-both-nonterminal-complete/README.md). The transfer uses only the same nominal \(H-\Lambda L_7\) profile, the distinct omitted \(a,\rho\) labels, \(H(t)\ne0\), and the paid \(1-t\ne0\) to normalize the integrals. The norm construction counts all fifteen unordered pairs, so it is not tied to physical root order. Its characteristic-zero coprimality consequence uses only the fixed full-degree unit leaders and the already checked receipt. Thus the two integrals cannot vanish here even though their original derivation there used a different chronology. Zero actual later taps in column \(t\) are impossible, and the preceding Vandermonde proves the claimed lower count of six.

## 3. The exact six-raw tail

With exactly six tail raws let \(\Omega(X)=\prod_{\ell>t}(X-c_\ell)\). The rank-five moment matrix in (1) has a one-dimensional nullspace, spanned by \(1/\Omega'(c_\ell)\): the evaluations of polynomials of degree at most four have zero degree-five interpolation coefficient, as the Lagrange formula shows. Therefore
\[
          \xi_\ell A_{\ell,t}=\frac{\gamma}{\Omega'(c_\ell)}
                    \quad(\ell>t)
\]
with \(\gamma\ne0\), since the zero actual tail is impossible by §2. In particular \(A_{j,t}\ne0\). Equivalently the next actual reverse moment \((A^\mathsf{T}(\xi\odot c^{\odot5}))_t=\gamma\) is nonzero, since the degree-five interpolation coefficient of \(X^5\) is one. There is no conclusion that this reverse moment belongs to \(M_6\).

One exact scalar form of the live pole tap follows from the original reverse reads. For \(h\) the only strictly later support than \(t\) is \(j\). For \((C-\rho I)h\) that support is killed and its reverse error is still zero at \(t\). Thus, respectively,
\[
 b_t\mathcal J P(t)=\delta_t b_tP(t)+A_{j,t}b_jP(\rho),\qquad
 b_t\mathcal J[(x-\rho)P](t)=\delta_t b_t(t-\rho)P(t).
\]
Their combination gives \(b_t\mathcal J[(t-x)P](t)=(t-\rho)A_{j,t}b_jP(\rho)\ne0\) in this six-tail case, since the original ordinary \(b_j\ne0\). No weight sign is assumed. The barycentric profile and nonzero read restrict exactly this count; no longer-tail profile or new arithmetic is asserted.
