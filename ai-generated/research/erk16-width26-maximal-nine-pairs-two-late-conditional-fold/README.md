# Conditional compression of the same-clock two-late silent pair

This is a source-only refinement of the [two-late survivor](../erk16-width26-maximal-nine-pairs-second-debut-two-silent-axes/README.md). It does not address the one-late case. It neither excludes the full width-26 chart nor changes the unrestricted real bound.

## 1. Original support and the first possible profile difference

Use the exact same maximal-midpoint width-26 ingress as the cited theorem: real, strictly explicit, rooted order sixteen, nine quadratic-seed labels on eighteen physical sites, \(r=8\) with pooled-dead origin pair or \(r=9\) without terminal overlap. There are exactly two silent offseed rows after the second distinct nonzero seed opening. Write them as \(j<k\), with \(c_j=c_k=\delta\) and \(b_j=b_k=0\).

Write \(F_g,E_g\) for the actual pure and full spaces at rooted grade \(g=|\tau|-1\). The earlier theorem pays the original seven-dimensional silent coordinate space \(G=F_5+CF_5+C^2F_5\subset F_7\), and its functional \(\ell\ne0\) annihilating \(W_6=F_5+CF_5\). Set \(r_j=\ell(e_j)\ne0\), \(r_k=\ell(e_k)\ne0\), \(s=r_j+r_k\), and
\[
                v=r_k e_j-r_j e_k,\qquad K=\mathbb R v.
\]
Then \(K\subset F_5\), \(Av=0\) and both original columns \(Ae_j,Ae_k\) are nonzero. Both columns vanish at **every** row at or before \(k\): this is strictness for \(Ae_k\), and the full proportional-column identity for \(Ae_j\). In particular there is no \(j\)-to-\(k\) tap.

Let \(m\) be the least rooted grade where the actual \(j,k\) profiles differ. It satisfies \(2\le m\le5\), even when \(s=0\). Equal clocks give agreement in grades zero and one. The contrast \(\Delta=e_j^{\mathsf T}-e_k^{\mathsf T}\) satisfies \(\Delta C=\delta\Delta\); if it vanished on \(F_5\), it would also vanish on \(F_5+CF_5+C^2F_5=G\), which contains \(e_j,e_k\). The nominal scalar profiles on the pair agree, so a pure-space contrast really implies a rooted profile contrast of the same or lower grade.

Every first difference is visible in a unary-root profile. A nonunary product with total grade \(m\) uses at least two child advances of positive grade strictly below \(m\); each already agrees. Equivalently, with \(L=e_j^{\mathsf T}A-e_k^{\mathsf T}A\), \(m\) is the first \(g\ge2\) such that \(L E_{g-1}\ne0\). In particular:
* \(m=2\) exactly when \(Lc\ne0\).
* After \(Lc=0\), \(m=3\) exactly when at least one of \(L(c^2)\) and \(L(Ac)\) is nonzero.
* If these also vanish, \(m=4\) exactly when \(L\) does not kill the four original size-four columns \(c^3,C Ac,A(c^2),A^2c\). If it does, \(m=5\).

Powers of vectors here and below are entrywise unless a matrix is explicitly being powered.

## 2. A genuinely strict reduced tableau

Retain the original row order except for omitting \(j\); use \(k\) as the synthetic slot. Every other row remains a coordinate read. There are two allowable definitions of the map \(Q:\mathbb R^{26}\to\mathbb R^{25}\).

1. **Nonzero total, \(s\ne0\):** on the synthetic slot set
   \[
       (Qz)_k=\alpha z_j+\beta z_k,\qquad
       \alpha=r_j/s,\quad\beta=r_k/s,\quad \alpha+\beta=1 .
   \]
   No signs are imposed on \(\alpha,\beta\).
2. **Zero total, \(s=0\), with a retained anchor:** require an actual retained row \(h<k\), \(h\ne j\), with \(c_h=\delta\). It is allowed that \(j<h<k\). On the synthetic slot set
   \[
                       (Qz)_k=z_h+z_j-z_k .
   \]
   Thus an actual \(\delta=0\) always permits the literal origin as anchor. No anchor is assumed in the general zero-total case.

Both maps preserve the constant and satisfy \(\ker Q=K\). In the first take a right inverse \(P\) by setting omitted entry \(j\) to zero, entry \(k\) to \(z_k/\beta\), and the other entries to their retained values. In the second take \(P\) with \(j\) zero and \(k=z_h-z_k\), again preserving the other entries. Set \(A'=QAP\). Since \(AK=0\) and \(I-PQ\) takes values in \(K\), one has \(A'Q=QA\). For each original row at or before \(k\), the columns \(j,k\) both vanish, so the substitution cannot introduce an incoming forward or diagonal tap into an earlier retained row. At the synthetic row, the stated combinations use only actual rows indexed at or before \(k\), all with zero \(j,k\) entries; every remaining donor used in those rows is earlier than \(k\). In the anchor case \(h<k\) is used exactly here, and even an intervening \(h\) has no tap from the deleted \(j\). At every row later than \(k\), any substituted donor \(k\) or \(h\) is already earlier. Thus \(A'\) is strictly lower triangular in the stated physical order. Also \(A'\mathbf1=Q c\), with the synthetic clock \(\delta\) and all other retained clocks unchanged.

Use \(b'\) equal to the retained original weights, including \(b'_k=0\). Precisely
\[
                             b'^{\mathsf T}Q=b^{\mathsf T}.
\]
The anchor's weight is unchanged in the zero-total case: the only non-coordinate read is at the zero-weight \(k\). This is an actual 25-stage RK tableau; the next argument supplies its order only under the stated grades.

## 3. Propagating nonlinear defects through the full order budget

Let \(e'_k\) be the synthetic coordinate vector. In either reduction it is a nonzero multiple of \(Qe_j\), so \(e'_k\in QF_7\). For any finite family of original vectors, projecting their componentwise product versus taking the product of their projections produces a discrepancy supported only on \(e'_k\).

We use the following direct grade argument. Suppose \(e'_k\in QF_R\) and original stage-product discrepancies vanish for all rooted grades \(g<R\), when evaluated on the original child advance vectors \(A\Phi_{\tau_\nu}(A)\). Then in every \(g\le15\),
\[
           \Phi_\tau(A')-Q\Phi_\tau(A)\ \in\ QF_g,
\]
and this difference is exactly zero for \(g<R\). The leaf is exact since \(Q\mathbf 1=\mathbf1\). For child \(\tau_\nu\) put \(g_\nu=|\tau_\nu|\). Its already propagated difference advances under \(A'Q=QA\) to a vector of \(QF_{g_\nu}\); its unperturbed advanced value is in \(Q E_{g_\nu}\). The root grade is \(g=\sum_\nu g_\nu\). Below \(R\) there are no child errors or projection discrepancies. At or above \(R\), expand the product of the advanced values plus the advanced errors. Each term with at least one error factor is the product of projections of original vectors in the indicated grades, with at least one pure factor. Their original product belongs to \(F_g\) by the actual rooted product law \(F_i\odot E_j\subset F_{i+j}\) (iterate for every factor). The difference between its projection and the product of projections is supported on \(e'_k\in QF_R\subset QF_g\). This argument permits two or more propagated errors in the same product and does not assume they are absent in the order window. The term with no propagated error differs from the projection of the original root product only on \(e'_k\), again in \(QF_g\) at and above \(R\). This completes the induction. Since \(b^{\mathsf T}F_g=0\) for \(g\le15\) by the original rooted order conditions, the exact output relation \(b'^{\mathsf T}Q=b^{\mathsf T}\) kills **every** resulting output difference through rooted size sixteen.

For the nonzero-total map, denote original advanced child values on the pair by \(x_\nu,y_\nu\). The local discrepancy is
\[
  \prod_\nu\bigl(\alpha x_\nu+\beta y_\nu\bigr)
                    -\alpha\prod_\nu x_\nu-\beta\prod_\nu y_\nu .
\]
Writing \(x_\nu=y_\nu+d_\nu\), the constant and each linear-in-\(d\) term cancel. A nonzero term needs at least two nonzero \(d_\nu\)'s, each of advanced child grade at least \(m\). Thus the first possible synthetic defect is at grade \(2m\). With the paid \(e'_k\in QF_7\), \(m\ge4\) suffices. Independently, if \(K\subset F_m\), then \(v^{\odot2}\in F_{2m}\) and
\[
             Q(v^{\odot2})=r_j r_k e'_k\ne0 .
\]
Thus \(e'_k\in QF_{2m}\), so that premise also suffices even when \(2m<7\) (take \(R=2m\)). This conclusion does not assume the variance coefficient is positive. Therefore in the real width-26 survivor with \(s\ne0\), necessarily \(m\in\{2,3\}\) and \(K\not\subset F_m\).

For the zero-total map with anchor, let \(u_\nu\) be its corresponding original advance at row \(h\). Let \(q\) be the first rooted grade on which rows \(h,k\) differ, with \(q=+\infty\) if none; the actual same clock ensures \(q\ge2\). The local discrepancy is
\[
          \prod_\nu(u_\nu+d_\nu)-\prod_\nu u_\nu
                           -\prod_\nu(y_\nu+d_\nu)+\prod_\nu y_\nu .
\]
For any nonempty subset of \(d\)-factors, its coefficient is the difference of products of \(u_\nu\) and \(y_\nu\) on the complementary positions. A nonzero term must therefore use at least one factor \(d_\nu\ne0\) at grade at least \(m\) and a different position with \(u_\mu\ne y_\mu\) at grade at least \(q\). Its grade is at least \(m+q\). If \(m+q\ge7\), the paid \(e'_k\in QF_7\) gives full order sixteen as above. In particular \(m=5\) is impossible wherever the zero-total case has an earlier same-clock anchor. No division by \(s\) occurs in this case.

In each successful fold the existing real floor of 26 contradicts the resulting actual strictly explicit order-sixteen width-25 tableau.

## 4. Why unanchored zero-total cancellation is not a direct clone

When \(s=0\), \(Ae_j=-Ae_k\). With \(R\) now the **coordinate restriction deleting both** rows and \(\widehat A\) the literal retained submatrix, the exact identity is
\[
    RA z=\widehat A Rz + R A e_j\, (z_j-z_k).
\]
For all rooted grades through \(m\), the retained stage profiles agree after this direct deletion: every strict child input has grade below \(m\), so its actual pair contrast is zero, and induction preserves the other inputs. Choose an actual tree \(\tau\) of first differing grade \(m\). Its unary-root extension has a genuine grade-\((m+1)\) retained stage discrepancy
\[
                   -R A e_j\,(\Phi_\tau(j)-\Phi_\tau(k))\ne0 ,
\]
taking reduced minus original. Indeed \(A e_j\ne0\) and is supported strictly after \(k\), so no nonzero coordinate of it was deleted. This is a stage statement, not a failure of the scalar output order at that grade: \(A e_j\in F_8\) and hence its first scalar output contribution is annihilated by \(b\). The computation does not settle all later output effects. In particular, neither opposite-sign cancellation alone nor the pair's equality of clocks supplies a zero-total fold without the additional actual anchor or another proof.
