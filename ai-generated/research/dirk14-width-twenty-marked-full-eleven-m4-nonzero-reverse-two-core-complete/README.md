# Full-eleven M4-double: exclusion of every rank-two reverse core by a sixth-row obstruction

**Scoped theorem.** There is no real ordinary lower-triangular order-fourteen tableau of width twenty with the original rank tuple
\[
             (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
and a two-dimensional maximal clock-invariant reverse core in \(M_6=\operatorname{Ann}E_7\). This excludes the entire two-core branch, independently of the numerical \(q\)-pools, \(C(2)\), or forward invariant ranks.

The new argument uses the true scalar and marked primitive laws at the sixth retained numerical row. In particular, neither a fixed mesh nor any polynomial elimination in the unknown clocks is needed.

## 1. The same five-row reduction without a zero-pool hypothesis

Use the [actual nonzero-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md). Grades are rooted-tree order minus one. In reverse physical chronology, let \(Y\) be the diagonal matrix of reflected clocks \(1-c_i\), \(N\) the reversed transpose of \(A\), and \(v\) the reversed ordinary weights. The genuine core \(U\) has dimension two; the escaping head is \(q\). The actual terminal-zero bands are
\[
 M_3\subset U,\quad M_4=U+\mathbb R q,\quad
 M_5=U+q\mathcal P_1,\quad M_6=U+q\mathcal P_2,\quad
 M_7^0=U+q\mathcal P_3.
\]
The polynomials in these expressions act by the corresponding diagonal powers of \(Y\). The actual literal reverse origin has clock zero, nonzero scalar base and a zero matrix row.

Project causally along the clock-local core \(U\), as in §§2–6 of the [two-core zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-zero-complete/README.md). Write \(T,\beta,W\) for the projected triangular matrix, scalar base, and head; \(Jp(x)=\int_0^x p(t)\,dt\). All local eliminated core vectors have zero sum, so the scalar summation moments in the first quotient remain the exact moments through degree thirteen. There are at least seven distinct nonzero numerical labels with nonzero scalar base: otherwise \(x\prod_{\xi\ne0}(x-\xi)^2\), with the product over those labels, has degree at most thirteen and vanishes at every base-live label, contrary to its positive integral.

The genuine scalar primitive discrepancies and the marked advances, including the projection correction in \(M_5/U=W\mathcal P_1\), give exactly
\[
\begin{array}{c|ccc}
 \deg p\le &4&5&6\\ \hline
 T(\beta p)-\beta Jp\ \text{ lies in}&W\mathcal P_1&W\mathcal P_2&W\mathcal P_3
\end{array}
 \qquad T(W x^j)\in W\mathcal P_{j+1}\qquad (j=0,1,2).
\tag{1}
\]
The notation is coordinatewise multiplication by the indicated clock polynomial. As in §2 of the cited five-row argument, retain at each clock the earliest linearly independent pairs \((\beta_i,W_i)\), reconstructing all omitted pairs from earlier ones at that same clock. This is a causal linear compression, preserving (1), not a claim of nonlinear order preservation. Restrict to the anchored scalar inputs \(p(0)=0\); remove zero-clock, zero-head rows and retain at most one zero-clock, nonzero-head row, reconstructing all later such zero-clock rows from its head. The tested anchored scalar and marked inputs and outputs obey this reconstruction. All seven or more distinct nonzero base-live labels remain represented.

Thus all premises of §§2–6 of the cited proof up to its moving-mesh exclusion are paid here **without its §1 mesh statement**: the primitive and marked laws (1), the independent local pair trace, at most one active zero, the existence of at least seven distinct nonzero base-live labels, and actual lower triangularity. Its §3 two-site determinant and three-site Gram exclude interruptions before the third proper base-live debut; §4 pays the fourth and fifth diagonals; §5 excludes any fresh live-head fifth; §6's divided-difference argument forces the fifth to repeat the fourth at a nonzero clock. None of these steps uses the numerical mesh restriction, the sign of a raw coefficient, or the value of a pooled head. In particular the first four retained clocks \(x_1,x_2,x_3,x_4=z\) are distinct and nonzero, with live heads, the first three have nonzero bases, and the fifth clock is \(z\) with an independent local pair. Both fourth and fifth diagonals are zero.

Normalize the heads of the first four rows to one by a diagonal similarity commuting with \(Y\). Write \(\rho_i=x_i\beta_i\) for \(i=1,\ldots,4\). If \(\delta_4\) denotes the highest divided difference at those four distinct clocks, the actual fifth scalar contrast, equation (7) of that section, gives
\[
 \delta_4(x^j\rho)=\lambda\,\frac{z^{j+2}}{j+2}
              \qquad (j=0,\ldots,5),\qquad \lambda\ne0 .
\tag{2}
\]
Here only the first four coordinates enter the divided difference, even though the fifth shares the fourth clock. Replace the fifth row coordinate by its contrast with the fourth, making \(W_5=0,\ \beta_5=1\). This is possible by independence of the two original pairs, and is an invertible lower triangular coordinate change commuting with \(Y\): subtract the fifth head times the fourth row coordinate and divide by the resulting nonzero scalar base. Use the conjugated \(T\), so (1), (2), the clocks, diagonal zeros, and lower triangularity are unchanged. The sixth row exists because there are at least seven distinct proper base-live labels.

## 2. The sixth diagonal is also zero

In this compressed array write \(K=YT-TY-T^2\). The true laws (1) imply
\[
 K(\beta p)\in W\mathcal P_3\quad(p(0)=0,\ \deg p\le5),
             \qquad K(WR)\in W\mathcal P_3\quad(\deg R\le1).
\tag{3}
\]
Indeed \(xJp-J(xp)-J^2p=0\); for the first assertion the original scalar error of degree at most two advances in the marked law into degree at most three, and the scalar primitives of \(xp,Jp\) use degree at most six. The second assertion is the direct marked expansion, with one extra clock shift or marked advance.

We exhibit an input covered by (3), zero in rows one through five and nonzero at row six. If the sixth is a fresh nonzero base-live label, use
\[
                      \beta\,x\prod_{i=1}^4(x-x_i).
\]
This has scalar degree five. In every other case let \(R=x-z\), and choose \(p=x(x-z)Q\), \(\deg Q\le2\), so that \(\beta_i p(x_i)=R(x_i)\) at \(i=1,2,3\). The interpolation divides only by the three nonzero bases and nonzero distinct clocks; \(x_i-z\ne0\). Then \(\beta p-WR\) vanishes on all first five rows, since both clock factors at \(z\) vanish there. At a fresh head-only proper label it is nonzero because \(R\) is nonzero there, and at an active zero it is nonzero because \(R(0)=-z\ne0\) and \(W_6\ne0\). At a repeat of \(x_1,x_2,x_3\), it is nonzero by independence of the retained local pairs and \(R(x_i)\ne0\). No further row at \(z\) is possible: the two independent pairs there already exhaust the two-dimensional pair trace. These cases exhaust the retained rows, including dormant fresh proper base-live rows handled by the first input.

For the resulting input \(f\), lower triangularity gives \(Kf=0\) on the first five rows. Its multiplier in (3) is a polynomial of degree at most three; the first four distinct live-head zeros force that polynomial identically zero. At the actual sixth row,
\[
                         (Kf)_6=-T_{66}^{\,2}f_6 .
\]
The other two terms cancel on that row, and the earlier inputs and their advances are zero. Hence \(T_{66}=0\).

## 3. A fresh live-head sixth gives incompatible consecutive moments

Suppose the sixth has a fresh label \(t\) and \(W_6\ne0\); \(t=0\) is allowed. Normalize this head to one as well. Let \(\delta_5\) be the highest divided difference on the **five distinct live-head representatives** in rows \(1,2,3,4,6\), omitting the scalar contrast row 5. With the sixth diagonal zero, its row functional \(\delta_5 T\) is supported on the first five rows. By the three marked laws in (1), it annihilates \(W,YW,Y^2W\), since their outputs restricted to those five representatives are polynomial values of degree at most three. On the first five input rows these three vectors are precisely the first four sampled powers \(1,x,x^2\), with a zero fifth coordinate. The four-site moment kernel is one-dimensional, generated by \(\delta_4\). We obtain real coefficients \(\kappa,\mu\) such that
\[
                         \delta_5 T=\kappa\delta_4+\mu e_5^{\mathsf T}.
\tag{4}
\]
No ratio at the sixth clock, including \(t=0\), is needed.

Put \(\rho_6=t\beta_6\), and \(M_j=\delta_5(x^j\rho)\), interpreting \(\rho\) only on the five live-head representatives. Apply (4) to the anchored scalar inputs \(\beta x^{j+1}\), for \(j=0,\ldots,5\). Their scalar error in (1) has degree at most three, killed by \(\delta_5\); their fifth coordinate is \(z^{j+1}\). Using (2) gives
\[
                 M_{j+1}=\kappa\lambda z^{j+2}
                                      +(j+2)\mu z^{j+1}.
\tag{5}
\]
By the distinct-node divided difference identity,
\[
                   M_{j+1}-tM_j
                         =\delta_4(x^j\rho)
                         =\lambda\,\frac{z^{j+2}}{j+2}.
\tag{6}
\]
Divide (5) and (6) by the nonzero appropriate power of \(z\), not by \(t\). With \(m_i=M_i/z^i\), they say
\[
 m_{j+1}=\kappa\lambda z+(j+2)\mu,\qquad
             m_{j+1}-(t/z)m_j=\frac{\lambda z}{j+2}.
\]
The left side of the second equality is affine in \(j\) for \(j=1,2,3\), by the first equality. The second finite difference of the right side at these three indices is
\[
                       \lambda z(1/3-2/4+1/5)=\lambda z/30\ne0 .
\]
This is a contradiction.

## 4. A dormant or unequal-repeat sixth gives the same obstruction

The only remaining placements are a fresh proper dormant row (\(W_6=0,\ \beta_6\ne0\)), or an unequal repeat of one of the first three proper labels. A third pair at \(z\) and dormant zero-clock rows have already been removed. Let \(t\) be its clock; \(t\ne0,z\).

In the fresh dormant case take the sixth row of \(T\) as a functional. In the repeat case take that row minus \(W_6\) times the earlier head-one row at the same clock. The scalar base contrast is \(\beta_*=\beta_6\) in the former case, and \(\beta_*=\beta_6-W_6\beta_{\rm old}\) in the latter. It is nonzero by the retained pair independence. The functional is supported on the first five rows by lower triangularity and the actual sixth zero diagonal. It annihilates the same three marked inputs, because their output discrepancies vanish at the dormant row or cancel at the shared clock. Consequently the functional is again of the form \(\kappa\delta_4+\mu e_5^{\mathsf T}\).

Apply it to the anchored scalar input \(\beta x^{j+1}\). All head errors vanish or cancel at the two relevant rows by (1), leaving the exact scalar primitive with coefficient \(\beta_*\). Equation (2) gives
\[
          \beta_* t^{j+2}
                  =\kappa\lambda z^{j+2}+(j+2)\mu z^{j+1}
                       \quad(j=0,\ldots,5).
\]
Dividing by \(z^{j+1}\) and taking the second finite difference in \(j=0,1,2\) yields
\[
                    \beta_* z(t/z)^2(t/z-1)^2=0.
\]
Every factor is nonzero. This contradicts the last possible sixth-row placement.

Thus no genuine two-dimensional reverse invariant core exists in the specified original rank tuple, for either zero or nonzero numerical head pools. The proof used only actual order-fourteen scalar and marked laws and causal linear compressions. No new whole-tableau Lean certificate, exclusion of the one-core branch, or unrestricted stage lower bound is asserted.

## Replay

The direct pins are the actual nonzero-core ingress and the prior five-row law/chronology proof. The new sixth-row closure is entirely mathematical; no symbolic elimination or duplicated arithmetic script is required.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
