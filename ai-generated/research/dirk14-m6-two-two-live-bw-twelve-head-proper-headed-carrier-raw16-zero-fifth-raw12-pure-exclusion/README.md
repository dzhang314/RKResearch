# Real DIRK14: a zero fifth diagonal forbids a pure raw12 at the retained raw16 carrier

**Theorem.** Consider an original real 19-stage ordinary lower triangular order-14 RK tableau with full \(E_{11}\), genuine \(M_6(2,2)\), live numerical \(q,bw\), twelve heads, escaping fourth, a unique proper formal headed mark, and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. Suppose the sole weighted retained inverse carrier is physical raw16 and \(A_{13,13}=0\). Then physical raw12 cannot be a pure occurrence of that carrier. The genuine tap \(A_{15,13}\) and the diagonal at raw12 are unrestricted. No stage-count bound is strengthened.

A pure row has zero compensated weight, so treating it as an extra weighted exterior node would be unjustified. Instead we construct **one linear functional on two actual occurrences of the carrier**. On the input and its true advance this functional satisfies the same moment identity as five ordinary exterior measurements. Neither occurrence is deleted, moved, or used in place of the other in a matrix product.

## 1. A functional on the two physical carrier rows

Retain raw19, compensate only the earlier raw18, and normalize by \(1-c_{17}\). By the [consecutive-fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md), raws \(17,16,15,14,13\) have distinct nonzero normalized inverse labels \(1,x,y,u,v\). Write \(p=16\) for the actual weighted carrier and \(r=12\) for the proposed pure row, also at \(x\). For \(H\coloneqq\ell R\), the [actual four-amplitude](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-shared-four-amplitudes/README.md) and [retained-root](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) descriptions give
\[
 \beta_p\ne0,\quad \beta_r=0,\quad H_r\ne0,\quad U_p\ne0,\qquad
 U_i=F\beta_i+G H_i\quad (i=p,r),\qquad F G\ne0 .               \tag{1}
\]
Here the nonzero head normalization has been absorbed into \(G\). In particular \(F=f(\theta)\ne0\); the presence of the actual retained amplitude root forces \(g(\theta)\ne0\). The earlier weighted raw16 has the nonzero \(U_p\) of the consecutive-fifth proof. This is the physical first paragraph of the [older pure-raw12 proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-raw12-pure-exclusion/README.md), before its use of a zero \(y\)-tap.

On the five distinct labels \(S\coloneqq\{1,y,u,v,x\}\), let
\[
 \lambda_s\coloneqq\prod_{t\in S,\ t\ne s}(s-t)^{-1}.
\]
For each of the four ordinary exterior rows \(i\) at \(s=1,y,u,v\), use the actual ratio \(B_s=H_i/\beta_i\ne0\) and give the functional coefficient \(\Omega_i=\lambda_s/H_i\). Choose its carrier coefficients by
\[
 \Omega_pH_p+\Omega_rH_r=\lambda_x,\qquad
 \Omega_pU_p+\Omega_rU_r=0.                                      \tag{2}
\]
All other physical coefficients are zero. The determinant in (2) is \(-F\beta_pH_r\ne0\). Summing (1) using (2) gives \(\Omega_p\beta_p=-G\lambda_x/F\). Define \(B_x^*\coloneqq-F/G\ne0\) and use \(B_x=B_x^*\) **only in these scalar sums**, never as the physical raw16 ratio. Thus for any polynomial \(g\)
\[
 \Omega(\beta g)=\sum_{s\in S}\lambda_s g(s)/B_s,\quad
 \Omega(Hg)=\sum_{s\in S}\lambda_s g(s),\quad \Omega U=0.        \tag{3}
\]
In particular \(\Omega\) annihilates \(H\mathcal P_3+\mathbb R U\).

## 2. Keep both original rows when applying the triangular matrix

Let \(g\) be anchored with \(\deg g\le6\). Take the quadratic \(q_g\) interpolating \(g(s)/B_s\) at the **three actual exterior** nodes \(1,y,u\). Since \(U_p\ne0\), choose \(\kappa\) so
\[
       \Delta\coloneqq \beta g-Hq_g-\kappa U
\]
vanishes at raw16. It then vanishes on every actual row through raw14 (raw19 included). At the fifth, \(\Delta_{13}=H_{13}(g(v)/B_v-q_g(v))\). On the carrier pair the \(p\)-entry of \(\Delta\) is zero, so (2) gives exactly
\[
           \Omega_r\Delta_r=\lambda_x(g(x)/B_x^*-q_g(x)).       \tag{4}
\]
This is why a coefficient from the *actual pure diagonal* survives the matching.

Write \(T\) for the normalized compensated matrix, \(\nu=T_{r,r}\) and \(\tau=\Omega_r T_{r,13}H_{13}\). Since the actual fifth diagonal is zero, \(T\Delta\) is zero through raw13; at \(r\) its value is \(T_{r,13}\Delta_{13}+\nu\Delta_r\). The [paid grade-seven budget](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations) sends both \(T(\beta g)-\beta Ig\) and \(T(Hq_g+\kappa U)\) into \(H\mathcal P_3+\mathbb R U\). Consequently, using (3),(4),
\[
 \sum_{s\in S}\lambda_s \frac{Ig(s)}{B_s}
 =\tau\bigl(g(v)/B_v-q_g(v)\bigr)
   +\nu\lambda_x\bigl(g(x)/B_x^*-q_g(x)\bigr).                 \tag{5}
\]

If \(\nu=0\), use the genuine fifth commutator on \(p_5=X(X-1)(X-x)(X-y)(X-u)\): it vanishes globally when the fifth diagonal is zero by the [actual fifth calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md). Up to raw12, \(\beta p_5\) has just one nonzero input, at raw13. Its commutator at \(r\) is therefore \((x-v-\nu)T_{r,13}\beta_{13}p_5(v)\). Distinct clocks and \(\nu=0\) force \(T_{r,13}=0\). The right-hand side of (5) is now zero for every \(g\). Taking \(g=X,\ldots,X^5\) gives vanishing moments of degrees \(2,\ldots,6\) at the five distinct nonzero \(s\), with nonzero coefficients \(\lambda_s/B_s\). The square Vandermonde matrix, after removing the nonzero column factors \(s^2\), makes that impossible.

## 3. A nonzero pure diagonal gives the shifted moment contradiction

Suppose \(\nu\ne0\). The right side of (5), as a functional on the five values \(g(s)/B_s\), annihilates quadratics. Every such coefficient vector has the form \(\lambda_s(a+bs)\): these two vectors are independent and the annihilator has dimension two. Its coefficient at \(x\) is exactly \(\nu\lambda_x\), so \(a+bx=\nu\). Define
\[
  m_n\coloneqq\sum_{s\in S}\lambda_s s^{n+1}/B_s,\qquad
  d_n\coloneqq m_{n+1}-x m_n .                                  \tag{6}
\]
The second sum involves only \(1,y,u,v\), with the four-node barycentric weights and the genuine earlier \(B_s\). In particular it is independent of the auxiliary \(B_x^*\). Monomials in (5) give \((1/(n+2)-b)m_{n+1}=a m_n\) for \(0\le n\le5\). Undivided differencing of adjacent equations yields
\[
 \begin{aligned}
 L(k)d_{k-1}&=k\,R_0(k)d_{k-2}\quad (k=2,\dots,6),\\
 \xi&\coloneqq\nu/x,\quad L(k)\coloneqq(1-\xi k)(1-b(k+1)),\quad
 R_0(k)\coloneqq a(1-\xi(k+1)).
 \end{aligned}                                                    \tag{7}
\]
No vanishing factor in (7) is divided out.

Apply only the [earlier four-node arithmetic](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#2-an-equation-in-the-earlier-fifth-clock-only), not its assumption of a new exterior raw12. The actual earlier zero fifth yields \(K_2(v)=0\) without any restriction on \(A_{15,13}\). Since (7) has nonzero polynomial \(L\), it gives that packet's homogeneous \(5\)-by-\(5\) determinant on the same earlier \(d_n\). Its [two-curve and exceptional-fibre calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-zero-fifth-diagonal-exclusion/README.md#3-close-the-two-earlier-curves) uses only those two earlier conditions. It either already excludes the fifth, or gives an affine \(h(k)\) and \(\eta\ne0\) with
\[
 h(k)d_{k-1}=\eta k d_{k-2}\quad (k=2,\dots,6),
\]
where at least three of \(d_1,\ldots,d_5\) are nonzero. The old packet's separate sixth commutator for a *new* exterior, including its \(p_5(z)\ne0\), is not used; indeed \(p_5(x)=0\) here.

Combining with (7) forces \(\eta L=R_0 h\): the degree-at-most-two difference vanishes at three distinct integers. If \(a=0\), this contradicts \(L\ne0\). Otherwise \(R_0\) has root \(\xi^{-1}-1\). There \(L=\xi-b\), hence \(b=\xi\); but then \(a=\nu-bx=0\), also impossible. This excludes the remaining diagonal and proves the theorem.

## Replay

Both modes pin the seven actual prerequisite packets. They check the two-row identities, the true pure commutator, undivided recurrence differences, and the exact five-node Vandermonde identity symbolically. Direct independently constructs the normalized functional inside the line perpendicular to \(U\) and multiplies a triangular matrix on the actual one-input support. The substantial earlier-field exclusion is the pinned exact two-curve proof. This is a written proof with exact arithmetic, not a new Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
