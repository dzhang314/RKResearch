# Real DIRK14: a zero-head formal clock cannot be the third or fourth measurement

**Theorem (scoped).** Consider the original real ordinary lower triangular 19-stage order-14 tableau with full \(E_{11}\), actual \(M_6(2,2)\), both numerical pools live, twelve heads, and \(F_4=U_f,\ f_5=4\). Let the actual second reverse clock \(\theta\) be proper nonformal or the numeric unit \(1\). Then the first nonzero weighted inverse measurement of the unique proper formal clock \(a\), if its head is zero, cannot be the third or fourth distinct nonzero weighted measurement. This includes all histories at the second reverse clock, all same-clock interpositions, and a headless or headed \(a\). Together with the earlier ingress, a surviving form must debut at ordinal five or six (only five if \(\theta=1\)). The earlier third-ordinal conditional fourth/fifth analyses, including the charged inverse-zero interposition, are subsumed in this scope.

## 1. A zero-head measurement is an exact local quadrature

Use the literal lower-triangular inverse linear bank \(T,\beta,R,U\) of the [regular-e proof](../dirk14-m6-two-two-live-bw-twelve-head-invariant-fourth-regular-e-clock-exclusion/README.md#1-the-invariant-fourth-payment-gives-a-proportional-carrier-read-not-the-escaping-fourth-charge). It pays the primitive caps independently of the sizes or values of the two possible formal amplitudes, as checked by the [zero-formal ingress](../dirk14-m6-two-two-live-bw-twelve-head-invariant-fourth-regular-e-zero-formal-ingress/README.md#1-the-exact-scope-of-the-nonzero-reading-transfer). Thus, if \(p(0)=0\) and \(\deg p\le6\), the true error \(d_p\coloneqq T(\beta p)-\beta Ip\) lies in \(R\mathcal P_3+\mathbb R U\), where \(Ip(X)=\int_0^X p(x)\,dx\). The sharper degree-three through degree-five caps are \(\mathbb R R,\ R\mathcal P_1,\ R\mathcal P_2+\mathbb R U\). Also \(TR\in R\mathcal P_1\) and \(T(R\mathcal P_1)\subset R\mathcal P_2+\mathbb R U\). Write \(Z\) for the clock matrix. At a weighted zero-head row \(i\) of the formal label \(A=1-a\), both \(R_i=U_i=0\): the first is the zero-head hypothesis, the second holds because \(\theta\ne a\).

Suppose the distinct earlier nonzero weighted clock values are \(s_1,\ldots,s_{m-1}\) with \(m=3\) or \(4\), and set \(p_m(X)=X\prod_{j<m}(X-s_j)\). On the entire earlier prefix \(\beta p_m\) and \(\beta Xp_m\) are zero. This includes repeats, every row with \(\beta=0\), and every row at oriented clock zero, even if \(R\) or \(U\) is nonzero there. The true commutator satisfies
\[
 (ZT-TZ-T^2)(\beta p_m)=Z d_{p_m}-d_{Xp_m}-d_{Ip_m}-T d_{p_m}.
\]
Each term on the right belongs to \(R\mathcal P_2+\mathbb R U\) by the stated caps and advances. Therefore the \(i\)th coordinate is zero. On the left the actual earlier inputs are all zero, leaving exactly \(-T_{ii}^{\,2}\beta_i p_m(A)\). Since \(\beta_i p_m(A)\ne0\), the diagonal \(T_{ii}\) is zero. This step does **not** require either multiplier of the commutator to vanish globally, nor does it require a pure earlier prefix.

Now every anchored polynomial \(p\) of degree at most six has \((T(\beta p))_i=\beta_i Ip(A)\) since \(R_i=U_i=0\). The just-proved zero diagonal makes this an integration formula at the strictly earlier labels. After aggregating taps at equal nonzero clocks it takes the form
\[
 \int_0^A x\,q(x)\,dx=\sum_{j<m}m_j q(s_j)
 \qquad(\deg q\le5),\qquad
 m_j=\frac{s_j}{\beta_i}\sum_{k<i:\ z_k=s_j}T_{ik}\beta_k.
\]
Only anchored inputs \(\beta x q(x)\) were used. The effective weights \(m_j\) may be signed. No stage, including a charged oriented-zero row before or after the measurement, has been physically removed.

## 2. The third and fourth measurements give different contradictions

**Third measurement.** Substitute \(q(X)=(X-s_1)^2(X-s_2)^2\). The sum is zero. On the interval from \(0\) to \(A\), the oriented integral of \(xq(x)\) is strictly positive for every real \(A\ne0\); if \(A<0\), substitution \(x=At\) again gives \(A^2\) times a positive integral. This excludes the third measurement without assuming which weighted or unweighted row comes next.

**Fourth measurement.** Name the three earlier distinct clock values \(s,t,u\) in actual detection order. By the preceding quadrature, their monic hull \(Q(X)=(X-s)(X-t)(X-u)\) satisfies \(\int_0^A xQ(x)r(x)\,dx=0\) for every \(r\in\mathcal P_2\). The corresponding moment form is positive definite: substituting \(x=At\) in \(\int_0^A x r(x)^2\,dx\) gives \(A^2\int_0^1 t r(At)^2\,dt>0\) for a nonzero \(r\). Thus \(Q\) is the unique monic cubic with these three moments, namely
\[
 Q(X)=X^3-\frac{12A}{7}X^2+\frac{6A^2}{7}X-\frac{4A^3}{35}.
\]
Its coefficients follow by substituting \(X=At\) in the three elementary moment equations.

Independently, the [true third contact](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md#2-the-third-formula-including-its-genuine-possible-zero-amplitude) uses only the pure degree-three/four errors and the advance \(TR\in R\mathcal P_1\), which hold here with an arbitrary earlier \(U\). Apply it at the first three actual weighted labels \(s,t,u\). In unscaled notation its exact undivided equation is
\[
 (s^2-4st+t^2)u+st(s+t)=0 .
\]
Indeed this is the stated third-contact factor with \(x=t/s,\ y=u/s\). The third-contact denominators were already proved nonzero from the two actual leading primitive reads, not from any assumption on the fourth label.

Writing \(e_j\) for the elementary symmetric coefficients of \(s,t,u\), this equation is \((e_1-u)e_2=6e_3\) by ordinary expansion. The displayed cubic gives \(e_2=6A^2/7\ne0\), so \(u=32A/35\). But its true hull gives \(Q(32A/35)=4A^3/6125\ne0\), a contradiction. The argument uses the actual third *detection*, not the third clock in numerical size.

## Replay and scope

Both standard-library modes check the direct source manifests, the scalar moment and true advance degree budgets, and the exact cubic/third-contact inconsistency. The fast mode solves the normalized monic cubic moment equations by rational elimination; the direct mode independently checks its moments by polynomial antiderivatives. The sign argument is mathematical, not a grid search. There is no Lean-native theorem or unrestricted stage bound in this packet.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
