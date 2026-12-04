# The fourth proper dirty head cannot die in the marked real DIRK14 chart

**Scope.** Take a real order-14 width-20 marked \(C(2)\) tableau with \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), no nonterminal weighted clean row or just the literal clean origin, and live numerical \(q\)-pools. The fourth proper dirty head is nonzero, independently of its diagonal or of repeated dirty clocks in the tableau. Consequently the actual fourth proper dirty row is implicit and the fifth proper dirty row is explicit. No unrestricted width-20 exclusion follows.

The [rank and mask dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) pays \(F_6=K+\mathbf w\mathcal P_1,\ F_7=K+\mathbf w\mathcal P_2\), exactly four literal masks \(K\), and unequal heads at any two equal-clock dirty rows. The [chronology](../dirk14-width-twenty-marked-c2-live-rank-three-chronology-transfer/README.md) yields three distinct nonzero proper live heads. The same three-primitive detector described in the [live-fourth interposition proof](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md) excludes every extra retained dirty before the fourth proper debut: this early part spends only the first three live heads, not the fourth. The literal origin has head zero. An additional dirty zero would have nonzero head, by unequal heads if the literal origin is dirty, or by its exact clean-origin product \(wR=D\) with \(D(0)=1\).

## 1. A dead fourth would have an exact three-donor cubic

Suppose the actual fourth proper head vanishes. Normalize that nonzero clock to one, and let \(\eta\) be its normalized actual diagonal. At this row all genuine \(F_7\) values vanish, so the row integrates scalar polynomials through degree six exactly and has no mask taps. The only previous proper donors are the first three. Testing \(tU(t)\mathcal P_2(t)\), where \(U\) is their monic cubic hull, shows that \(U\) is orthogonal to degrees zero through two for the linear functional
\[
                       g\longmapsto\int_0^1 t g(t)\,dt-\eta g(1).
\]
The moment matrix is \((1/(i+j+2)-\eta)_{0\le i,j\le2}\) with determinant \((1-12\eta)/43200\). At \(\eta=1/12\) the singular linear system has no cubic: the null column \((1/5,-1,1)^{\mathsf T}\) pairs nontrivially with the cubic moment vector. Thus
\begin{equation}
       U(t)\coloneqq
           t^3+\frac{12-156\eta}{84\eta-7}t^2
                   +\frac{84\eta-6}{84\eta-7}t
                   +\frac{4-60\eta}{5(84\eta-7)},\qquad
       V(t)\coloneqq(t-1)U(t).
\end{equation}
In particular \(\eta\ne1/15\) because the three proper donors have nonzero clocks.

Write \(U=t^3+u_2t^2+u_1t+u_0\) and \(\mu_j=1/(j+2)-\eta\). The barycentric numerator of the three actual normalized taps multiplied by their nonzero clocks is
\begin{equation}
                N(t)\coloneqq \mu_0t^2+(\mu_1+u_2\mu_0)t+
                                         \mu_2+u_2\mu_1+u_1\mu_0 .
\end{equation}
This follows by the first three coefficients of \(N/U\) at infinity. The true images \(A\mathbf w,A(C\mathbf w)\) belong to \(F_7\) and hence vanish at the dead row. Therefore \(N(t_i)w_i/t_i\) is constant at the three donors: after their barycentric denominators \(U'(t_i)\) the three entries kill affine polynomials. This constant cannot be zero, since the three live heads would then force all three donor taps zero, and just the origin and self cannot match both first and second scalar moments. Normalize the common head scale so \(w_i=t_i/N(t_i)\).

Use the scalar profiles and primitive remainders
\begin{equation}
             f\coloneqq tV,\qquad h\coloneqq -420t(t-1)(5t^2-5t+1),
      \qquad Q_g\coloneqq\operatorname{rem}_U\bigl(N Jg/t\bigr).
\end{equation}
The polynomial \(h\) agrees with the head at the actual three proper donors: \(\operatorname{rem}_U(N h/t)=1\). It also matches zero at the literal origin and at the dead fourth. Each \(Q_g\) is degree at most two and is the unique quadratic giving \(Jg(t_i)=w_i Q_g(t_i)\) on the three donors.

## 2. An extra retained row before the fifth is impossible

The inputs \(f,tf\) vanish through the first four proper debuts and at any earlier repeated clock or numeric zero, after clearing the masks in the original grade six. Thus at a first such extra row between the fourth and fifth, their actual principal images are still zero. Their pure primitive multipliers are \(Q_f,Q_{tf}\); both are already determined by the first three live donors.

If the extra copies an earlier proper donor clock \(z\ne0,1\), the same two primitives at the two unequal head values imply \(Jf(z)=J(tf)(z)=0\). Also \(Jf(1)=J(tf)(1)=0\) by scalar exactness of the dead fourth and the zero inputs there. Since \(Jf\) has degree six and double zeros at \(0,1,z\), it is a nonzero scalar times \(t^2(t-1)^2(t-z)^2\). Then \(J(tf)(z)=zJf(z)-J^2f(z)=-\int_0^z Jf(t)\,dt\ne0\), by the fixed-sign square and nonzero oriented interval. This is a contradiction over the reals.

If the extra copies the fourth's dead clock one, its head is nonzero by the unequal-head property. If it is a numerical zero, its head is also nonzero as noted above. The primitives vanish at those respective clocks, so both multipliers must vanish there. But the exact endpoint evaluations are
\[
\begin{array}{ll}
 Q_f(1)=(30\eta-1)/(220500(12\eta-1)^2),&
 Q_{tf}(1)=(300\eta-11)/(1543500(12\eta-1)^2),\\[2pt]
 Q_f(0)=(15\eta-1)(120\eta-7)/(110250(12\eta-1)^2),&
 Q_{tf}(0)=-(15\eta-1)(240\eta-13)/(771750(12\eta-1)^2).
\end{array}
\]
At each endpoint their required zeros differ, since \(\eta=1/15\) was excluded. This treats every first extra numerical zero or proper repeat, without setting the hypothetical fourth diagonal or any later tap to zero.

## 3. The genuine head comparison excludes the uninterrupted fifth

Now there is no extra retained row before the fifth proper debut. Let \(T\) denote the original principal array omitting the four masks. At this fifth node the scalar \(f,tf\) reads contain only the actual fifth diagonal, and it cancels from the difference. This gives
\[
                      J^2 f=w(tQ_f-Q_{tf}).
\]
Exactly as in the [live-head cross-comparison](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md), compare the genuine \(F_6\) inputs \(\mathbf w,C\mathbf w\) with \(h,th\). Their earlier inputs match on every retained physical row, including the dead fourth and the literal origin. Both differences at the fifth are only its own diagonal times the input difference, with the second equal to \(t\) times the first. The grade-seven quadratic multipliers are \(Q_h,Q_{th}\) by the first three live donors. Thus
\[
                      J^2 h=w(tQ_h-Q_{th})
\]
there. This does not divide by the fifth head. Exact algebra gives
\[
       (J^2 f)(tQ_h-Q_{th})-(J^2 h)(tQ_f-Q_{tf})
                         =\frac{t^3 V(t)(t-1)^2}{84}.
\]
Its left side would be zero at the fifth, while its right side is nonzero at that distinct nonzero proper clock. This excludes a dead fourth without a fixed head numerator or denominator.

Thus the fourth is live throughout the stated marked chart. The [no-interposition](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md), direct live-head stop, and [first-five diagonal flag](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md) then give a live implicit fourth and explicit fifth. Later repeated or zero dirty rows are not excluded by this conclusion alone.

## Replay

Fast mode solves the true three-donor cubic and computes the quartic head interpolant by polynomial inversion. Direct mode checks the moment system and interpolant by polynomial remainder multiplication and recomputes primitive remainders by the cubic recurrence. Both verify all endpoint constants and the cross identity exactly. The sign argument is over the reals. No standalone Lean proof or unrestricted stage improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
