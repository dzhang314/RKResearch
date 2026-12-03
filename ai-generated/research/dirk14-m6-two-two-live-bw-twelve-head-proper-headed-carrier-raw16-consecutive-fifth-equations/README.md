# Real DIRK14: exact consecutive fifth equations and a nondegenerate chronological read

**Scope.** Original real ordinary lower triangular order-14 Runge–Kutta with 19 stages, full \(E_{11}\), true \(M_6(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, unique proper formal \(a\) headed, and proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. The sole weighted retained inverse \(\theta\) is raw16. The [original consecutive-fifth join](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md) forces the new exterior fifth at raw13. We obtain exact necessary equations for its physical taps, diagonal and measured ratio. We do **not** prove its diagonal is zero or exclude the consecutive-fifth chart.

## 1. Two genuine consecutive commutator reads

In the actually retained inverse order \(19,17,16,15,14,13\), with only earlier pivot18 compensated, normalize by \(t=1-c_{17}\ne0\). The five distinct nonzero weighted labels \(1,x,y,u,v\) are the actual raws \(17,16,15,14,13\). Both \(u,v\) are exterior. In the [actual third calibration](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md) and the [consecutive fourth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fourth/README.md), put
\[
 \begin{gathered}
 q_2=x^2-4x+1,\quad m=(x-2)(2x-1),\qquad y=-x(x+1)/q_2,\qquad \mu=q_2/(10m),\\
 \phi(X)=\frac{6(1-x)^2X-x(x+1)}{5m},\qquad \alpha(X)=\phi(X)-y,\\
 p_3=X(X-1)(X-x),\quad p_4=(X-y)p_3,\quad p_5=(X-u)p_4,\qquad
 L=Ip_3,\quad J=Ip_4 .
 \end{gathered}
\]
The anchored scalar primitive is \(I\). Earlier physical measurements guard \(x(x-1)(x+1)q_2m\ne0,\ L(1)L(y)\ne0\). The true third diagonal is zero; the true fourth diagonal \(\delta=T_{14,14}\ne0\) has
\[
    \omega=\frac{\delta}{u-y-\delta}\ne0,\qquad
    (1+\omega)\delta=(u-y)\omega,\qquad \delta=\omega\alpha(u)+\mu u .
 \tag{1}
\]
Here \(u-y-\delta\ne0,\ 1+\omega\ne0\). At raw14 the advance of \(\beta p_3\) is \(\beta_{14}\omega p_4(u)\) and the same raw's ratio in the cubic normalization is \(N=\ell R_{14}/\beta_{14}=\omega p_4(u)-L(u)\ne0\).

For the genuine fifth put \(\epsilon=T_{13,13}\), \(B=\ell R_{13}/\beta_{13}\ne0\), \(P=p_4(v)\ne0\), and
\[
       S_3=L(v)+B,\qquad S_4=J(v)+\alpha(v)B .
\]
These are the two actual normalized advancements of \(\beta p_3,\beta p_4\). They satisfy \(S_4=\alpha(v)S_3+\mu v P\) by the exact earlier scalar identity \(J(X)-\alpha(X)L(X)=\mu Xp_4(X)\). The two true strict taps into the fifth, in the scaled inverse matrix, have normalized products
\[
       a=\frac{T_{13,15}\beta_{15}p_3(y)}{\beta_{13}},\qquad
       b=\frac{T_{13,14}\beta_{14}p_3(u)}{\beta_{13}} .
\]
Both denominators and the corresponding input factors are nonzero. In original forward numbering these normalized taps are \(A_{15,13}/t,A_{14,13}/t\): the compensated pivot is earlier in inverse order, and its row has no input from those later columns. The exact two advances give
\[
       S_3=a+b+\epsilon p_3(v),\qquad S_4=(u-y)b+\epsilon P .
 \tag{2}
\]
In fact \(p_3\) first has a nonzero scalar input at \(y\) (zero diagonal); \(p_4\) first has one at \(u\). There are no interposed physical inputs.

For the third commutator \(ZT-TZ-T^2\) on \(\beta p_3\), the true value is zero globally. At this actual fifth, after dividing by \(\beta_{13}\), its first two terms give \((v-y)a+(v-u)b\). Its third term is \(-\omega(u-y)b-\epsilon S_3\), since the earlier third has zero advance, and the fourth advance is the one in (1). Substituting (2) gives
\[
         (v-y-\epsilon)S_3-(1+\omega)S_4+\omega\epsilon P=0 .
 \tag{3}
\]

For the fourth commutator on \(\beta p_4\), the original degree-five error caps give \(R H_2+\gamma U\). The first and third exterior labels \(1,y\) have nonzero \(R\) but zero commutator, so \(H_2=\lambda(X-1)(X-y)\). At the actual fourth its first nonzero input makes the commutator \(-\delta^2\beta_{14}p_4(u)\), giving \(\lambda/\ell=-\delta^2u(u-x)/N\). No assumption of a pure or unit fifth is used here. At the next actual \(v\) the normalized local read is
\[
 (v-u-\delta)\bigl(S_4-\epsilon P\bigr)-\epsilon S_4
             = -\frac{\delta^2u(u-x)}{N}(v-1)(v-y)B .
 \tag{4}
\]
There is no \(U\) at the fifth. Equations (3), (4) include both zero-tap cases; their terms are not a scalar fit to a hypothetical later label.

## 2. The two exceptional scalar coefficients are guarded

Define
\[
     \eta(X)=\frac{(1+\omega)\mu X}{\omega},\qquad
     {\cal A}(X)=X-y-(1+\omega)\bigl(\alpha(X)+\mu X/\omega\bigr).
 \tag{5}
\]
By (1), \({\cal A}(u)=0\). It cannot vanish identically over the reals. If it did, its constant term would give
\(-y=(1+\omega)(\phi(0)-y)\); here \(y\ne0\), so \(\phi(0)-y\ne0\) and \(\omega=-\phi(0)/(\phi(0)-y)\). In that specialization its slope is exactly
\[
          -\frac{x^2-x+1}{2(3x^2-7x+3)} .
\]
To see the denominator is guarded, \(\phi(0)-y=3x(x+1)(3x^2-7x+3)/(5m q_2)\). For the slope calculation use \(y\mu/\phi(0)=1/2\) and \(-y\phi'/(\phi(0)-y)=2(x-1)^2/(3x^2-7x+3)\). The numerator is strictly positive for real \(x\). Thus \({\cal A}\) is genuinely linear with its only root \(u\), and \({\cal A}(v)\ne0\). In particular the fourth clock is actually determined by \(x,\omega\):
\[
       u=\frac{y+(1+\omega)(\phi(0)-y)}
                 {1-(1+\omega)(\phi'+\mu/\omega)} .
\]

Use \(S_4=\alpha(v)S_3+\mu v P\) in (3). Its equivalent form is
\[
              {\cal A}(v)S_3+(\eta(v)-\epsilon)(S_3-\omega P)=0 .
 \tag{6}
\]
Hence \(S_3-\omega P\ne0\): otherwise (6) would give \({\cal A}(v)\omega P=0\), impossible. This is an actual fifth-row separation, not a rule about a freely fitted carrier or chronological monotonicity.

Let \(\chi_2\) be the true head multiplier in the degree-five error of \(p_5\), scaled by \(\ell R\). Its three exterior values at \(1,y,u\) are \(-Ip_5(z)/B_z\), with \(B_1=-L(1),B_y=-L(y),B_u=N\). These determine it uniquely without using an effective value at \(x\); the inputs through the fourth are all zero even though its diagonal is nonzero. The polynomial \(\chi_2\) is not identically zero: otherwise the primitive \(Ip_5\) of degree six would have four double roots at \(0,1,y,u\). At the fifth, its true only scalar input for \(p_5\) is on the diagonal \(\epsilon\). Consequently
\[
              \epsilon=\frac{Ip_5(v)+B\,\chi_2(v)}{p_5(v)} .
 \tag{7}
\]
This does not divide by \(\chi_2(v)\). For fixed \(x,\omega,v\), substitute (7) in (6). If \(\chi_2(v)\ne0\), this is genuinely quadratic in \(B\) with leading coefficient \(-\chi_2(v)/p_5(v)\). If \(\chi_2(v)=0\), \(\epsilon\) is fixed. The resulting affine coefficient is \({\cal A}(v)+\eta(v)-\epsilon\). If it vanishes, the constant is \({\cal A}(v)\omega P\ne0\), so no root is admitted. Thus at most two \((B,\epsilon)\) are possible at a fixed triple in the first case and at most one in the second. These are necessary pair counts only.

Finally both strict taps cannot be zero together. In that case the third commutator at the new row gives \(-\epsilon^2 p_3(v)=0\), hence \(\epsilon=0\), and (4) then has zero left side but nonzero right side. For the actual fifth commutator on \(\beta p_5\) the genuine [grade-seven cap](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md) gives \(R H_3+\gamma_5 U\). Its polynomial has roots \(1,y,u\) from actual zero histories at exterior reads. Its coefficient divided by \(\ell\) is \(-\epsilon^2 v(v-x)/B\) from the true new row. In particular **if** \(\epsilon=0\), that polynomial vanishes and the nonzero \(U\) at earlier weighted raw16 forces the extra coefficient zero as well. This is not a proof that \(\epsilon=0\).

## Replay

Both exact modes check source pins and the same signed rational controls of the local equations. The direct mode applies the commutators to the literal triangular matrix on the three contributing raws rather than substituting the rearranged expressions. The universal chronology and the real nondegeneracy are the written arguments above.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
