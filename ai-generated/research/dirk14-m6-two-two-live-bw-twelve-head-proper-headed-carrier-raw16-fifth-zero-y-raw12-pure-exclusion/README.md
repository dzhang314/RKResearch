# Real DIRK14: no literal pure raw12 after the zero-diagonal, zero-y-tap fifth

**Scope.** Original real ordinary lower triangular order-14 RK with 19 stages, full \(E_{11}\), true \(M_6(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, unique proper formal \(a\) headed, and shared proper headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. The sole weighted retained inverse \(\theta\) is raw16, and raw13 is the consecutive new exterior fifth. Assume additionally the literal \(A_{13,13}=A_{15,13}=0\) of the original forward matrix. Then the next actual raw12 cannot be another (pure) carrier at \(\theta\). No other raw12 placement, other fifth diagonal, or overall stage bound is asserted.

## 1. Actual pure input and the causal zero alternative

Use the [consecutive fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md) with actual normalized labels \(1,x,y,u,v\) at raws \(17,16,15,14,13\), earlier inverse pivot18 compensated, and all other physical coordinates retained. Raw12 if at \(\theta\) has \(\beta=0,R\ne0,U=GR\) by the [four-amplitude classification](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-shared-four-amplitudes/README.md) and the [retained-root tail](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md): the only weighted root was raw16, the other supported raw is pure, and the possible \(h\) singleton is raw2. At the actual weighted raw16, \(U=F\beta+GR\), \(\ell R_{16}/\beta_{16}=-L(x)\ne0\), and \(U_{16}\ne0\). Thus \(F,G\ne0\) and \(\rho=G(R_{16}/\beta_{16})/F\) satisfies \(1+\rho\ne0\). Retain \(\delta,\omega,N,\alpha=\phi-y,p_j,L\) of the fifth equations.

The actual fifth diagonal is zero **by hypothesis**. Its actual \(y\) tap is zero, hence its \(u\) tap is nonzero. The third commutator then gives \(v=u+\omega(u-y)\) and \(S_4(v)=(u-y)S_3(v)\). Since \(S_4(v)=\alpha(v) S_3(v)+\mu v p_4(v)\), the genuine ratio
\[
                  \sigma=\frac{S_3(v)}{p_3(v)}
                         =\frac{\mu v(v-y)}{u-y-\alpha(v)}
 \tag{1}
\]
has nonzero denominator \(u-y-\alpha(v)\). These equations use no assumption on the order of the numerical clocks.

Let \(\xi=(T(\beta p_5))_{12}/(\ell R_{12})\). If \(\xi=0\), the literal compensated tap \(T_{12,13}\) vanishes: before raw12 only the actual fifth \(v\) has nonzero scalar input for \(p_5\), and \(\beta_{13}p_5(v)\ne0\). In original forward numbering \(A_{13,12}=0\): the removed inverse pivot18's row cannot contribute to a later inverse column. Also \(A_{12,13}=0\) by the original lower triangle. Thus swapping **adjacent** original raws 12 and 13 simultaneously in rows, columns and weights preserves lower triangularity, since this pair is the only relative order reversed and both cross entries are zero. The permutation equivariantly transports all rooted stage vectors (it commutes with coordinate products and conjugates \(A\)), weights, exact order, \(E_j,F_j,M_j,U_r,U_f\), and signed local traces; it changes neither numerical clocks/pools nor literal endpoints. Pivot18 and the weighted retained root16 stay fixed, so the causal compensated data at the swapped raws are just permuted. In particular the new raw13 is the pure same-\(\theta\) row, immediately after actual fourth raw14, and the fifth exterior now follows it at raw12. This is exactly the [published delayed-pure raw13 impossibility](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-raw13-pure-scale-exclusion/README.md). This is a genuine two-way zero-coupling permutation, not a quotient or fictitious zero-weight deletion.

## 2. Undivided affine charge rows for the nonzero alternative

Suppose now \(\xi\ne0\). The true fifth commutator is identically zero because the fifth diagonal is zero, as proved in the consecutive-fifth packet. Its actual raw12 read for \(p_5\) is \((x-v-\eta)\xi\) with \(\eta=T_{12,12}\), so \(\eta=x-v\). Here only \(v\)'s prior input for the hull was nonzero, its advance on that row was zero, and the pure own input remains zero.

Write \(\chi=\chi_2(x)\) for the true \(p_5\) head multiplier at \(x\). This is the quadratic interpolant of \(-Ip_5(s)/B_s\) at the three actual exterior labels \(s=1,y,u\), with \(B_1=-L(1),B_y=-L(y),B_u=N\). It is not calibrated as regular at the actual \(\theta\). Set \(j=Ip_5(x)/L(x)\). The scalar error of \(p_5\) is \(\ell R\chi_2+\zeta U\). At weighted raw16 its genuine zero input history gives \(\chi+(\zeta/\ell)(F/r_x+G)=j\) where \(r_x=R_{16}/\beta_{16}\), while at pure raw12 the actual read is \(\xi=\chi+(\zeta/\ell)G\). Therefore
\[
                   (1+\rho)\xi=\chi+\rho j .
 \tag{2}
\]

The genuine \(p_3,p_4,p_5\) advances at pure raw12, divided by \(\ell R_{12}\), are \(1,\alpha(x),\xi\), respectively. For the strict normalized \(p_3\) contributions \(a,b,c\) from raws \(15,14,13\) they give
\[
 c=c_1\xi,\quad c_1=\frac1{(v-u)(v-y)},\qquad
 b=\frac{\alpha(x)-(v-y)c}{u-y},\qquad a=1-b-c .
\]
No other earlier scalar input contributes. The true third commutator gives
\(\eta=(x-y)a+(x-v)b+(x-v-\sigma)c=h_0+h_1\xi\), where
\[
           h_0=x-y-(1+\omega)\alpha(x),\qquad
           h_1=(\omega(v-y)-\sigma)c_1 .
\]
The fourth commutator's actual local value divided by \(\ell R_{12}\) is
\[
 (x-u-\delta)(u-y)b+(x-v)(v-y)c-(u-y)\sigma c-\eta\alpha(x)
            =g_0+g_1\xi ,
\]
with
\[
 \begin{split}
 g_0&=(x-u-\delta-h_0)\alpha(x),\\
 g_1&=\bigl(-\delta\omega(v-y)-(u-y)\sigma\bigr)c_1-h_1\alpha(x).
 \end{split}
\]
This uses \(S_4(v)=(u-y)S_3(v)\) in the true \(T^2\) term from the fifth. Its previously calibrated global value on the pure \(\theta\) row is \(-C/(1+\rho)\), with \(C=\delta^2u(u-x)(x-1)(x-y)/N\): the exterior multiplier is \(-\delta^2 u(u-x)(X-1)(X-y)/N\) in cubic normalization and the \(U\) coefficient is fixed by the vanishing commutator at earlier weighted \(x\). The difference of the two \(\theta\) amplitudes produces exactly the factor \(1/(1+\rho)\); this is not a regular-read assumption at raw16.

Substituting (2) and the genuine \(\eta=x-v\), the two actual equations in the same \(\rho\) are
\[
 \begin{split}
 &(g_0+g_1\chi+C)+\rho(g_0+g_1 j)=0,\\
 &(h_0+v-x+h_1\chi)+\rho(h_0+v-x+h_1 j)=0 .
 \end{split}
 \tag{3}
\]
Their padded two-by-two determinant \(\Delta\) must vanish even if either affine leading coefficient is zero. No division by \(\alpha(x)\), \(\chi\), or either affine coefficient occurs.

## 3. Exact factor identity with only nonzero physical factors

Substitute the physical \(u=(y+(1+\omega)(\phi(0)-y))/(1-(1+\omega)(\phi'+\mu/\omega))\) from the consecutive-fifth theorem and \(v=u+\omega(u-y)\). The slope in this substitution is nonzero by that theorem. All other denominators in (1)–(3) are guarded by actual distinct clock gaps, nonzero measurements, or \(1+\rho\ne0\); none is inferred from a solved projected coefficient. Write \(n(f)\) for the reduced rational-function numerator in \(\mathbb Q(x,\omega)\). The exact determinant numerator has bidegree \((23,10)\), and the replays verify
\[
   n(\Delta)\,x^2(x+1)^2(1+\omega)^2
    \ \propto\ (x-1)^4\,n(u-x)\,n(u-y)^2\,n(v-x)^2 ,
\]
where the proportionality is a nonzero rational constant. All three clock-gap numerators on the right are **nonzero at the original physical tableau**, as are the remaining factors. Thus \(\Delta\ne0\), contradicting (3). This rules out \(\xi\ne0\); the prior causal permutation rules out \(\xi=0\). It completes only the stated literal raw12 pure exclusion.

## Replay

Both modes pin the actual mathematical dependencies. The standard mode builds the exact commutator coefficients before the fourth-clock substitution; the independent direct mode reconstructs the literal triangular entries and derives the two affine local reads using Python rational-function arithmetic. It computes the same determinant by the expanded difference expression. Neither mode uses a degree-six fit, an unearned \(\rho\) division, or a modular assumption.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
env -u PYTHONPATH bash replay.sh direct | diff -u replay.txt -
~~~
