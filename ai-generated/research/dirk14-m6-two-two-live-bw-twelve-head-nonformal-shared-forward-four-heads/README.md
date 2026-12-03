# Original real DIRK14 M6 (2,2): four forward heads by the literal cubic quotient

**Scope.** Assume an original real ordinary 19-stage lower triangular order-14 RK tableau, full \(E_{11}\), the actual \(M_6\) double gain, \(k=z=2\), live numerical \(q,bw\), exactly twelve actual head labels, the unique proper formal clean \(a\) unheaded, and an escaping fourth. Work only in the **proper nonformal unheaded** shared reverse clock \(\theta\ne0,1,a\) of the [placement theorem](../dirk14-m6-two-two-live-bw-escaping-twelve-head-headless-remaining-placements/README.md). There is **no condition on the first return to \(\theta\)**. The first four distinct nonzero weighted detections in the causal quotient below are genuine original forward heads. Their normalized clock and amplitude formula is exactly that of the four inverse heads, with the original \(a,\theta\) in place of their reflections. This packet does not compare the two real parameter sets.

## 1. Causal compensation of the actual grade-three vector

The placement theorem gives \(h=Ac^2-c^3/3=h_0 1_\theta,\ h_0=\theta^3/6\ne0\); both forward core dimensions and both reverse axes are at \(\theta\), where there are four original physical raws. The [actual first-three proof](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-first-three-heads/README.md) places the first \(\theta\) at literal raw2, and the first three distinct nonzero exterior detections at raws3,4,5, all genuine heads. Their original measured \(v\) is \(v=Ah-\theta h/2\). Its four values at \(\theta\) are distinct, with \(v_2=0\). Write \(p=2\). Define
\[
 QZ=(Z_p/h_0)h,\qquad
 \pi Z=\text{the retained coordinates of }(I-Q)Z,\qquad
 E=\text{zero insertion at }p .
\]
Thus \(E\pi=I-Q,\ \pi E=I\), and \(Q\) is causal and clock-commuting: its one input is the earliest \(\theta\) raw, and its only outputs are at the same clock. The retained order is the original order with \(p\) omitted. Set
\[
 X=C/\theta\text{ on retained rows},\qquad
 T=\pi A E/\theta,\qquad
 \beta=\pi{\bf1},\qquad R=\pi v/(\theta h_0).
\]
Here \(\beta\) is the scalar-input source, **not** the ordinary output weights: it is one on every exterior raw, even at numeric zero, and zero on all three retained \(\theta\) raws. The matrix \(T\) is lower triangular in retained order, as follows by composing the original causal maps. Its diagonal is the original one divided by \(\theta\): the only output compensation subtracts a multiple of earlier row \(p\), which has no later diagonal column. The scaled coordinate \(X\) is unaltered on every retained row. In particular \(R\) is a fixed nonzero multiple of \(v\) on every exterior head and is nonzero at all three retained \(\theta\) raws. No original condition is transferred to a smaller nonlinear RK tableau.

For a polynomial \(P\) let \(IP\) denote its primitive from zero in the scaled variable. The unprojected vector
\[
 V_P=\theta^{-1}A P(C/\theta){\bf1}-(IP)(C/\theta){\bf1}
\]
is a genuine forward pure error in \(F_{\deg P+1}\): verify each scalar power by its standard rooted model and linearity. The identity is valid already before compensating. Since \(Q P(C/\theta){\bf1}=P(1)h/h_0\) and \(\pi Ah=\pi v\), the exact retained relation is
\[
                T(\beta P)-\beta IP=\pi V_P-P(1)R.             \tag{1}
\]
In particular actual \(Ac=c^2/2\), \(Ac^2=c^3/3+h\), and \(\pi h=0\) give
\[
      T(\beta X)=\beta X^2/2-R,\qquad
      T(\beta X^2)=\beta X^3/3-R .                            \tag{2}
\]
All operations are linear in the original vector before products by known clocks. They do not discard a \(\theta\) input in the original tableau.

The actual \(F_4=\operatorname{span}(h,v)\), \(F_5=\operatorname{span}(h,v,Cv)\) and \(F_6=U_f+w\mathcal P_2\) give the following retained caps, including at the three interposed \(\theta\) raws:
\[
 \operatorname{deg}P\le3:\ R\mathcal P_0;\qquad
 \operatorname{deg}P\le4:\ R\mathcal P_1;\qquad
 \operatorname{deg}P\le5:\ R\mathcal P_2+\mathbb R U .
                                                               \tag{3}
\]
Here \(U=\pi(1_\theta v)\) is supported only on these three raws. Indeed \(U_f=\operatorname{span}(h,1_\theta v)\); both are literally local, independent by the distinct amplitudes, and \(v=w+u\) for \(u\in U_f\). Consequently \(\pi F_6\subset R\mathcal P_2+\mathbb R U\), since multiplication by the clock is scalar on the local vector. The correction \(-P(1)R\) in (1) fits all three caps. Also \(TR\in R\mathcal P_1\), using the actual \(Av=L(c)v\) and \(v_p=0\). More generally \(T\pi F_j\subset\pi F_{j+1}\) for \(j\ge3\) whenever the flags are used here: \(E\pi=I-Q\) adds only a multiple of \(Ah\in F_4\). Thus, in particular, \(T(R\mathcal P_1)\subset R\mathcal P_2+\mathbb R U\) by the actual grade-five advancement. This does not assume \(A1_\theta v\) lies in a numerical or grade-eight space.

## 2. Fourth nonzero exterior detection, not a restriction on raw6

Let the first three nonzero weighted retained labels (source \(\beta\)) have scaled values \(A,B,Z\). They are the three original heads noted above. For \(m=3,4\) take the scalar hull \(p_m=X\prod_{j=1}^{m-1}(X-x_j)\) of zero and the earlier distinct weighted detections. For \(m=4\) the fourth distinct nonzero detection exists: there are twelve distinct head labels, at most one numeric-zero head, and the whole exterior head support has \(\beta=1\). It cannot be the literal last terminal: several distinct head labels remain after the first three, all before that terminal. Both \(T(\beta p_m)\) and any causal composition on \(\beta p_m\) vanish through the predecessor detections; the input actually vanishes on that entire physical retained prefix, including any intervening \(\theta\) return with \(\beta=0\), any numeric-zero exterior with \(p_m(0)=0\), or any repeat of a previously detected label. This is not a statement that all those raws are the same trace, nor that they can be deleted.

The genuine vector
\[
        \mathcal K(\beta p_m)=(XT-TX-T^2)(\beta p_m)
\]
lies in \(R\mathcal P_1\) for \(m=3\) and in \(R\mathcal P_2+\mathbb R U\) for \(m=4\). In fact write \(T(\beta p_m)=\beta I p_m+e\) using (1), (3); \(T(\beta Xp_m)\) and \(T(\beta I p_m)\) have degree at most \(m+1\) inputs, \(T e\) has the true one-grade advance above, and \(Xe\) advances the clock multiplier once. The scalar terms cancel by \(XI-IX=I^2\). Thus no scalar power beyond degree five, no \(F_7\) error cap and no grade-eight direction enters the commutator.

Before the \(m\)-th distinct nonzero weighted detection the actual commutator vanishes by physical causality. Its polynomial multiplier vanishes at the \(m-1\) earlier distinct nonzero \(R\) head rows, since \(U\) is zero on them. The degrees \(m-2\) in (3) force that multiplier identically zero. At the next exterior row \(i\), \(U_i=0\), so the commutator vanishes there too. But this is the first true nonzero input of \(\beta p_m\); its actual diagonal value is \(-T_{ii}^2\beta_i p_m(X_i)\). Therefore \(T_{ii}=0\), over the reals, for the third and fourth detections. These are zero original forward diagonals, not diagonals in a speculative transformed stage-order scheme.

The fourth is itself a genuine head. The only possible other proper exterior is the literal singleton \(a\): away from \(\theta\) the actual numerical trace is full on each raw block, with only the one formal clean there. At numeric 1 the only possible unheaded exterior is the last literal terminal already ruled out; numeric zero cannot be this detection. At the clean singleton \(i\) with clock \(a\), the original grade-six lift \(e_i+P_a(1)e_s=P_a(c)+F_6\) of the [fixed clean primitive proof](../dirk14-m6-two-two-live-bw-escaping-isolated-three-raw-carrier/README.md) has an actual advance with \(F_7\)-error zero at \(i\), and the original \(Ae_s=0\). It forces \(A_{ii}=I P_a(a)=(\beta_a-\beta_1)/2>0\) in the original clock by that proof, with \(\beta_a,\beta_1\) the fixed Lobatto masses (not the retained \(\beta\) vector). This contradicts the zero diagonal. Thus at the fourth detection \(\beta_i=1,\ R_i\ne0\) as at the first three.

## 3. Original four-head ratios and the same polynomial family

Normalize the four detected clocks by their literal first exterior clock \(t=c_3\ne0\), giving \(1,x,y,u\). The first-three proof already gives \(y=-x(x+1)/q(x)\), \(q(x)=x^2-4x+1\ne0\). In this new scale, scale \(T\) by the same factor as \(X\); this just renormalizes the coefficients of (3), not any actual \(R\) ratios.

For completeness the precise transfer of the earlier polynomial computation is as follows. Write \(p_3=X(X-1)(X-x)\), \(p_4=(X-y)p_3\) in the new scale. The genuine degree-three error \(T(\beta p_3)-\beta I p_3\) is \(L R\) with \(L\ne0\), since it is \(-I p_3(1)\ne0\) at the first head (the guarded \(x\ne1/2\)). The degree-four error for \(Xp_3\) is \(L\phi R\). Because \(T(\beta p_3)\) and \(T(\beta Xp_3)\) vanish at all first three heads (the third has actual zero diagonal), \(\phi\) is the same first-two affine interpolation of \(I(Xp_3)/I p_3\) as in the [inverse fourth read](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-five-inverse-heads/README.md), section 2. In particular \(I p_3\ne0\) at each of the three, since \(L R\ne0\) there. Therefore the quadratic multiplier \(\psi\) of the degree-five error \(T(\beta Xp_4)-\beta I(Xp_4)\) is exactly the same interpolation at \(1,x,y\) of \(I(Xp_4)/I p_3\). Its possible \(U\) term vanishes at all these exterior rows. At the fourth the true zero diagonal and earlier zero input give the two equations \(T(\beta p_4)=T(\beta Xp_4)=0\). Again \(U=0\) there. The identical undivided eliminant
\[
            (\phi(u)-y) I(Xp_4)(u)-\psi(u) I p_4(u)=0
\]
thus applies without any additional slope or pure-row assumptions. Its factors and distinctness guards in the cited section give
\[
                u=-\frac{x(x-2)(x+1)(2x-1)}{(x-1)^2 q(x)}.
\]
The golden fibre makes \(u=y\) and is excluded by the original distinct detections. It earns \(\phi(u)-y\ne0\), precisely as in the [four inverse poles](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles/README.md), section 1. The true ratios of \(v\) at the second/third/fourth relative to the first therefore equal the exact \(R_x,R_y,R_u\) of that section: they come from \(I p_3(x),I p_3(y)\) and \(I p_4(u)/(\phi(u)-y)\), respectively, divided by \(I p_3(1)\). In particular no factor associated to a vanishing actual fourth amplitude is divided.

On the original exterior heads the grade-nine law is \(v=-f(c)/(g'(c-\theta))\), with \(f(T)=D(T)/(T-a)\), \(g'\ne0\). Put \(s=\theta/t\). The original four-head ratios imply
\[
       H_\zeta=\frac{f(t\zeta)}{R_\zeta f(t)}
                   =\frac{\zeta-s}{1-s},\qquad \zeta=x,y,u .
\]
All denominators are nonzero because these are original heads, \(t\ne0\), and the first nonzero exterior clock is different from \(\theta\). Hence the very same two cleared degree-five scale equations and degree-60 residual of the four-inverse-poles packet apply, now in \(\mathbb Q(a)\) and with the **forward absolute pole** \(t(x-H_x)/(1-H_x)=\theta\). The denominator cannot vanish since \(x\ne1\). This is a necessary forward family regardless of whether a \(\theta\) return came before or after the fourth nonzero weighted head. The present proof does not exclude or certify feasible members of either family.

## 4. Reproduction

Both modes verify the five mathematical pins. The small new control constructs exact lower triangular rows with the two original scalar moments and with three interleaved equal-clock returns, an interleaved numeric-zero row, and signed/nonmonotone clocks. The rewrites (1), (2) and the original diagonal map are checked by dense exact matrix products (python-flint), and independently by literal compensated rows (standard-library Fractions). The prior four-head packets supply the independently replayed scalar factorizations, now applied to the true caps above. These controls do not assume or test a candidate full tableau, and no native Lean claim is made.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
