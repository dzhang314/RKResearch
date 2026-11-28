# Actual silent-eighth cubic and pure affine-coprime quintic exclusion

The first result is a **degree-independent necessary restriction** for the genuine physically ordinary-silent eighth in the strict ten-stage order-eight saturation, over a characteristic-zero field. In the nine-site reverse-live chart, physical first is ordinarily and reversely silent and hosts the sole nonzero quadratic defect; the remaining nine physical clocks are distinct. Physical eighth is the actual ordinary-silent but reverse-live row. In particular \(b_8=0,\ w_8\ne0\); the penultimate and terminal are ordinarily weighted. No assumption on \(\deg T,\deg S\), their common roots, or the sign of weights enters the cubic. The second result excludes both literal front phases when \(T\) is affine, \(S\propto L_5\), and \(T,S\) are coprime. It does not exclude other profiles at this stage.

## A paid physical inverse column, and the fixed gap

Let \(N=A-\gamma I,\ M=CA-AC-A^2,\ \boldsymbol w=\boldsymbol b^{\mathsf T}M\). Use the [saturated Volterra flags](../sdirk-eight-saturation/README.md) and [weighted mirror duality](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md): \(F_6=M E_4=\operatorname{Ann}(W_1)\), \(W_1=\langle\boldsymbol b^{\mathsf T},\boldsymbol b^{\mathsf T}C\rangle\), \(\boldsymbol w\in Z_2=\operatorname{Ann}(E_5)\). The two rows spanning \(W_1\) both kill \(\boldsymbol e_8\) since \(b_8=0\). Hence the actual column
\[
                 \boldsymbol v=M^{-1}\boldsymbol e_8
                 \quad\text{is in } E_4 .
\]
The matrix is lower triangular with diagonal \(-\gamma^2\ne0\). Thus \(\boldsymbol v\) is physically supported on \(8,9,10\), with \(v_8=-1/\gamma^2\ne0\). The ordinary read gives \(\boldsymbol w\boldsymbol v=b_8=0\). Also \(A\boldsymbol v\in E_5\), so \(\boldsymbol w A\boldsymbol v=0\) at the paid total grade \(2+5=7\). No assumption on a rational-profile representation of this column is needed.

Use the [actual silent-eighth reverse chronology](../sdirk-eight-silent-one-eight-reverse-live-constant/README.md#1-deflate-only-the-actual-extra-reverse-clock) and [eight-active reverse read](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption). Let \(x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u,\ d=c_8,\ k=1+2u-u^2\). The genuine gap \(u\ne0\), \(b_9=b_{10}=b\ne0\), and \(w_9/w_{10}=k\) are literal reverse facts. The paid degree-one row is \(\boldsymbol b^{\mathsf T}A=\boldsymbol b^{\mathsf T}(I-C)\): by \(W_1\) its coefficients are found by the sums against \(\boldsymbol1,\boldsymbol c\), which are already paid. At columns 8 and 9 this gives \(A_{108}=-A_{98}\) and \(A_{109}=\gamma u\), where \(A_{108}\) denotes actual row \(10\), column \(8\). Write \(\alpha=A_{98}\). The actual lower block has
\[
 M_{98}=(c-d-2\gamma)\alpha,\quad
 M_{108}=-(x-d-2\gamma)\alpha-(\gamma u)\alpha,\quad
 w_8=b(M_{98}+M_{108})=-2b\gamma u\alpha .
\]
Since \(w_8\ne0\), \(\alpha\ne0\). The literal pure reverse relation \(\boldsymbol w(C-xI)=-k\boldsymbol wN\) at the actual silent column gives \(2(d-x)=\gamma k(u-2)\), using \((\boldsymbol wN)_8=(w_9-w_{10})\alpha\). These are actual matrix entries and not an ordinary phase chosen for eighth.

The physical row-nine equation of \(M\boldsymbol v=\boldsymbol e_8\) and the paid \(\boldsymbol w(A-\gamma I)\boldsymbol v=0\), with no earlier columns in the support, are now
\[
 \gamma^2v_9=(c-d-2\gamma)\alpha v_8,\qquad
 (k-1)\alpha v_8+\gamma u v_9=0 .
\]
Eliminate \(v_9\): multiplying the second equation by \(-\gamma\) and adding \(u\) times the first gives \(u\alpha v_8(d-x+2\gamma u)=0\). All three factors before the last are genuinely nonzero. So \(d=x-2\gamma u=2c-x\), despite its ordinary weight being zero. Combine with the true silent clock law to conclude
\[
                      -2+u+4u^2-u^3=4u+k(u-2)=0 .
\]
The [native scalar module](../../lean/RKCert/ReviewedNative/SDIRK8ActualSilentEighthCubic.lean) proves the homogeneous tail calculation and exactly these cancellations. It is independent of any numerator degree. The saturated-flag identification of the two paid vector reads is source-level. Result requires the stated saturated duality and actual reverse-tail conditions; it is not an ordinary-eighth or a larger-stage theorem.

## Pure \(L_5\): both literal fronts closed

The actual silent node now pays \((x-d)h(c)=k(c-d)h(x)\) via the true affine \(b_i h_i/w_i\) relation, and \(d=2c-x\) reduces this to \(2h(c)=k h(x)\) by the genuine nonzero gap \(\gamma u\). Use the [pure \(L_5\) affine-coprime head and explicit signed cofactor](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md). The two actual early amplitudes fix \(Q=\gamma q_0+q_1X\) and the true profile is \(\gamma\Delta L_5/Q\). The actual fourth quotient \(Q_4(s)\) is a cubic after removing only the two true early-clock pads. This head depends on neither rear visibility nor a subsequent amplitude at the silent row.

The true gap \(\mathfrak h=u^3-4u^2-u+2=0\) is monic irreducible over \(\mathbb Q\) and over the quadratic \(\mathbb Q(t),\ 2t^2=1\). Over their compositum the actual penultimate polynomial
\[
                     G=2L_5(c)Q(x)-kL_5(x)Q(c)=0
\]
has exact degree \(11\) in \(\gamma\) for each front. No factor is removed, including potential pole loci. At \(p=1031,t=279,u=316\) the reductions of the two defining algebraic factors are simple; their fields are disjoint by degrees two and three, so this chooses a place of the exact degree-six compositum. Each \(G\) keeps degree \(11\) with unit leading and nonzero constant. Complete residue factor degrees are \(1,4,6\) in the star front and \(1,1,2,3,4\) in the arithmetic front.

The five true ordinary pegs are \(a=c_2,\ b=c_3,\ c=c_9,\ x=c_{10},\ \gamma s=c_4\). The actually silent eighth is not among them. Their collision-safe divided determinant for columns \(L_5,XL_5,X^2L_5,P_Q,X^3L_5\) is necessary, with \(B(\ell_5,P_Q)=Q^2\) as verified in the companion. In every retained field its gcd with the full actual fourth cubic is one. The full degrees successively make actual \(\gamma,s\) algebraic and integral over the chosen place. No denominator or physical clock difference is assumed nonzero in reduction, and no hidden tableau or weight is reduced.

Run `python3 check_pure8.py` with `python-flint==0.9.0`; it rebuilds all exact parents and complete fibers without neighboring code or network. Three scalar lemmas were checked with Lean/Mathlib `4.36.0`. The mixed affine-coprime quintic and other unresolved numerator/support patterns remain separate. The unrestricted strict SDIRK8 stage interval remains **10–11**.
