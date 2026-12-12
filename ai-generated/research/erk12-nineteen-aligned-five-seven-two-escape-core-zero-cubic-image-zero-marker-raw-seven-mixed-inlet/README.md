# A raw seventh stage forces a mixed eighth/ninth pair in the six-quiet zero-marker core

**Theorem.** Continue the [six-quiet zero ordinary cubic-image inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md) for the real width-nineteen aligned full-spread two-escape multiclock core. If \(N_1=0\) and \(v_7\ne0\), stages 8 and 9 consist of exactly one nonzero-\(v\) and one zero-\(v\) site, and stage 10 is clean. The grade-six affine coefficients are fixed by the eighth actual row. If stages 8 and 9 have distinct clocks, \(A_{98}=0\). The underlying compensated commutator below holds on the entire tableau in this chart. Neither the equal-clock nor different-clock mixed chart is excluded here. The unrestricted real interval remains **19–20**; the replay is exact arithmetic, not native Lean.

## 1. The actual fresh seventh row

Use \(t=c_3,\ X=c/t,\ V=v/v_3,\ W=w/(t^2v_3),\ N=A_{\mathrm{RK}}/t\). Write \(Z=\operatorname{diag}(X)\) and
\[
 f(X)=X^2(2-X),\quad T(X)=3X^2-15X+20,\quad S=X_6,\quad R=X_7.
\]
The six-quiet inventory gives the true normalized rows through 6, with \(S\notin\{0,1,2\}\), and five pairwise different nonzero-\(V\) clocks. Stage 7 is assumed nonzero-\(V\), so it cannot repeat \(1,2,S\). Its four old possibly nonzero paid donor columns (physical3–6) are the evaluations of the first four of
\[
 \mathcal B(x,v)=(x,x^2,x^3,v,x^4+(x-1)v/5)^{\mathsf T}.
\]
Here and below these are the corrected paid features: the stage-2 scalar corrections are already removed, and stage 2 has zero paid inputs. The actual five required advances are
\[
 g(x,v)=((x^2-v)/2,(x^3-v)/3,(x^4+(x-2)v)/4,
               (1-x)v,(x^5+v(x^2+x-3))/5)^{\mathsf T}.
\]
They are the same genuine core flags as in the [corrected normalized inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-seven-nine-corrected/README.md); they do not require a clean seventh stage. The first four columns recover the four old taps, and subtraction of the fifth right side gives exactly
\[
                   -(x-S)(x-2)(v-f(x))/5.
\]
Thus \(V_7=f(R)\), \(R\ne0\), and the recovered tap \(N_{76}\) is zero. Its genuine \(W_7\) is \(R^2(R-1)(3R-7)/3\), from advancing the actual driver \((X-1)V\).

The full old input matrix \(M\) on physical3–7 now has labels \(1,2,2,S,R\), with heads \(1,-4,0,f(S),f(R)\). Its determinant is
\[
 -32RS(R-2)(R-1)(R-S)(S-2)(S-1)/5\ne0.
\]
For a subsequent row write \(I_F(x,v)\) for the advance of the test input \(F\) obtained by its five old reads applied to \(M^{-1}g(x,v)\). In particular the base driver advance is
\[
 W_0(x,v)=\frac{-x^3T(x)+(14-3x^2-3x)v}{12}.
\]
The old-driver interpolation error of a prospective donor is
\[
 (x-1)v-u_{\rm old}^{\mathsf T}M^{-1}\mathcal B(x,v)
       =\frac54(x-2)(v-f(x)),\qquad u_{\rm old}=((X-1)V)_{3:7}.
\]
The replay checks these identities with the true compensated inputs and verifies the signs of the original taps. The uniform cubic fit at the four nonzero-\(V\) sites is
\[
 \mathcal V(x)=f(x)-\frac{4(x-1)(x-S)(x-R)}{(2-S)(2-R)} .
\]

## 2. Stage 8 necessarily calibrates the three affine coefficients

For \(F=X^5,X^2V,W\) the actual output form is \(s_F+VP_F+WL_F\), with \(s_F=x^6/6,0,0\), \(P_F\) cubic and \(L_F\) affine. At old clean5 we have \(L_F(2)=-1,3,0\), respectively, by its own true row. Let \(P_F^0\) be the cubic interpolating \([I_F-s_F-L_F(2)W]/V\) at the four early actual nonzero-\(V\) sites. Let \(G_3\) interpolate \((x-2)W/V\) on these same sites. Explicitly
\[
 G_3(x)=-(x-1)(3x-7)/3+(\mathcal V(x)-f(x))/12 .
\]
For a hypothetical affine slope \(\ell_F\), the true \(P_F=P_F^0-\ell_F G_3\). Thus, on stage 8, which uses only the five old donors apart from the recovered stage-2 tap, the actual equation is
\[
 D_F(x,v)=\ell_F K_*(x,v),\quad
 D_F=I_F-s_F-L_F(2)W_0-vP_F^0,\quad K_*=(x-2)W_0-vG_3 .
\]
This provides a nonzero scalar calibration without assuming either type of eighth row:

* For \(v=0\), \(K_*=-(x-2)x^3T(x)/12\). A clean stage 8 is fixed by \(F_{\rm mark}(tx)=0\), where \(F_{\rm mark}(X)=XD_5(X)\), and the earlier padded rows at \(x=0,2\) are restored by the invertible input matrix; they would give a duplicate. As \(T>0\) on the real line, \(K_*\ne0\) there.
* For \(v=\mathcal V(x)\ne0\), put \(d_x=\mathcal V(x)-f(x)\ne0\) (the fifth nonzero-\(V\) clock differs from \(1,2,S,R\)). Then \(K_*=-d_x[\mathcal V(x)+xT(x)]/12\), and the exact combined residual of \(F_+=X^5+X^2V\) is
\[
                      D_+(x,\mathcal V(x))=-d_xx(x-2)^2/6.
\]
If \(K_*=0\), its actual equation forces \(x=0\) or 2; the latter is an old raw clock, the former would give \(\mathcal V(x)=0\). Thus \(K_*\ne0\) on a raw eighth as well.

Every true \(L_F\) and \(P_F\) is now determined by this literal row. This also handles the possible nonzero-\(V\) numerical origin without dividing by \(x\).

## 3. A compensated commutator controls the ninth tap

For the linear combination \(F_*=\tfrac32(X^5+X^2V)+W\), the identity \(D_*=K_*\) is exact for every \(x,v\), verified symbolically. Section 2 therefore fixes \(\ell_*=1,\ L_*(z)=z+1\). Use the same compensated convention at literal2 and define the stage column \(\mathbf K\): its value away from literal2 is \((X-2)(V-f(X))\), and its compensated literal2 value is zero. It vanishes through literal7; the actual eighth read is nonzero in either case (a fresh clean label has \(x\ne0,2\)). On the original tableau the driver interpolation identity gives \(W=W_0+\tfrac54 N\mathbf K\). The original input \(F_*\) has coefficient one on the actual \(W\), so at a donor its true \(W\)-read can differ from the base \(W_0\) by \(\tfrac54 N\mathbf K\). The replay verifies, separately, the exact column identity using the donor's base \(W_0(x,v)\): relative to its old paid interpolation and the driver rebate \(L_*(z)\), its excess is \(\tfrac54(x-z)(x-2)(v-f(x))\). Adding the actual \(W\) excess, and using \(D_*=K_*\) for the base part, gives
\[
                         (NZ-ZN+N^2)\mathbf K=0 .
\]
This is an identity on the original stage coordinates. The rule for stage2 is either obtained directly from strict lower triangularity or from the compensated zero input and its origin predecessor. At stage9, earlier coordinates of \(\mathbf K,N\mathbf K\) vanish except possibly \(\mathbf K_8\), and \((N\mathbf K)_8=0\). Hence \(N_{98}(X_8-X_9)\mathbf K_8=0\): different clocks force zero tap.

## 4. Two clean stages 8 and 9 are impossible

Suppose stage 8 is clean, with fresh normalized clock \(a\) other than \(0,2\). The combined test \(F_+\) has slope
\[
              \ell_+=2(a-2)^2/T(a).
\]
If stage 9 is clean at \(b\ne a\), then \(N_{98}=0\). At an old label \(b=0,2\) the known padded row is forced and is a duplicate. For a fresh \(b\ne a,0,2\), the combined residual is
\[
 -\frac{b^3(a-b)(b-2)(3ab-8a-8b+20)}{6T(a)} .
\]
Both \(ta\) and \(tb\) are fixed interior roots, distinct from each other and from \(c_5=2t\). At the fully split prime 1697 the replay checks all sixty triples \((c_5,ta,tb)\) and the last bilinear factor is nonzero. Thus the combined equation cannot hold. If stage 9 is clean at the same \(b=a\), its base row already solves its equations and the combined donor coefficient is \(a^2(a-2)^2\) times \(a(a^2-6a+10)/(2T(a))\). This is nonzero over the reals because \(a^2-6a+10=(a-3)^2+1\). Therefore its ninth tap is zero, and the old input inverse restores the padded eighth row, also impossible. This covers every two-clean chronology.

Exactly five physical nonzero-\(V\) sites exist and four are already at 3,4,6,7; hence 8 and 9 cannot both be raw. With the two-clean exclusion there is exactly one of each, and 10 is clean.

## 5. One quadratic bounds the final raw clock for fixed \(S,R\)

For later use the true terminal-marker cubic \(\mathcal M\) is determined at \(1,2,S,R\) by \(F_{\rm mark}(t x)=\mathcal V(x)\mathcal M(x)\). In particular \(\mathcal M(2)=0\), since the paired clean5 at the same clock has \(F_{\rm mark}(2t)=0\). The marker difference \(F_{\rm mark}(tx)-\mathcal V(x)\mathcal M(x)\) vanishes at these four distinct clocks, leaving degree at most two after their removal. It is not identically zero. Otherwise \(\mathcal V\) is a cubic factor of the simple-root polynomial \(F_{\rm mark}(tx)\). Since \(\mathcal V(0)\ne0\) and \(\mathcal V(2)=-4\), its roots would be three of the four other fixed interior labels in normalized coordinates. The values \(\mathcal V(1)=1\) and \(\mathcal V(2)=-4\) would require their three-factor product ratio to be \(-4\). All twenty allowed choices (five possibilities for \(c_5\), four triples) are ruled out at 1697. Thus for each fixed \(S,R\) the last raw clock belongs to a genuine polynomial with at most two roots. This does not make \(S,R\) finite.

The symbolic replay uses exact rational operations throughout and the sixty and twenty finite gates use the simple fully split \(D_5\)-roots \(216,337,849,1361,1482\). No classification of the remaining mixed cases or new stage-count bound follows.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
