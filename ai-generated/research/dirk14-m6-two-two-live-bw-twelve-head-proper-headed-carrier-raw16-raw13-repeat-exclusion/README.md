# Real DIRK14: no formal repeat at raw13 after the consecutive raw16-root fourth

**Scope.** Original real ordinary order-14 lower triangular RK, width 19, full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, twelve actual heads, escaping fourth, unique proper formal \(a\) headed, and shared proper headed \(\theta\) with four distinct amplitudes. Use the inverse retained root at literal raw16 and the [consecutive exterior fourth at raw14](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fourth/README.md). This packet excludes a repeated actual proper \(a\) at the literal next raw13, in all three cases where the first \(a\) was raw17, raw15, or raw14. No assumption of a zero fourth diagonal is used. It makes no claim about an original unit, pure carrier, or new exterior at raw13.

## 1. Two paid hull tests and one independent matching constraint

The actual retained inverse order through the proposed repeat is \(19,17,16,15,14,13\), with original \(d\)-pivot 18 removed by the already-paid linear compensation, and no other deletion. Normalize the true \(T\) and inverse clocks by \(1-c_{17}\). The true first four distinct weighted nonzero labels are
\[
                  1,x,y,u,\qquad y=-x(x+1)/(x^2-4x+1).
\]
Here \(x\) is the actual weighted \(\theta\), not the repeated formal \(a\). Write \(A\) for that formal label in normalized coordinates, one of \(1,y,u\), and \(s,t,r\) for the other three labels. The rank-two fact at the two formal raws is literal: they are both off the actual reverse support \(\theta\) and outside the \(h\) singleton, so the full raw numerical trace at \(a\) requires distinct \(v\) values. Both have nonzero compensated \(\beta\), and their \(R/\beta\) are the same nonzero normalization of their actual \(v\). On these two physical coordinates choose \(\Lambda\beta=1,\ \Lambda R=0\), with zero coefficients elsewhere. It kills \(U\), supported only at \(\theta\ne a\), and every clock-polynomial multiple of \(R\) at the formal label.

For \(p=X(X-A)(X-s)(X-t)(X-r)\) the actual inputs \(\beta p\) and \(\beta Xp\) vanish on the entire indicated prefix. Thus their true primitive errors through degree six, tested by \(\Lambda\), give \(Ip(A)=I(Xp)(A)=0\). These are the two weighted Jacobi moments for the monic cubic of \(s,t,r\) against \(X(A-X)\); the normalized moments are
\[
              M_j=\frac{A^j}{(j+2)(j+3)} .
\]
They factor out \(A^3\ne0\) from the actual moments, so the formula does not require assuming the first-clock scale positive. Let
\[
\begin{aligned}
 P &=M_3-(s+t+r)M_2+(st+sr+tr)M_1-str M_0,\\
 Q &=M_4-(s+t+r)M_3+(st+sr+tr)M_2-str M_1.
\end{aligned}
\]
Both must vanish. The interval of the primitive and all guards are real; no individual sign of a weight enters this deduction.

For a second constraint, let \(g_2\) be any polynomial of degree at most two, and let \(D_g=X(X-A)g_2(X)\). Denote \(r_z=R_z/\beta_z\) at the unique earlier weighted row of \(z=s,t,r\); all are nonzero, including the true earlier low carrier ratio (the actual \(x\) is second). The values \(z\,g_2(z)/r_z\) on these three labels agree with an affine polynomial precisely when
\[
 \sum_{z\in\{s,t,r\}}\frac{z\,g_2(z)}{r_z\,\prod_{\xi\ne z}(z-\xi)}=0 .
\]
When this happens, \(\beta D_g\) equals \(R\) times \((X-A)\) times that affine polynomial on the **whole actual prefix**. At both \(A\) copies both inputs vanish; at the literal terminal the normalized clock is zero and \(R=0\); all other reads are exactly these three weighted rows. The true \(T(R\mathcal P_2)\subset R\mathcal P_3+\mathbb R U\) and causality give \(\Lambda T(\beta D_g)=0\). But the true degree-four primitive row says this equals \(I D_g(A)\). Hence the moment functional with moments \(M_j\) is proportional to the displayed nonzero affine-interpolation obstruction on \(\mathcal P_2\). (Containment of their kernels suffices.) Compute coefficients in the Lagrange basis for \(s,t,r\): for any two tested distinct nodes \(z,w\) among them,
\[
          \frac{r_z}{z}\big[M_2-(\xi+\eta)M_1+\xi\eta M_0\big]
       =  \frac{r_w}{w}\big[M_2-(\xi'+\eta')M_1+\xi'\eta' M_0\big]
\]
where \(\{\xi,\eta\}\) is the complement of \(z\) and \(\{\xi',\eta'\}\) the complement of \(w\). Call their difference \(L\). This is an actual additional equation, not a fifth-node rate fitted to the companion. Use \(z,w=x,y\) if \(A=1\), and \(z,w=1,x\) otherwise. Their ratios relative to the true first read are then the paid earlier values \(1,\ x^3(2-x)/(2x-1),\ x^3(x-2)(x+1)^2(5x^2-14x+5)/q_2^4\) as applicable. The unknown fourth ratio is never required.

## 2. Exact fourth-coordinate eliminations with no lost leading case

For the exact calculation put \(q=x^2-4x+1\), \(H_1=x^2-3x+1\), \(H_2=7x^2-22x+7\). The original guards include \(x\ne0,1,-1,1/2,2,\ q\ne0\), and every actual \(u\) nonzero and distinct from \(1,x,y\). Clear each row by the following nonzero multipliers:
\[
\begin{array}{c|ccc|cc}
 A & P' /P & Q'/Q & L'/L & \deg_u(P',Q')&\deg_u L'\\ \hline
 1&60q&420q&60(2x-1)q^3/[x^2(x-2)^2(x-1)]&(1,1)&1\\
 y&60q^3&420q^4&60(2x-1)q^2/[x(x-1)(x+1)]&(1,1)&1\\
 u&60q&420q/u&60(2x-1)q/(x-1)&(3,3)&2 .
\end{array}
\]
The \(Q'/Q\) row at \(A=u\) divides an exact polynomial factor \(u\) with actual \(u\ne0\). The displayed degrees for the resultants are padded; at an actual degree drop a common finite root still forces the determinant to vanish. These exact resultant tests then dispatch all three locations.

* \(A=1\): \(\operatorname{Res}_u(P',Q')=-77x^6+171x^5-178x^4+115x^3-53x^2+16x-2\), and \(\operatorname{Res}_u(P',L')=3q(13x^4+3x^3-14x^2+7x-1)\). With \(q\ne0\) the remaining two polynomials are coprime (unit-leading reduction at 101 and independent rational gcd).
* \(A=y\): \(\operatorname{Res}_u(P',L')=3x^3(x+1)qH_1H_2\), so only \(H_1,H_2\) can vanish. At \(H_1=0\) the original cleared-by-\(A^3\) moment matching difference is \(L=x/12\ne0\), without needing to divide any vanished leading coefficient of \(P'\). At \(H_2=0\), the actual first moment becomes \(P=-(6ux-29x+7)/360=-x(u-y)/60\), using \(y=7(x+1)/6\). Thus \(P=0\) already forces \(u=y\), forbidden; no leading division at either \(H_2\) embedding is needed.
* \(A=u\): after removing \(10x^4(x+1)q\) and \(50x^6(x+1)^2q\), respectively, the two resultants \(\operatorname{Res}_u(P',Q')\) and \(\operatorname{Res}_u(P',L')\) are
  \[
  \begin{aligned}
  H_2(&35x^8-275x^7+887x^6-1714x^5+2242x^4\\
      &-1714x^3+887x^2-275x+35),\\
  H_2(&13x^4-62x^3+93x^2-62x+13).
  \end{aligned}
  \]
  The factors after \(H_2\) are coprime by the same degree-preserving exact check. In the remaining field \(H_2=0\), \(y=7(x+1)/6\). Both cleared Jacobi polynomials \(P',Q'\) divide exactly by \(u-y\), and their two quadratic quotients have resultant
  \[
                       \frac{15014976480-41797166400 x}{40353607}\ne0 .
  \]
  This computation is at both actual embeddings of the irreducible \(H_2\), not just at a numerical representative. Thus any common root has \(u=y\), the forbidden repeated clock at the **actual fourth** rather than at raw13.

All three repeated-formal locations at raw13 are thereby excluded. The argument uses the earlier consecutive fourth just as it stands (its nonzero actual diagonal is allowed), with no implicit assumption of a zero diagonal on either repeat.

## Replay

Both stdlib modes check the direct pins. They independently verify the resultant identities at more rational \(x\)-values than the cleared degrees (at most 18), confirm the rational or degree-preserving modular coprimalities, and replay the exact two quadratic-fibre substitutions. The included finite prime tests are of fixed integer-polynomial resultants, not any actual unknown RK coefficient. No Lean or wider width claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
