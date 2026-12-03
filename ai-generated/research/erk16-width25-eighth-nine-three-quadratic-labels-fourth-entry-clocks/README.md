# The first three head clocks are constrained when only the fourth primitive supplies the rank excess

Consider an original real strictly explicit 25-stage Runge–Kutta tableau satisfying the rooted order-sixteen conditions. Assume \(f_8=9\), the first adjoint seed is zero, \(\dim L_6=7\), and \(\mathbf d\) is supported on exactly three numerical seed clocks. Let
\[
 \begin{gathered}
 \mathbf y\coloneqq\mathbf1-A\mathbf1,\quad Y\coloneqq\operatorname{diag}(\mathbf y),\quad
 N\coloneqq A^{\mathsf T},\quad \mathbf w\coloneqq Y\mathbf b,\quad
 \mathbf d\coloneqq2N\mathbf w-Y\mathbf w,\\
 U\coloneqq\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}.
 \end{gathered}                                                               \tag{1}
\]
This note concerns the arm \(N(Y\mathbf d)\in U\). By the [third-rank theorem](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md), the fourth primitive residual \(4N(Y^2\mathbf w)-Y^3\mathbf w\) then has a nonzero class in \(L_3/U\). Let \(\mathbf h\) be that residual with its values at the three last physical seed sites subtracted by the three independent fibre rows in \(U\).

**Theorem.** Both \(\mathbf h\) and the difference between \(\mathbf w\) and its three calibrated seed contributions vanish at and after the first completed seed fibre. Let \(r\) be the first distinct clock on \(\mathbf h\) in the reversed physical chronology, and let \(rp,rv\) be its second and third distinct clocks. Then \(r,p,v\ne0\), \(p\ne1\), and \(\kappa\) defined by \(N\mathbf h=\kappa (Y-rI)\mathbf h\) satisfies
\[
 \kappa\notin\{0,1,p\},\quad \kappa p\ne1,\qquad
 v=\frac{p(\kappa-1)(\kappa p-1)}
         {\,p(\kappa-1)^2+2\kappa(p-1)^2\,}.                                  \tag{2}
\]
The denominator is nonzero. In particular the third head clock cannot be chosen freely once the second and the slope in the adjoint identity are known. No numerical ordering of these clocks or sign of the output weights is assumed. This restriction does not close the whole fourth-primitive arm.

## 1. Subtract the physical seed calibration and obtain three homogeneous equations

For each seed clock \(\alpha\), let \(\mathbf d_\alpha\) be the restriction of \(\mathbf d\) to its physical seed sites at that clock, with zeros elsewhere, and let \(j_\alpha\) be their last index. Define
\[
 k_\alpha\coloneqq w_{j_\alpha}/d_{j_\alpha},\qquad
 \boldsymbol\delta\coloneqq\mathbf w-\sum_\alpha k_\alpha\mathbf d_\alpha,\qquad
 \widehat{\mathbf v}\coloneqq
       \mathbf v-\sum_\alpha \frac{v_{j_\alpha}}{d_{j_\alpha}}\mathbf d_\alpha .
                                                                                \tag{3}
\]
The normalization commutes with \(Y\) and removes exactly \(U\). In particular \(\delta_i=0\) at \(y_i=0\), because \(w_i=0\) there and \(k_0=0\) if zero is a seed clock.

Put \(j_*\coloneqq\min_\alpha j_\alpha\). The [physical calibration argument](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md#1-subtract-the-physical-value-at-the-last-site-of-each-seed-label) gives \(\delta_i=0\) for every \(i\ge j_*\). Its proof on this suffix uses only \(N\mathbf d,N(Y\mathbf d)\in U\) and the true quadratic identity: at most two seed fibres can contribute incoming values, the sum and first clock moment of these contributions determine them, and comparison with each last same-fibre site determines \(\mathbf w\) by backward induction. It does **not** use that the fourth residual is in \(U\). The same two-moment calculation shows \(\widehat{N\mathbf d_\alpha}=0\) on the suffix: the two incoming values must match the appropriate reference, as all three reference indices are at least \(j_*\). Since the incoming \(\boldsymbol\delta\) values vanish there too, comparison of the fourth primitive with that at each reference gives \(h_i=0\) for \(i\ge j_*\). The reasoning covers a clock zero at any site.

By the [cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md), \(L_4=U+\operatorname{span}(\mathbf h,Y\mathbf h)\), \(L_5=U+\operatorname{span}(\mathbf h,Y\mathbf h,Y^2\mathbf h)\), and the class of \(\mathbf h\) modulo \(U\) has at least seven distinct nonzero clock components. Consequently \(\mathbf h\) has at least seven actual clock labels. Write
\[
                       \widehat{N(Y^2\mathbf d)}=L(Y)\mathbf h                 \tag{4}
\]
with \(L\) affine. Its slope is nonzero: otherwise \(N U\subseteq L_3\), and all primitive discrepancies of input degree at most three are already in \(L_3\). The [paid outgoing theorem](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean), with \(U\) invariant, gain two, and target \(L_3\) itself, then gives \(\dim L_3\ge3+2\), contrary to four. The [failed-block count](../../lean/RKCert/ReviewedNative/ReverseClockGain.lean) applies to \(U\) because its rows kill the constant; [genuine primitive membership](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) supplies the needed discrepancies. Also \(N\mathbf h\) and \(N(Y\mathbf h)\) vanish at the three reference indices by strictness and the earned suffix vanishing of \(\mathbf h\). They therefore equal respectively an affine and a quadratic polynomial times \(\mathbf h\), with no added term in \(U\).

Let \((v_\alpha)_\alpha\) satisfy \(\sum v_\alpha=\sum\alpha v_\alpha=0,\ \sum\alpha^2v_\alpha=1\), the unique solution by Vandermonde. Since \(N\mathbf d\) and \(N(Y\mathbf d)\) normalize to zero, the individual normalized rows are \(\widehat{N\mathbf d_\alpha}=v_\alpha L(Y)\mathbf h\). Expand the first three primitive equations using (3) and subtract their calibrated values at each seed. The incoming reference \(\boldsymbol\delta\)-reads are zero by the just-proved suffix vanishing. This gives on the entire original stage space
\[
 \begin{split}
 N\boldsymbol\delta &=Y\boldsymbol\delta/2-M_0 L(Y)\mathbf h,\\
 N(Y\boldsymbol\delta)&=Y^2\boldsymbol\delta/3-M_1 L(Y)\mathbf h,\\
 N(Y^2\boldsymbol\delta)&=Y^3\boldsymbol\delta/4+ (1/4-M_2 L(Y))\mathbf h,
 \qquad
 M_m\coloneqq\sum_\alpha k_\alpha\alpha^m v_\alpha .
 \end{split}                                                                  \tag{5}
\]
All three fibre rows are in \(U\subseteq L_3\) and have sum zero; since each fibre uses a single clock, their every scalar moment is zero. The original ordinary scalar moments thus give \(\sum_i y_i^j\delta_i=1/(j+2)\) for \(0\le j\le14\). Also \(\sum_i y_i^j h_i=0\) for \(0\le j\le11\) by the paid budget for \(L_3\).

## 2. The first and second actual head clocks fix the affine terms

If \(M_0=0\), the first equation in (5) and backward induction, using \(\delta_i=0\) at \(y_i=0\), force \(\boldsymbol\delta=0\), contrary to its zeroth moment. Thus \(M_0\ne0\). Before the first nonzero \(\mathbf h\)-entry in reversed chronology, the same induction makes \(\boldsymbol\delta=0\). At this first entry, if \(\delta_i=0\), the first equation of (5) gives \(L(y_i)=0\), while the third, with no incoming term, would give \(h_i=0\). So \(\delta_i\ne0\), its clock \(r=y_i\) is nonzero, \(k\coloneqq\delta_i/h_i\ne0\), and (5) gives \(M_1/M_0=2r/3\). The affine multiple \(N\mathbf h\) must vanish at clock \(r\) by the first physical occurrence, and thus is \(\kappa(Y-rI)\mathbf h\).

Rescale the clock and entries for this proof:
\[
  X\coloneqq Y/r,\qquad T\coloneqq N/r,\qquad
  \mathbf H\coloneqq k\mathbf h,\qquad
  G(x)\coloneqq \frac{M_0 L(rx)}{r k},\qquad
  c\coloneqq\frac1{4r^3k},\qquad \xi\coloneqq\frac{M_2}{r^2 M_0}.                \tag{6}
\]
The first clock is now one and there \(\delta_i=H_i\). The actual equations are
\[
 \begin{split}
 T\mathbf H&=\kappa(X-I)\mathbf H,\qquad T(X\mathbf H)=Q(X)\mathbf H,\quad \deg Q\le2,\\
 T\boldsymbol\delta&=X\boldsymbol\delta/2-G(X)\mathbf H,\hspace{2mm}
 T(X\boldsymbol\delta)=X^2\boldsymbol\delta/3-\tfrac23G(X)\mathbf H,\\
 T(X^2\boldsymbol\delta)&=X^3\boldsymbol\delta/4+(c-\xi G(X))\mathbf H .
 \end{split}                                                                  \tag{7}
\]
Evaluating at the first site gives \(G(1)=1/2\) and \(c=\xi/2-1/4\ne0\). Until the first new head clock \(p\ne1\), one has \(\boldsymbol\delta=\mathbf H\) by backward induction: previously processed entries then give \(T\boldsymbol\delta=T\mathbf H\) at the current site, which is zero if the current head is absent or has clock one; the first primitive in (7), along with the known zero of \(\boldsymbol\delta\) at clock zero, proves the claim. At the first site of clock \(p\), write \(t=\delta_i/H_i\). The incoming terms \(T\boldsymbol\delta,T(X\boldsymbol\delta),T(X^2\boldsymbol\delta)\) all read \(\kappa(p-1)H_i\) there. The first two primitive equations give
\[
                         pt=\kappa,\qquad G(p)=\kappa(3/2-p).                  \tag{8}
\]
If \(\kappa=0\), the third equation would give \(c=0\) there; hence \(\kappa\ne0\) and \(p\ne0\).

We also have \(\kappa\ne1\). Otherwise \(G(x)=3/2-x\) by (8), and for \(\boldsymbol\Delta\coloneqq X\boldsymbol\delta-\mathbf H\), (7) gives
\[
     T\boldsymbol\Delta=X\boldsymbol\Delta/3,\qquad
     T(X\boldsymbol\Delta)=X^2\boldsymbol\Delta/4+
                          (X^2/4+cI-\xi G(X)-Q(X))\mathbf H.                 \tag{9}
\]
The quadratic polynomial on \(\mathbf H\) vanishes at \(1,p\), since \(\boldsymbol\Delta\) is zero up to and including the first physical occurrence of each of these clocks by (8). The first nonzero \(\boldsymbol\Delta\)-entry must occur at clock zero by its first equation, and exists since \(\sum X\boldsymbol\delta=1/(3r)\ne0\) while \(\sum\mathbf H=0\). There \(H_i\ne0\), so the quadratic also vanishes at zero by its second equation. Thus the quadratic is zero identically. Now the second equation forbids any first nonzero \(\boldsymbol\Delta\)-entry at a nonzero clock: all previously seen \(\boldsymbol\Delta\)-entries would have clock zero, so \(T(X\boldsymbol\Delta)=0\) there. This contradicts \(\sum X\boldsymbol\Delta=1/(4r^2)\ne0\).

## 3. Use the third physical head site to solve for its clock

Strictness at the first sites of clocks \(1,p\) gives \(Q(1)=0\) and \(Q(p)=\kappa(p-1)\). Write the resulting identity as
\[
                   T((X-I)\mathbf H)
                         =\lambda(p-1)(X-I)(X-pI)\mathbf H .                  \tag{10}
\]
Until the third distinct head clock, the exact relations on the preceding physical sites are: \(\delta_i=H_i\) at clock one, \(\delta_i=(\kappa/p)H_i\) at clock \(p\), and \(\delta_i=0\) off the support of \(\mathbf H\). To check repeats and zero-weight rows, proceed by backward induction. At each new row under this assumption the signed incoming contribution from the earlier clock \(p\) is \(\lambda(x-1)(x-p)H_i\) by (10), where \(x=y_i/r\) is the current clock. It vanishes when \(x=1,p\), or \(H_i=0\). The remaining incoming term equals \(\kappa(x-1)H_i\), because it comes from clock one. The first primitive in (7) therefore recovers exactly the claimed values, including \(x=0\) off the head since \(\delta_i=0\) at that clock already.

At the first third-clock site let \(x=v\). Divide only by the nonzero \(H_i\), not by \(x\). The two incoming contributions of \(\mathbf H\) from \(p\) and \(1\), after this division, are
\[
 S\coloneqq\lambda(x-1)(x-p),\qquad
 B\coloneqq\kappa(x-1)-S .
\]
The three actual incoming \(\boldsymbol\delta\)-moments are \(B+(\kappa/p)S,\ B+\kappa S,\ B+\kappa p S\), respectively. Write \(D\coloneqq B+(\kappa/p)S+G(x)=x\delta_i/(2H_i)\) from the first equation. The other two equations give exactly
\[
 B+\kappa S=\tfrac{2x}3D-\tfrac23 G(x),\qquad
 B+\kappa p S=\tfrac{x^2}2D+c-\xi G(x).                                        \tag{11}
\]
Use \(G(x)\) affine with its known values at \(1,p\), \(c=\xi/2-1/4\), and the last equation at the earlier first clock-\(p\) site, \(\xi\{1/2-G(p)\}=[1-\kappa(p-2)^2]/4\). This rewrites (11), after removing its two known factors \(x-1,x-p\), as
\[
 \begin{split}
 \lambda(p-1)[3p(\kappa-1)+2(p-\kappa)x]&=p(\kappa-1),\\
 \lambda(p-1)[4p(\kappa p-1)+2(p-\kappa)x^2]
                                     &=p[(\kappa-1)x+\kappa p-1].
 \end{split}                                                                  \tag{12}
\]
These are polynomial eliminations; in the second one use \(1/2-G(x)=(1/2-G(p))(x-1)/(p-1)\) to avoid any division by \(1/2-G(p)\). The replay verifies both factorizations with exact rational coefficients. Eliminating \(\lambda(p-1)\) gives
\[
 [p(\kappa-1)^2+2\kappa(p-1)^2]x=p(\kappa-1)(\kappa p-1).
\]
If the leading coefficient were zero, \(p\ne0\) and \(\kappa\ne1\) would imply \(\kappa p=1\); but the leading coefficient would then be \(3(p-1)^2/p\ne0\). This proves the formula (2) and the nonzero denominator.

If \(\kappa=p\), the first equation of (12) gives \(\lambda(p-1)=1/3\), and (8) gives \(G(x)=p+(1/2-p)x\). With these values, (7) and (10) give
\[
 T(\boldsymbol\delta-\mathbf H)=X(\boldsymbol\delta-\mathbf H)/2,\qquad
 T(X(\boldsymbol\delta-\mathbf H))=X^2(\boldsymbol\delta-\mathbf H)/3 .
\]
The first nonzero entry of the difference can occur only at clock zero, and the second equation forbids a subsequent first nonzero entry at a nonzero clock. This contradicts \(\sum X(\boldsymbol\delta-\mathbf H)=1/(3r)\ne0\). Hence \(\kappa\ne p\).

Finally if \(x=0\) at the third head, the actual \(D\) in (11) must be zero without division by that clock. The first identity of (12) gives \(\lambda(p-1)=1/3\); at this value the explicit formula for \(D\) at zero is \((p-\kappa)/(6(p-1))\), which is nonzero. Thus \(v=x\ne0\), and the already proved formula makes \(\kappa p\ne1\).

This used only original label fibres and the true reverse chronology. It is a written structural theorem with exact coefficient replays, not an end-to-end Lean proof or an unrestricted change to the stage bound.
