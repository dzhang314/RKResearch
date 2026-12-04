# The cubic reflected defect cannot be confined to the leading proper clock

**Scope.** In the actual real ordinary order-14 20-stage lower-triangular rank \((e_6,e_7,e_{11})=(13,14,20)\), non-\(C(2)\) three-cleared-mask \(f_4=4\) cell, assume nonzero ordinary moving coupling and singleton exterior terminal. The following are covered: invariant rank two; invariant rank three with one irregular pole and both charged directions literal repeats; and invariant rank three with one irregular pole having four distinct heads and carrying one of the two charged directions. In all these cases the true \(D_3\) has **nonzero components on both** of the first two distinct weighted proper reflected clocks. This rules out the entire first-localized branch, whether either literal pair's ordinary weights cancel, whether the charged clocks are poles, and wherever their original partners occur. Arbitrary signed and zero ordinary weights are allowed. No general 20-stage exclusion is asserted.

## 1. Calibration at the third actual weighted proper clock

Use the [fifth-defect chronology](../dirk14-width-twenty-unmarked-three-masks-d5-third-clock-gate/README.md) and its definitions. Write \(u,v,x\) for the first three distinct nonzero reflected clocks with nonzero ordinary weight in physical reflected order. There is a fourth such clock: otherwise a nonzero polynomial of degree at most three vanishing at all weighted proper clocks would have zero signed moment against \(Yb\) for its square, while the exact scalar moments give the strictly positive \(\int_0^1 yP(y)^2\,dy\) (within degree seven).

The two actual clock-local directions \(\kappa_0,\kappa_1\) span \(K\), one per leading proper clock. Each is either its literal later-minus-earlier equal-head difference or the null of \(1,w,w^2\) at four distinct heads. The first weighted row \(q_j\) on its respective group has nonzero \(b\) and nonzero \((\kappa_j)_{q_j}\). Define \(\tau_j=b_{q_j}/(\kappa_j)_{q_j}\). The true row relations are
\[
                 \kappa_j A=B_{j0}\kappa_0+B_{j1}\kappa_1+\lambda_j\beta,
                 \qquad \beta_i=y_i b_iw_i .
\]
The \(D_3\) coefficient on \(\kappa_0\) is nonzero from the actual first pivot. Suppose it is entirely on \(\kappa_0\). Then \(\lambda_0=0\) and \(\lambda_1\ne0\), by the actual moving map's kernel. Put \(a=\tau_1\lambda_1\ne0\). The pinned chronology pays the true older taps at the third pivot: zero from \(u\), and \(a x b_i w_i\) from \(v\). It also gives \(x=2v\). In particular \(u,v,x\) are pairwise distinct, and the third head is nonzero.

The actual \(D_2=0\), \(D_3,D_4\in K\), \(D_5=D_5^K+\gamma\beta\) all hold as in the pinned packet. On the third pivot the local defects vanish, so the exact two-clock recurrence at output \(x=2v\) gives
\begin{equation}
                     a w_i=2/3,\qquad \gamma w_i=x^4/120,
                     \qquad \gamma=(3/2)a x^4/120\ne0. \tag{1}
\end{equation}

The third-clock calculation can be reused for any linear combination of rows at a single nonzero output clock \(y\ne x,v\), with ordinary scalar weight residual \(d\) and weighted head residual \(h\), under the following precise conditions. Its contributing proper clock samples are contained in \(v,x,y\); the true weighted tap at \(v\) is \(a y h\); its degree-one through degree-three primitive reads equal \(d\) times the scalar primitive; and its degree-four read has exactly the additional residual \(\gamma y h\). Apply the polynomials \(P(X)=X(X-x)(X-y)\) and \(XP\), as in the pinned cubic calculation. The equations without dividing by \(d\) are
\begin{align}
                    12a v(v-x)(v-y)h &= d y^2(2x-y),\\
                    120\gamma h &=d y^2(6y^2-15xy+10x^2). \tag{2}
\end{align}
Using (1) and \(x=2v\), elimination gives \(12 d y^2(y-x)^3=0\). Thus \(d=0\). The first equation of (2) then gives \(h=0\), because \(a,v,v-x,v-y\) are nonzero. This includes zero and signed residual weights, without fitting a new row or tableau.

## 2. The earliest return that can change a tap

Only contributions from the two leading proper clocks can prevent application of (2) at the actual fourth distinct weighted proper pivot. We show that neither can change its form before that pivot. At a literal paired clock, call the earlier physical member a return if the pair pool is nonzero, even if that member itself has zero ordinary weight. Also count any weighted alternate-head singleton at that clock. At a charged four-distinct-head clock, count every further physical raw row as a return, even when unweighted. A canceling literal partner, or an unweighted alternate singleton, is not counted since it cannot change the corresponding weighted tap formula.

By the pinned chronology there is no such return before the third distinct weighted proper pivot. As long as there has been no return from clock \(j\), its weighted tap to any row of another clock is \(\tau_j(\kappa_j A)_i\). To verify this, if the pair pool cancels, its weights are opposite and the equality holds whether its partner already occurred or not, by original triangularity. Otherwise the only weighted row available is \(q_j\) and all other physical coordinates of \(\kappa_j\) are earlier in original order than the row being read. At a four-head group this last statement holds precisely because no extra raw row has occurred. These are identities on the actual matrix; no signed cancellation is treated as a deletion.

Suppose a first such return occurs before the fourth distinct weighted proper pivot. All earlier proper weighted labels are among \(u,v,x\) and the other leading group has not yet returned. There are two possibilities.

### The first clock returns first

Let \(i\) be its return, of output clock \(u\), and subtract from its actual reflected moment row \((\kappa_0)_i/(\kappa_0)_{q_0}\) times the actual first pivot's moment row. These two rows are at the same clock. Put
\[
 d=b_i-\frac{(\kappa_0)_i}{(\kappa_0)_{q_0}}b_{q_0},\qquad
 h=b_iw_i-\frac{(\kappa_0)_i}{(\kappa_0)_{q_0}}b_{q_0}w_{q_0}.
\]
All local parts of \(D_3,D_4,D_5\) cancel, since the only local direction at this clock is \(\kappa_0\); the actual \(D_2=0\) remains. The true weighted \(v\) tap on each row before subtraction is \(\tau_1(\kappa_1 A)_i\), since the other group is not returning. Subtracting removes its \(B_{10}\kappa_0\) term, leaving \(a u h\). The only contributing proper labels left are \(v,x,u\), so (2) with \(y=u\) yields \(d=h=0\).

If \(i\) is the other literal partner and its pool is nonzero, \(d=0\) would make that pool zero. If this is a weighted alternate singleton, \((\kappa_0)_i=0\) and \(d=0\) would make it unweighted. If this is a distinct irregular head, \((\kappa_0)_i\ne0\), so \(d=0\) would make \(b_i\ne0\), and then \(h=0\) would make \(w_i=w_{q_0}\). Each possibility contradicts the definition of the return or the distinct actual heads.

### The second clock returns first

The first clock's weighted tap to all rows of the second is \(\tau_0 B_{01}(\kappa_1)_i\), since \(\lambda_0=0\) and it has not yet returned. For a literal pair with nonzero pool, sum the actual moments of the two members; this removes the first-clock tap. For a weighted alternate singleton that tap vanishes individually. The actual \(D_2,D_3,D_4\) vanish in each of these sums, as local \(D_3,D_4\) kill the literal pair's summation and the alternate singleton. Hence the two-clock recurrence at output \(v\), with possible remaining older proper clock \(x=2v\), gives
\[
                     (\text{nonzero ordinary weight pool})\,v^3(v-2x)/12=0 .
\]
This contradicts \(v-2x=-3v\ne0\).

In the four-head case at the second clock the actual first-clock tap is \(t_u=\tau_0B_{01}(\kappa_1)_i\). The first weighted second-clock pivot and the returning row are two actual rows at \(v\). On each, \(D_3=0\), and the \(D_4,D_5\) recurrences with clock labels \(v,x\) and a marked input \(t_u\) at \(u\) are
\begin{align}
 D_{4,i}&=(v+x)D_{3,i}+b_i v^3(v-2x)/12+t_u u(u-v)(u-x),\\
 D_{5,i}&=(v+x)D_{4,i}-vxD_{3,i}
              +b_i v^4(3v-5x)/60+t_u u^2(u-v)(u-x).
\end{align}
They follow by taking the remainder of \(X^3\) and \(X^4\) under the two-node recurrence for \(v,x\), with the explicit unmatched \(u\) term. Because \(D_4\) and \(t_u\) are proportional to \(\kappa_1\) and \(v-2x\ne0\), the first equation makes \(b_i\) proportional to \((\kappa_1)_i\) on these rows. The proportionality is nonzero because the earlier pivot is genuinely weighted. In the second equation every term except \(\gamma v b_i w_i\) is then proportional to \((\kappa_1)_i\). Since \(\gamma\ne0\), the two heads are equal. This contradicts their distinctness and excludes this last type of return.

## 3. Contradiction on the original fourth pivot

Neither leading clock can return in the above sense before the actual fourth distinct weighted proper pivot. On this new row of clock \(y\), the true \(u\) tap is therefore zero (its moving coefficient is zero and its local terms have no coordinate at \(y\)); the \(v\) tap is \(a y b_i w_i\). All earlier contributing proper samples are from \(v,x\), besides the diagonal's own \(y\). The true \(D_2,D_3,D_4\) vanish and the only degree-four residual is \(\gamma y b_i w_i\). Apply (2) with \(d=b_i\ne0\) and \(h=b_iw_i\). It forces \(d=0\), a contradiction. This excludes the asserted localized \(D_3\) branch.

## Replay

The two exact modes check the homogeneous cubic elimination, the three-input correction to the two-clock \(D_4,D_5\) recurrence, and the signed baseline identities. The genuine ranks, actual clock chronology, and the scalar primitive error grades are pinned separately. No reduced method or Lean build is used.
