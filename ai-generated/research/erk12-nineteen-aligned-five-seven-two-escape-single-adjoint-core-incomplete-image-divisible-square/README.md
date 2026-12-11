# A divisible cubic square requires a genuinely occupied third clock

**Theorem.** Retain the real strict width-nineteen aligned full-spread single-clock two-escape core chart with \(\lambda=0,\ \alpha\mu\ne0,\ h_1=0\). Use the genuine endpoint marker \(m=D_5(c)+e_1-e_{19}\). Suppose it is lower, \(m=a_0d+vM_2(c)\), and \(M_2\) has two distinct shared roots \(p,q\) of \(D_5\). Put \(P=D_5/M_2\). Suppose the actual square \(v^2=vR_3(c)+wQ_1(c)\) has \(Q_1\ne0\) and
\[
                    R_3-P=Q_1 U_2,\qquad \deg U_2\le2.
\]
Then \(Q_1\) must be genuinely affine with an occupied root \(\tau\notin\{p,q\}\). The third-adjoint pool at \(\tau\) is nonzero, in particular \(P(\tau)\ne0\). Each of \(p,q\) has three distinct nonzero-weight living \(v\)-statuses; \(\tau\) contains at least two living nonzero reads of \(w+vU_2(c)\). The claims apply only under the stated divisibility and distinct shared roots; no claim is made when \(Q_1=0\) or the divisibility is absent. The unrestricted real ERK12 interval remains **19–20**. Written exact proof, not native Lean.

## 1. Find the genuine pure column and enumerate its support

The [near-full raw-census theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-incomplete-image-raw-count/README.md) gives \(d=d_2e_2\) and, for \(h_1=0\), \(e_1\in E_6\) with its exact fixed endpoint model and \(b_1=1/42\). The [two-escape structure](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) gives the opposite endpoint model \(XD_5(X)\), \(b_{19}=1/42\), and the clock preimage \(F_5=\{z\in F_6:Cz\in F_6\}\). Hence \(m\in F_6\) and \(Cm=F(c)-e_{19}\in F_6\), so \(m\in F_5\), just as in the endpoint-contrast argument but without an invertible ordinary diagonal.

Every physical row outside the endpoints, literal stage 2 and the two hosts has \(v_i=P(c_i)\) from \(m=a_0d+vM_2(c)\). Let \(u=w+vU_2(c)\). This is a true pure grade-five column with nonzero \(w\)-component, and the actual square gives
\[
                           Q_1(c)\odot u=v\odot(v-P(c)).
\]
The three exceptional physical rows \(1,2,19\) have \(u_i=0\), since each has zero true \(v,w\)-read. Thus the support of \(u\) is contained in the two host labels and the numerical zero of \(Q_1\), if any.

If \(u\) had at most two active numerical labels, then \(u,Cu\in F_6\) would span all its clock-localized components by interpolation on those labels. Their span would be clock invariant and contained in \(U=\mathbb Rd\), contradicting the nonzero \(w\)-component. Consequently \(Q_1\) is affine with a root \(\tau\) distinct from \(p,q\), and \(u\) has nonzero individual coordinates at **all three** labels \(p,q,\tau\). In particular \(Q_1(p)Q_1(q)\ne0\).

## 2. Two elementary moment arguments

For a clock \(y\), an ordinary pooled value means the sum over all physical peers at that numerical value, retaining their individual \(b_i\). Let \(\omega_y\) denote the fixed nonzero Lobatto weight at \(y\in\{p,q\}\).

Because \(u\) is pure of grade five, its ordinary pools all vanish (use the zeroth through second moments on its three support labels). Because \(u^{\odot2}\) is pure of grade ten, its ordinary pools \(K_y=\sum_{c_i=y}b_i u_i^2\) satisfy
\[
            K_p+K_q+K_\tau=pK_p+qK_q+\tau K_\tau=0.
\]
If any \(K_y\) is zero, all three are zero.

Fix one host \(y\in\{p,q\}\). The numerical column \(v-P(c)\) has scalar model \(-P\) and grade at most three. Its first three powers have paid ordinary moments against both \(1\) and \(c\). They are supported, for purposes of ordinary weights, on the endpoints and the two hosts. The literal endpoints contribute exactly the fixed Lobatto values since \(v_1=v_{19}=0\) and \(b_1=b_{19}=1/42\). The other three fixed interior nodes are zeros of \(P\). Separating \(p,q\) by the two moments gives
\[
                   \sum_{c_i=y} b_i (v_i-P(y))^j
                       =\omega_y(-P(y))^j,\qquad j=1,2,3.       \tag{1}
\]
Here \(P(y)\ne0\), since \(D_5\) has simple roots.

There are at most three living \(v\)-statuses at \(y\). Indeed a living stage has \(d_i=0\), and \(Q_1(y)\ne0\) makes \(w_i\) a fixed quadratic function of \(v_i\). The localized features \(1,d,v,w\) therefore have rank at most three on representatives chosen one per \(v\)-status. A local annihilator supported on such representatives cannot be a nonzero multiple of \(h\): if \(h\) is at this clock, at least two of its physical reads lie in the same \(v\)-status by \(h\odot v=\chi h\). The maximal invariant row space of \(W\) is \(\mathbb Rh\). This proves the three-status bound without merging physical sites.

If \(K_y=0\), then \(Q_1(y)^2K_y=\sum b_i v_i^2(v_i-P(y))^2\) and (1) give the fourth moment \(\sum b_i(v_i-P(y))^4=\omega_yP(y)^4\). Weighting by one factor of \(v_i-P(y)\) gives four moments at at most four support values (the three living statuses plus the fixed target \(-P(y)\)). Thus every ordinary pooled status other than \(v=0\) or \(v=P(y)\) has zero weight. At a host off the \(h\)-clock that is impossible if \(u\) has support there: distinct physical peers cannot have the same \(v\)-value, since this would give equal \(1,d,v,w\)-features and a nonzero localized contrast outside \(\mathbb Rh\); every such peer is living, since the only possible raw nonorigin site other than literal 2 is \(h\)-active. An off-\(h\) host exists because \(p\ne q\). Thus \(K_p,K_q,K_\tau\) are all nonzero.

In particular each host has three distinct living \(v\)-statuses with nonzero pooled ordinary weights, none equal to \(0,P(y)\). Otherwise weighting (1) by one factor of \(v-P(y)\) would give three moments on at most three support values including the fixed target, forcing the fourth moment too, contrary to \(K_y\ne0\). These statuses also force a nonzero pooled \(g\)-read. To see this, let \(T\) be the monic cubic with roots the three actual values \(v_i-P(y)\). Its constant term is nonzero, and \(T(-P(y))\ne0\). Summing \(b_iT(v_i-P(y))=0\) and using (1) gives
\[
           T(0)\left(\sum_{c_i=y} b_i-\omega_y\right)
                         =-\omega_y T(-P(y))\ne0 .
\]
Therefore \(\sum b_i v_i=P(y)(\sum b_i-\omega_y)\ne0\) at this clock. The identity \(Bv=\beta h+\alpha g\) then gives a nonzero pooled \(g\)-read because the pooled \(h\)-read vanishes.

## 3. The third clock cannot be third-adjoint silent

At \(\tau\), the ordinary pooled \(u\)-read vanishes and \(K_\tau\ne0\), so at least two distinct living physical sites there have \(u_i\ne0\).

If the \(g\)-pool at \(\tau\) were zero, there would be at least eight other distinct nonzero \(g\)-labels besides \(p,q\), since \(g\) has zero scalar moments through degree eight and nonzero pools at \(p,q\). The mandatory physical inventory would already fill the tableau:
\[
  6\text{ living host peers }+\ 2\text{ living }\tau\text{-peers }+
  8\text{ separate }g\text{-labels }+\ 2\text{ endpoints }+\ 1\text{ raw stage }2
  =19 .
\]
The two endpoints and raw stage 2 have zero \(g\)-read by the true core products, so none is counted twice.

There is no room in this exact inventory for the nonzero one-clock row \(h\). If its clock is \(p\) or \(q\), the three living statuses there are distinct and the \(h\)-support needs at least two different physical peers with the same \(v\)-read. If its clock is outside \(\{p,q,\tau\}\), the eight remaining \(g\)-slots have distinct numerical labels, and \(h\) is zero at the endpoints and stage 2. If its clock is \(\tau\), both of the two living \(\tau\)-peers are \(h\)-active. The exact pairings \(h\mathbf1=0,\ hu=0\) make their \(u\)-values equal, so the zero pooled ordinary \(u\)-read forces \(K_\tau=0\), also impossible. The \(g\)-pool at \(\tau\) is therefore nonzero. Since the pooled \(h\)-row is zero and every ordinary contribution to \(Bv\) at this nonhost clock is \(b_iP(\tau)\) or zero, this further gives \(P(\tau)\ne0\).

## Replay

Small exact symbolic check of the three-status moment identity; all physical support and rank claims are proved above.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
