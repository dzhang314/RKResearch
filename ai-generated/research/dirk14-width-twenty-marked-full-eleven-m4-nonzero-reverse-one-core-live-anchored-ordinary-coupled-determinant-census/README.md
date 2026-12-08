# Full-eleven M4-double: exact determinant saturation for a coupled ordinary head

**Scoped reduction.** In the original real ordinary order-fourteen width-twenty full-eleven \(M_4\)-double tuple \((13,15,16,17,19,20)\), with one reverse invariant line, live numerical \(q\)-pools and anchored \(C(2)\), let the genuine ordinary head product be
\[
                              b\odot h=u_b+\gamma(C)q,\quad u_b\in U_r .
\]
For \(z=\dim U_f\), its polynomial \(\gamma\) has degree at most \(z-2\), and suppose \(\gamma\ne0\). We give the exact number of local head and clean coordinates, and the rational ordinary-to-signed contrast. This holds for either reflected cubic and with no hypothesis on the lower pure ranks or multiplier invariance. No exclusion of the coupled chart is asserted here.

The principal identity is the determinant of a \(2\times2\) matrix of actual local pairing transforms. It counts two independent residual directions at any shared fixed ordinary/head label and pays one numerator root for each missing fixed grid node. The inequalities exhaust the entire residual dimension, so no additional non-grid head-dead coordinate is available.

## 1. Three genuine rational transforms

Use the [one-core profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md) and the anchored terminal/grade facts of the [uniform ordinary-invisible proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-ordinary-invisible-all-ranks-complete/README.md), before its ordinary-invisibility premise. In particular
\[
 F_6=U_f+h\mathcal P_{5-z},\quad F_7=U_f+h\mathcal P_{6-z},\quad
       e_s=G(c)+u_s+hS(C),\quad G=xD,\quad \deg S\le6-z .
\]
The terminal is fixed and pure origin values zero from \(C(2)\); the genuine local \(E_7\)-trace is \(\mathcal V_x=(U_r|_x)^\perp=\operatorname{span}(1_x,U_f|_x,h_x)\). The local criterion gives \(bU_f\subset U_r,\ q^{\mathsf T}U_f=0\), and localized \(U_r\) rows sum to zero. All signed scalar moments through degree ten and head moments through degree \(9-z\) are paid by the true reverse/forward strips, independently of ordinary coupling.

The ordinary head cap follows directly by comparing the genuine \(b C^{5-z}h\in M_6=U_r+q\mathcal P_3\) with \(bh\in M_6\) on the many live \(q\)-labels off the reverse core. Thus the initially degree-at-most-three \(q\)-coefficient of \(bh\) has degree at most \(3-(5-z)=z-2\); when \(z=1\) it is zero. In the coupled case \(z\ge2\).

Write the genuine numerical pools \(B_x=[b]_x,Q_x=[q]_x,H_x=[qh]_x\), and their rational transforms \(T_B,T_Q,T_H\), where \(T_X(\zeta)=\sum_x X_x/(\zeta-x)\). The terminal and ordinary coupling give
\[
 G(x)Q_x+S(x)H_x=0,\qquad
             G(x)B_x+\gamma(x) S(x) Q_x=b_s 1_{x=1}.
\]
The corresponding head ordinary transform is \(T_{bh}=\gamma T_Q\), since signed polynomial remainder terms vanish by the true moments. The scalar equality similarly gives \(GT_Q+ST_H=0\). If \(H=0\) identically, \(Q\) would be supported at only seven roots of \(G\), contrary to the at least twelve live signed scalar labels, so \(T_H\ne0\).

Let \(\omega_r\) be the positive eight-node Lobatto weights on the fixed set \(\mathcal G=\{1\}\cup\{G=0\}\), and \(T_\omega=\sum_{r\in\mathcal G}\omega_r/(\zeta-r)\). The actual terminal ordinary pairing gives \(b_s=\int_0^1 G(x)\,dx=\omega_1\): the localized invariant term has zero ordinary sum and the head term gives \(q^{\mathsf T}\gamma(C)S(C)1=0\), since \(\deg(\gamma S)\le4\). The same calculation uses the ordinary degree-thirteen exact scalar quadrature. When lifting the second local terminal relation to rational transforms, the polynomial remainder of \(G T_B\) is precisely that of \(G T_\omega\) by their true scalar moments, and \(\gamma S T_Q\) has no signed remainder. Hence
\[
              G T_B+\gamma S T_Q=G T_\omega,\qquad
              T_Q=-\frac{S}{G}T_H,\qquad
                   T_B=T_\omega+\frac{\gamma S^2}{G^2}T_H.         \tag{1}
\]
In particular the following rational determinant identity holds:
\[
          \det\begin{pmatrix}T_B&\gamma T_Q\\ T_Q&T_H\end{pmatrix}
                            =T_\omega T_H.                       \tag{2}
\]

## 2. Exact local dimension saturation

At each numerical clock let \(r_x=\dim(\mathcal V_x/U_f|_x)\), so \(0\le r_x\le2\) by its actual unit/head generators and \(\sum_x r_x=19-z\). The matrix residue of the left side of (2) at \(x\) is the genuine \(2\times2\) local pairing matrix of ordinary and signed rows against unit and head; both rows annihilate the local \(U_f\). Thus its matrix rank is at most \(r_x\). Here \(\gamma T_Q\) is the actual ordinary head transform, not an unevidenced scalar multiplier at a zero.

Let \(m\) be the number of distinct \(H\)-live labels, and \(k\) the number of fixed grid labels with \(r_x=0\) (missing grid labels). At every live head \(r_x\ge1\). At a fixed grid node \(r\) with \(H_r\ne0\), (2) has double-pole coefficient \(\omega_rH_r\ne0\), so its actual residue matrix has nonzero determinant and \(r_r=2\). At any represented fixed grid label without \(H\), \(r_r\ge1\) by definition. Therefore
\[
                              m+8-k\le19-z .
\]
Conversely at every missing grid node all local pairings vanish, making the left determinant analytic there. The simple pole of \(T_\omega\) forces \(T_H(r)=0\) at each such node. Write \(K\) for the monic hull of the \(m\) live head labels. The genuine signed head moments imply that the numerator of \(T_H\) over \(K\) has degree at most \(m-(11-z)\). It is nonzero and has at least \(k\) distinct roots from the missing grid (none poles of \(K\)). Thus \(m\ge11-z+k\). Combined with the previous dimension inequality this forces equality everywhere:
\[
            m=11-z+k,\qquad
                 T_H=\eta\,E/K,\quad \eta\ne0,\qquad
           E(x)=\prod_{r\in\mathcal G,\ r_r=0}(x-r),\quad \deg E=k .
                                                                    \tag{3}
\]
Every represented non-grid label is exactly one \(H\)-live direction; every represented fixed grid label has one clean direction, and exactly one additional head direction iff \(H_r\ne0\). No extra residual at any other label is possible.

For the last statement, at a represented fixed grid label without \(H\), the local residual dimension is one. Its head must be zero: if nonzero, the scalar signed coefficient is zero by \(H_r=0\), hence also \(Q_r=0\); the ordinary head coefficient then gives zero ordinary coefficient. All local pairings would vanish, making the determinant analytic there, whereas \(T_\omega T_H\) has a simple pole by (3) and nonzero \(\omega_r\). Thus its head is dead and unit nonzero, giving a normalized clean. At a shared head-live grid label the actual two independent residual unit/head pairs can be split by a lower triangular same-clock shear into one head-dead normalized clean and one unchanged live head, as in the universal invisible proof. At non-grid live labels the single residual \(g\ne0\). Use the actual causal earliest-pivot bilateral maps as in that proof, with literal origin and separate terminal unchanged. This yields the exact numerical array with \(8-k\) clean coordinates on represented fixed nodes and \(11-z+k\) head coordinates at distinct labels, not a claim of smaller-tableau order. Ordinary head coefficients need not vanish in this array.

## 3. Missing grid and the actual shifted ordinary contrast

The literal origin and terminal are represented, so every missing grid node is a proper root \(r\) of \(G\). At such a node \(T_H\) has a simple zero by (3). Formula (1) expresses \(T_B\), analytic there, as \(T_\omega+\gamma S^2 T_H/G^2\). Therefore \(\gamma(r)S(r)\ne0\), because otherwise the added term cannot cancel the simple nonzero \(T_\omega\)-pole. Conversely at a represented root \(r\) of \(G\), \(\gamma(r)S(r)\ne0\) would imply \(H_r=0\) by the actual terminal head relation, so \(T_H(r)\ne0\) by (3). Its contribution in (1) would then have a nonzero double pole, impossible for the transform of actual scalar pools. Hence the missing fixed roots are exactly the roots of \(G\) at which \(\gamma S\) is nonzero. In particular
\[
                  E\ \text{is proportional to }G/\gcd(G,\gamma S),
              \qquad k\ge3
\]
by squarefreeness of \(G\) and \(\deg(\gamma S)\le4\). Thus the nonzero coupled chart has at least three missing fixed proper nodes, and at most three represented proper cleans.

For completeness the reduced rational multiplier
\[
                        \lambda_b=-\gamma S/G=V/E,\quad \deg V\le k-3
\]
is defined at every retained label (all its possible poles are precisely the missing fixed nodes). Use the actual sheared clean/head array of §2, with scalar/head columns \(\beta,g\) and covectors \(b_*,W\). At a non-grid live head, rank one and its true scalar/head pair give \(b_{\mathrm{head}}/W_{\mathrm{head}}=\gamma Q_x/H_x=\lambda_b(x)\): first use the ordinary local head product, and the signed terminal relation or its rational residues. At any represented fixed live head, the same ordinary local pairing after the shear is \(b_{\mathrm{head}}g=\gamma Q_x\), while \(W_{\mathrm{head}}g=H_x\), so that same ratio follows by residues of \(T_Q=-(S/G)T_H\) (the reduced \(S/G\) is defined at a shared live root). At its accompanying clean, the nonzero determinant residue of (2), together with these coefficients, gives
\[
                         b_{\rm cl}-\lambda_b(x)W_{\rm cl}=\omega_x .
\]
Indeed \(B_x=b_{\rm cl}+b_{\rm head}\beta_{\rm head}\), \(Q_x=W_{\rm cl}+W_{\rm head}\beta_{\rm head}\), \(H_x=W_{\rm head}g\), and the determinant \(B_xH_x-\gamma(x)Q_x^2=\omega_x H_x\) reduces to this identity. At a represented fixed clean without a head the same formula follows from the scalar residue of \(T_B=T_\omega+\lambda_b T_Q\); \(\lambda_b\) is defined there. The terminal is included.

Thus the **actual projected ordinary contrast**
\[
                           E(C)b_*-V(C)W
\]
is supported only on the represented cleans, with value \(\omega_r E(r)\) at each. Its scalar and signed degrees are \(k\) and at most \(k-3\); this is a genuine projected reverse scalar/marked input of grade at most \(\max(k,4)\) (a constant \(q\) belongs to \(M_4\) even when \(k=3\)), not a fictitious positive ordinary weight assumption on all stages. This reduction and the exact census are available without any moving-fourth profile or actual amplitude-invariance hypothesis.

## Replay

The pinned original rank dispatch and anchored proof pay the genuine local trace, terminal, moment caps, and fixed Lobatto arithmetic. The new work is exact rational and local rank algebra, with no new numerical specialization, finite search or unrestricted whole-tableau Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
