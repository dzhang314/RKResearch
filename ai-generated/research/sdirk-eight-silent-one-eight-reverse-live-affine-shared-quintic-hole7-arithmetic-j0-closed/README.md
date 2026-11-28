# Corrected actual seventh hole, arithmetic front and lost fifth slope

Over any characteristic-zero field this excludes the corrected shared-quintic nine-site chart with actual hole \(r=c_7\), arithmetic front and true fifth-amplitude coefficient \(J(s,y)=0\). The [corrected chart](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole-literal-closed/README.md) has a nonzero quadratic defect only at physical one, ordinarily and reversely silent. The other nine physical clocks are distinct, eight ordinarily active, with one actually reverse-live ordinary-silent row \(\zeta\). The shared affine/quintic ordinary hole has true \(h_7=0\) but continued \(H(r)\ne0\). The true sixth, even when \(\zeta=6\), has \(h_6=H(c_6)\); it is not a zero-amplitude sixth-hole read. No ordering or positivity is used.

## Exact first-five ingress

Use the [physical clean bridge](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole67-clean-bridge/README.md). For \(2t^2=1\), write \(a=2+2t,\ b=3+4t,\ s=c_4/\gamma,\ y=c_5/\gamma\). The \(J=0\) fifth identity forces \(y=6+4t-s\), without forcing \(h_5=H_4(y)\). Its two absolute \(s\) factors are
\[
 M_2=s^2-4s+2,\qquad
 M_4=s^4-12s^3+\frac{542}{17}s^2+\frac{196}{17}s-\frac{943}{17}.
\]
On \(M_2\) set \(t=(2-s)/2\); on \(M_4\) recover \(t=-(s^2-6s+237/17)/(-8s+380/17)\). The latter denominator is invertible in \(\mathbb Q[s]/M_4\). The replay constructs both models and checks these identities exactly, including irreducibility of both \(M_i\) over \(\mathbb Q\).

The [earlier fifth-slope packet](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-lost-fifth-slope-closed/README.md) proves its rank exclusion and actual fourth/fifth equations using **only** physical rows \(2,3,4,5\), all nonhole here. The bundled model ends at row five. If the original \(a,b\) anchor determinant \(\Delta=0\), both original Cramer numerators \(n_\alpha,n_\beta\) vanish. The \(D(s)\ne0\) fourth pivot gives a nonzero actual \(a,s\) anchor. Eliminating \(r\) between \(n_\alpha\) and that anchor's genuine fifth equation gives relative degree \(39\) in \(\gamma\), with absolute norm degree \(78\) or \(156\), coprime to the absolute \(n_\beta\) norm (degrees \(8,16\)). This excludes the whole rank-loss case without row-six input.

For \(\Delta\ne0\), the two actual graph equations \(F_4=F_5=0\) are nominally cubic in \(r\). Their \(r\)-resultant has degree \(51\) in \(\gamma\), and over the particular \(\mathbb Q[s]/M_i\) it equals \(\gamma^9 n_\beta^3\Gamma\), exactly. The removed factors are true nonzero: \(\gamma\ne0,\ n_\beta=\Delta\beta,\ \beta=b_rH(r)\ne0\). Thus \(\Gamma=0\), of relative degree \(30\) and absolute norm degree \(60\) or \(120\). No resultant from an actual sixth hole is used.

## True sixth condition, affine after its four actual pads

In the normalized clock indeterminate \(Y\), let \(h(Y)=\Delta H(\gamma Y),\ D=D(s)\ne0\), and
\[
 E_4(Y)=(Y-a)(Y-b)(Y-s)(Y-y),\qquad P_3=h-[Y^4]h\,E_4.
\]
Then \(P_3\) is the degree-at-most-three interpolant of the four **true** scaled amplitudes, including at any ordinarily silent predecessor. Write
\[
 C=\Delta L_4(\gamma Y)-\ell_L(Y)h,\qquad
 V_A=D\ell_A(Y)h+R_A(s)C,\qquad V_\tau=D\ell_\tau(Y)h+R_\tau(s)C.
\]
At actual rows these are the graph's \(\Delta Dv_A,\Delta Dv_\tau\). Define
\[
 \begin{aligned}
 M_0&=D(\Delta(Y-1)-2h),&M_1&=D(\Delta(Y^2/2-Y)-2h),\\
 M_2&=D(\Delta(Y^3/3-Y^2)-4h/3),&
 M_3&=D(\Delta(Y^4/4-Y^3)-2h)+V_\tau .
 \end{aligned}
\]
The physical stage-six constraint at \(v=c_6/\gamma\) is \(P_6(v)=0\), for
\[
 P_6(Y)=\Delta(V_A-Dh)-\sum_{j=0}^3([Y^j]P_3)M_j.
\]
It has degree at most five: \(h,L_4(\gamma Y)\) have degree at most four, the \(\ell\) are affine, and the interpolation coefficients in the sum are scalars. It vanishes separately at \(a,b,s,y\) by the same literal row reads, setting taps to not-yet-available predecessors to zero. At physical fifth only \(a,b,s\) contribute to the strict nonfirst predecessor moments, and their true amplitudes match \(P_3/\Delta\); the same argument applies at four, three and two. Thus \(P_6=E_4(\lambda_1Y+\lambda_0)\) and the true distinct sixth satisfies \(\lambda_1v+\lambda_0=0\). No nonzero slope is assumed at source level. The native Lean lemma `literalAffine` proves this padding-to-affine implication over an integral domain.

## All physical ordinary-silence placements

Use the [corrected signed nodal identity](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-signed-nodal/README.md). Here rescale \(H\) by the same common \(\Delta\); signed conditions are homogeneous in that scale. Use the mass-free functional
\[
 \mathcal J(P)=H(r)I(P)-I(H)P(r),\qquad I(X^i)=1/(i+1).
\]
This equals \(H(r)I_r(P)\) since \(I(H)=b_rH(r)\). For the eight physical nonhole clocks \(D_8=(X-c_\zeta)D_7\), with \(D_7\) the seven ordinary nonhole product, the paid \(I_r(D_7)=0\) and \(B(H,D_7)=\lambda\ne0\) give \(B(H,D_8)=(X-c_\zeta)\lambda\). No ordinary precision beyond seven is assumed.

Let \(x=1-\gamma=c_{10},\ U(X)=\prod_{i=2}^6(X-c_i),\ E=(X-x)U,\ e_5=[X^5]E\), \(h_3=[X^3]H,\ h_4=[X^4]H,\ j_i=\mathcal J(X^iE),\ m_i=\mathcal J(X^iH)\). If physical eighth is ordinary, \(\zeta\) is one of \(2,3,4,5,6\). For the true pair \(d=c_8,c=c_9\), put \(D_0=j_2-(c+d)j_1+cdj_0\) and \(D_1=j_3-(c+d)j_2+cdj_1\). The two upper signed coefficients give
\[
 m_4-h_4D_0=0,\qquad (e_5-c-d)m_4+m_5-h_3D_0-h_4D_1=0.
\]
No weight or silent tag is assigned when constructing \(U\).

* **Ordinary star eighth.** Its actual pair is \(c,d=x-\gamma\mp\gamma\eta\). With \(m=x-\gamma\), the paid padded rear relation is \(4H(x)-2H(m)-2\gamma H'(m)+2\gamma^4h_4\eta^2=0\). The [ordinary star identities](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-ordinary-star8-closed/README.md) concern only physical \(8,9,10\). The resulting pair sum and product reconstruct both signed expressions without picking a square-root orientation. Both are nonzero in every residue field.
* **Ordinary arithmetic eighth.** Use the genuine \(c=x-\gamma u,\ d=x-2\gamma u,\ k=1+2u-u^2\). The [arithmetic rear identity](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole6-arithmetic-ordinary-arith8-closed/README.md) gives the divided quintic \(\Phi(u)=0\) using only the actual gap \(u\ne0\). Its leading coefficient is \(-8\gamma^4h_4\). The independent reverse terminal \(kE_6(c)+E_6(x)=0\) for \(E_6=U(X)(X-d)\) cancels only actual \(\gamma u\ne0\) to give \(kU(c)+2U(x)=0\). The two signed quadratics, quintic rear and terminal polynomial have gcd one in every residue field.
* **Actual \(\zeta=8\).** Physical eighth is not an ordinary factor; \(D_7=E(X)(X-c)\), with actual \(c=c_9\). The three nonconstant signed coefficients give
  \[
  j_1-cj_0=0,\quad m_4-h_4(j_2-cj_1)=0,\quad
  (e_5-c)m_4+m_5-h_3(j_2-cj_1)-h_4(j_3-cj_2)=0.
  \]
  All three retain degree one with gcd one in every field. No ordinary rear shape is imposed on this actual silent row.

## Completeness and replay

At \(p=1129\) both monic \(M_i\) split simply. Each relative \(\Gamma\) retains all 30 degrees and has \(p\)-integral coefficients. The products of the monic scalar reductions are exactly the reductions of the degree-\(60\) and degree-\(120\) absolute norms. The complete relative residue factor degrees are \((2,9,21,28)\) and \((1,1,4,4,7,7,18,22,26,30)\). Every factor is retained. In each field, both \(F_4,F_5\) are full cubics in \(r\) with linear gcd. The physical \(P_6/E_4\) retains its full affine degree. Denominators are units at the indicated places; \(\gamma,\Delta,D,n_\alpha,n_\beta,H(r)\) are checked nonzero there.

Thus the necessarily algebraic \(s,\gamma,r,y,v\) can successively be reduced at a place above \(1129\), extending the place after each algebraic step. First \(s\) is integral from \(M_i\); \(\Gamma\) gives integral \(\gamma\); the full cubic gives integral \(r\); \(y=6+4t-s\) gives integral \(y\); then the full affine gate gives integral \(v\). The star pair product is integral by its paid unit denominator. For arithmetic or actual silent eighth, the full quintic or linear parent respectively gives the needed integral tail parameter. This is a contradiction on scalar data, **not** an assumption that the unknown tableau or its weights have good reduction.

Run `python3 check_j0_seventh.py` with `python-flint==0.9.0`; no archive or network is required once installed. Lean `4.36.0` with matching Mathlib was checked for the generic affine gate. The full exact arithmetic and the identification of the literal row are source-level. The arithmetic-front \(J\ne0\) seventh-hole chart and the unrestricted strict SDIRK8 **10–11** bound remain separate.
