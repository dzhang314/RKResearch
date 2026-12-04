# No active shared root can be the reverse half or double

**Theorem.** In the real nineteen-stage ERK12 late-surplus full-spread one-adjoint-escape chart with head lengths \((2,3)\), the affine marker cannot share an **active** fixed root with the measured reverse half \(u\) or the measured reverse double \(v=2u-1\). No no-sharing assumption is added to the chart. This does **not** rule out a shared root at \(a\) or \(b\), an unmarked or inactive shared root, the coprime-marker case, the full \((2,3)\) chart, or nineteen stages in general.

There are only three physical locations left to check. The [first-ten theorem](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md) puts the shared root at a first-ten clean; the [anchor theorem](../erk12-late-surplus-two-three-no-shared-measured-anchor/README.md) excludes its two initial calibration anchors. The remaining locations are \(0,c_9=rt,c_{10}=xt\), with \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). We prove all three impossible. We use the actual forward head reading at each of these locations.

## The common determinant and the actual readings

Write \(F(X)=XD_5(X)\) with \(D_5(X)=(2X-1)(66X^4-132X^3+84X^2-18X+1)\). For either possible orientation let \(d=1-u\), equal to \(1-\xi\) at the half and \((1-\xi)/2\) at the double. Use the three Hermite functionals \(\ell_3=m_3-3dm_2,\ \ell_4=m_4-8d^2m_2,\ \ell_5=m_5-20d^3m_2\), where \(m_i(P)=\int_0^1(1-X)^iP(X)\,dX\). If \(B\) is the four-root hull of the nonshared labels in \(0,2t,zt,rt,xt\), set
\[
 P_*\coloneqq F/(X-\xi),\qquad
 \kappa\coloneqq w_{\rm early}(\xi)-F'(\xi).                     \tag{1}
\]
For the seven distinct early cleans the [primary interpolant](../erk12-late-surplus-two-three-no-shared-measured-anchor/README.md#1-a-determinant-which-uses-the-actual-measurement) gives \(\kappa\ne0\) and the following necessary equation. If \(\kappa=n/h\) with \(h\ne0\), let \(M_{jk}=\ell_j(X^kB)\), \(a_j=\ell_j(P_*)\), \(q_k=\xi^kB(\xi)\) for \(j=3,4,5,\ k=0,1,2\); then
\[
 D\coloneqq n\det M+h\sum_{k=0}^2q_k
              \det(M\text{ with column }k\text{ replaced by }\mathbf a)=0 .
                                                                    \tag{2}
\]
Indeed the two further nonshared early labels supply a monic quadratic in the kernel of \(nM+h\mathbf a\mathbf q^\top\); (2) removes its nonzero common determinant factor \(n^2\). No measurement is taken from the continuation \(P_*\) at its pole.

### 1. The origin

The first, zero stage has genuine head \(w_1=0\), since this head is built by strict stage advancement. Here \(F'(0)=-1\), so \(P_*=D_5,\ \kappa=1\), and \(B(X)=(X-2t)(X-zt)(X-rt)(X-xt)\). The affine calibration condition that its root is zero gives
\[
 S(z,t)\coloneqq
   \frac{z^3(3z^2-15z+20)D_5(2t)-16D_5(zt)}{z-2}=0.           \tag{3}
\]
This follows directly from \(\Lambda(0)=0\) in the [original affine formula](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md); it does **not** assume \(D_5(0)=0\).

Let \(f_r,A_2,Z_q,R_3=\operatorname{Res}_x(A_2,Z_q)\) denote the supplied original inlet polynomials in their original primitive normalizations. For \(q=A_2,Z_q\), form \(K_q=\operatorname{Res}_x(q,D)\). Its degrees in \((z,r,t)\) are respectively \((30,18,24)\), \((24,18,51)\). In characteristic zero the polynomial \(\operatorname{Res}_r(f_r,K_q)\) has exact multiplicity \(6,12\), respectively, at \(z=2\), and exact \(z\)-degree \(186,159\). These statements hold in both orientations. Since \(z\ne2\) physically, divide by **precisely** these powers, giving two necessary bivariate equations \(N_A=N_Z=0\) of degrees \(180,147\) in \(z\).

Here is a compact verification of the degrees and multiplicities, without trusting a modular cancellation. Treat \(t\) as an indeterminate. In \(\mathbb Q(t)[[w]]\) substitute \(z=2+w\) into the two inputs. For their \(z\)-degree, instead substitute \(z=1/w\) and multiply each input by \(w\) to its own \(z\)-degree. The expected reverse valuations are \(6,9\): the bidegree degree bounds are \(18\cdot4+4\cdot30=192\) and \(18\cdot4+4\cdot24=168\). The determinant-\(-1\) homogeneous change \(r=1+1/Y\) supplies a nonzero leading coefficient for the degree-four \(f_r\) over \(\mathbb Q(t)\) at \(w=0\). Exactly as for the [endpoint calculation](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md#3-certified-reduction-in-characteristic-zero), pseudo-reduce the other input modulo that first polynomial and compute the \(4\times4\) Bézout determinant. The replay checks both the vanishing low coefficients and the first **nonzero** coefficient as literal rational-polynomial identities in \(t\), through lengths \(7,13\) at \(z=2\) and \(7,10\) at infinity. Its computation in the truncated ring uses integer polynomials in \(t\). The leading coefficient and the coordinate change only alter the computed valuation by units.

For the third bivariate equation use \(N(z,t)=0\) obtained by exactly dividing \(z^{29}(z-2)^{17}\) from the primitive \(\operatorname{Res}_r(f_r,R_3)\), as in the first-ten theorem. The integer \(V=\operatorname{Res}_z(S,N)\) has exact degree 970, computed by factoring \(N\) and adding the exact degrees with multiplicity. Modulo 109 its degree remains 970. Hence any actual \(t\), as a root of a polynomial with a unit leader, is integral at an extending place. The three reductions \(\operatorname{Res}_z(S,N_A),\operatorname{Res}_z(S,N_Z),V\) have degrees \(1152,1299,970\) in each orientation, with **gcd one**, even at \(t=0\). Every eliminated-variable degree used by the replay survives modulo 109, including the top degrees after the *characteristic-zero* removal of \(z=2\). This excludes the shared origin.

### 2. The two nonzero regular stages

If \(\xi=rt\) or \(xt\), the four nonzero-root conjugates of \(D_4=66X^4-132X^3+84X^2-18X+1\) and the midpoint exhaust \(D_5(\xi)=0\). Here \(\xi\ne2t,zt\) because the physical nonzero clean labels are distinct. Write \(T=1/t\), and \(Y=\xi T\) for the normalized clock of the shared clean. The original, independent [scalar fits](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) give a genuine reading even when the affine marker is zero:
\[
 \begin{split}
 E(X)&\coloneqq(X-r)(X-1)X(X-2)(X-z),\quad P_z\coloneqq3z^2-15z+20,\\
 D_{\rm fit}(Y)&\coloneqq
   -[Y(z-2)^2+z^2-7z+12]/P_z+(3+z+r)/5,\\
 W_Y&=-JE(Y)/D_{\rm fit}(Y),\qquad w_{\rm early}(\xi)=-3\Lambda' W_Y/2 .
 \end{split}                                                       \tag{4}
\]
Here \(J\) is integration from zero in the polynomial variable, holding \(r,z\) fixed. The linked proof establishes \(D_{\rm fit}(r)D_{\rm fit}(x)\ne0\). The second equality is the [actual conversion](../erk12-late-surplus-two-three-no-shared-measured-anchor/README.md#2-recover-the-two-true-readings-without-evaluating-a-pole) from the normalized head, not an extrapolation across the pole. In particular \(w_{\rm early}(\xi)\) is not declared constant and is generally not \(F'(\xi)\).

For a fifth-degree polynomial set \(D_5^{\rm h}(y,T)=T^5D_5(y/T)\). Write
\[
 \begin{split}
 L_n&\coloneqq 8D_5^{\rm h}(z,T)-z^2P_zD_5^{\rm h}(2,T),&
 L_d&\coloneqq T^5z^2P_z(z-2),\\
 J_n&\coloneqq-5P_zJE(Y),&
 J_d&\coloneqq-5[Y(z-2)^2+z^2-7z+12]+P_z(3+z+r).
 \end{split}                                                       \tag{5}
\]
Then \(\Lambda'=L_n/L_d,\ W_Y=J_n/J_d\). In (2) use \(h=2L_dJ_d,\ n=-3L_nJ_n-hF'(\xi)\). The true assumptions give \(h\ne0\) in characteristic zero. In \(B\), multiplying the three nonzero root factors by \(T\) gives the concrete polynomial
\[
       B(X)=X(TX-2)(TX-z)(TX-s),\qquad
       s=x\ \text{if }Y=r,\quad s=r\ \text{if }Y=x .           \tag{6}
\]
This replaces the monic hull by a nonzero multiple only.

Let \(D_{5,\xi}(X)=D_5(X)/(X-\xi)\), and \(D_{5,\xi}^{\rm h}(y,T)=T^4D_{5,\xi}(y/T)\). Re-express the original affine root identity as
\[
       S_*(z,T)\coloneqq
       \big[z^2P_z D_{5,\xi}^{\rm h}(2,T)-8D_{5,\xi}^{\rm h}(z,T)\big]/(z-2)=0 .
                                                               \tag{7}
\]
Indeed the original undivided expression factors by \((zt-\xi)(2t-\xi)\); both factors are nonzero at the present locations. The \(z\)-degree of (7) is three. Use the original \(f_r,A_2,Z_q,R_3\) with \(t=1/T\) in each, clearing powers of \(T\), and then either \(r=\xi T\) or \(x=\xi T\). Also retain \(N^*(z,T)=T^{125}N(z,1/T)\) with its full \(z\)-degree 149. No new collision factors are removed.

Here are the necessary bivariate equations used before projecting in \(z\). In each line add \(N^*=0\).
* **Shared at \(c_9\).** The other donor variable is \(x\); use \(\operatorname{Res}_x(A_2,D)\), \(\operatorname{Res}_x(Z_q,D)\), and \(R_3\). The \(x\)-degrees of \(A_2,Z_q,D\) are \(2,3,3\). The \(z\)-degree bounds for the three equations are \(46,48,34\).
* **Shared at \(c_{10}\).** The other donor variable is \(r\); use \(\operatorname{Res}_r(f_r,D)\), \(\operatorname{Res}_r(A_2,D)\), \(\operatorname{Res}_r(Z_q,D)\), and \(\operatorname{Res}_r(f_r,A_2)\). The \(r\)-degrees of \(f_r,A_2,Z_q,D\) are \(4,4,3,4\). The \(z\)-degree bounds for the four equations are \(60,76,53,48\).

The bounds in \(z\) follow directly from \(\deg_zD\le11\): in (5) the two terms of \(n\) have \(z\)-degree at most eight, while \(B\) has \(z\)-degree one. At the first location the reading in (4) is independent of \(x\); at the second \(J_n,J_d\) are at most linear in \(r\). For every displayed bivariate equation take its resultant in \(z\) with \(S_*\), padding the second \(z\)-degree to the stated bound. The replay includes the resulting powers of \(\operatorname{lc}_z(S_*)\), even when a smaller actual degree is observed. Thus it never discards a potentially admissible specialization by dividing by a leading polynomial.

To justify reduction of \(T\ne0\), use the endpoint calculation for the **full** shared marker from the [first-ten proof](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md#3-certified-reduction-in-characteristic-zero). Its assertion that \(\operatorname{Res}_z(S_{\rm full},N)\) has degree 984 and valuation 45 at zero is a characteristic-zero identity of these original polynomials and holds for all five nonzero fixed roots. Its necessity requires only \(z\ne2,\ 2t\ne\xi,\ t\ne0\), all of which hold here. At prime 109 the midpoint \(\xi=55\) and the simple quartic place \(\xi=71\) retain both endpoints: the respective pairs (top coefficient, degree-45 coefficient) in the supplied normalizations are \((36,37)\) and \((32,15)\). Thus the deflated polynomial and its reciprocal show that \(t\) and \(T\) are both integral units at any extending place. No other tableau coefficient is sent to that place.

In both coefficient fields and both orientations the monic gcd of the **unsaturated**, padded \(T\)-projections is \(T^{37}\) at \(c_9\) and \(T^{72}\) at \(c_{10}\). These are incompatible with the nonzero reduction of \(T\). This rules out all the remaining locations and proves the theorem. The argument is a written characteristic-zero proof with exact arithmetic verification, not a new Lean theorem.
