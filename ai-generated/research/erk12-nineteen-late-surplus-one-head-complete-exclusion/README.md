# Every single length-one late adjoint escape is impossible

**Theorem.** No real strictly explicit nineteen-stage ordinary order-twelve Runge–Kutta tableau has the actual flags
\[
 bA=b(I-C),\quad (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 W=L_5=\operatorname{Ann}E_6,\quad \dim(W+WC)=6,\quad \dim(W/K)=1
\]
in the aligned late-surplus chart, where \(K\) is the maximal clock-invariant subspace of \(W\). This excludes both neutral and nonneutral cases, both numerical seventh ranks, and both possible numerical supports of the second adjoint. It is **not** an exclusion of every nineteen-stage tableau: other original ranks and the remaining \(q=3,4\) or multiple-escape late-surplus alternatives are outside the theorem; unrestricted real ERK12 remains 19–20. The result is a written exact mathematical proof, not a new native Lean endpoint.

The [complete neutral proof](../erk12-nineteen-late-surplus-neutral-four-clock-complete-exclusion/README.md) already excludes neutrality on both second-adjoint supports. The [nonneutral ingress proof](../erk12-nineteen-late-surplus-one-head-nonneutral-ingress/README.md) leaves only its regular two-layer clean-first original prefix. The final contradiction is short: the exact ordinary Cauchy identity determines a degree-four polynomial for all still-unobserved effective abscissae, and the true eleventh-stage advance gives a quadratic coprime to it. No uncomputed later coefficient or backward-stage field is needed.

## 1. Reuse the exact initial-clock fields without their late adjoint analyses

Retain the nonneutral ingress:
\[
 t=c_3\ne0,\quad
 (c_3,\ldots,c_{10})=t(1,2,2,z,z,r,r,x),\qquad
 D(r)D(x)E(x)\ne0.
\]
Here the first four distinct nonzero clean labels are \(2t,zt,rt,xt\), at original rows \(5,7,9,10\). All five true dirty indicator blocks have appeared in the first ten; their nonzero clocks are \(c_2,t,2t,zt,rt\), allowing a shared numerical clock of the separate \(d\)-block. The actual affine marker is \(Q(X)=\lambda X,\lambda\ne0\). The first ten true grade-five probes, scalar fits and marker equations are exactly those in §1 of the [finite inlet](../erk12-late-surplus-two-three-finite-inlet/README.md), without using its later backward generic-point proof. Thus
\[
 f_r(z,r,t)=R_3(z,r,t)=A_2(z,r,x)=Z_q(z,r,t,x)=0,
\]
and the exact initial-plane factorization gives \(G_2(z,r) M_{135}(z,r)=0\). The raw nonzero normalizing factors, four dirty clock differences and regular scalar guards were proved in the ingress.

The [formal-root proof](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) removes \(G_2=0\) already for the present marker: use its first exact projection and the actual regular \(D(x)\ne0\) (small real factors and its degree-23 field fail). The sole remaining degree-284 field gives \(r,t,x=756,629,125\) at its simple place above 1009, with the genuine calibrated affine marker root \(153\) and \(F(te)\ne0\). This contradicts the zero root \(e=0\) of our marker, without using any subsequent seventh-grade reconstruction.

Consequently \(M_{135}=0\). The [exact shared-origin projection](../erk12-late-surplus-two-three-shared-origin-complete/README.md), §§1–2, uses **only** the original first-ten equations and the condition \(Q(0)=0\). It forms the exact integer polynomials
\[
 S_0(z,t)=\frac{z^3(3z^2-15z+20)D_5(2t)-16D_5(zt)}{z-2},
 \qquad
 N_{\rm in}(z,t)=
 \frac{\operatorname{prim}\operatorname{Res}_r(f_r,R_3)}
      {z^{29}(z-2)^{17}} .
\]
Both vanish. All divisions remove proven nonzero factors. For clarity, \(N_{\rm in}\) is an inlet resultant, **not** the degree-eight monic hull below.

Its three purely \(z\)-dependent factors cannot vanish here. The quadratic \(9z^2-46z+60\) has negative discriminant. For \(z=3\), use *only* §1 of the [degree-fifty inlet proof](../erk12-late-surplus-two-three-z3-row-rank/README.md): \(r=4\) violates regularity, and its other irreducible factor has a place above 997 with normalized marker root \(679\ne0\), \(F(te)\ne0\). For \(z=5/3\), the [rational inlet arithmetic](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md#4-exact-arithmetic-including-exceptional-projections) gives \(r^{20}H_{65}(r)\), with \(r=0\) forbidden; on the whole irreducible degree-65 field the place above 107 has \(r,t,x=88,53,89\), normalized marker root \(79\ne0\) and \(F(te)\ne0\). Both contradict \(Q(0)=0\) before use of any grade-eight rank or Hermite moment condition.

The mixed-factor projections of that same shared-origin proof have only nonzero scale field degrees \(4,25,145,512\). Its *original* first-ten characteristic-zero checks, with the full unit-leading and deflation guards at 109, exclude degrees \(4,25,145\). They give in degree 512 a place with all actual integral inlet quantities reducing to
\[
                        (z,r,t,x)=(30,10,61,99)\pmod {109}.         \tag{1}
\]
Every possible characteristic-zero embedding of an actual inlet is covered by this place construction: the irreducible field of the scale, integral \(z,r\) from the unit-leading marker and \(M_{135}\) equations, and integral \(x\) from the original two retained-degree equations. This is not just one selected numerical inlet. We have transferred only the projection and reconstruction of the earlier proof, **not** its late cubic-incidence condition, which is specific to \(q=3\).

## 2. Determine the remaining four effective labels by a linear Cauchy equation

Use physical scalar coordinates in this section. The [nonneutral Cauchy classification](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md) and the ingress give exactly eight effective numerical head labels. Let \(N\) be their monic hull. The independent-constant numerical fibres are exactly the origin and terminal label 1. At each of the five roots of \(D_5=132X^5-330X^4+300X^3-120X^2+20X-1\), every local constant belongs to \(U\), and the ordinary pool is zero. In particular no such root has a nonterminal clean stage. Each of the four nonzero clean labels already seen is effective, since its marker \(Q\) is nonzero, its head value is \(D_5/\lambda\), and it is not among these forbidden fixed interior labels. Thus set
\[
 E_4(X)=\prod_{a\in\{2,z,r,x\}}(X-ta),\qquad N=E_4 U_4,
\]
where \(U_4\) is a genuine monic quartic (the other four effective labels, not a presumed list of all later stages).

Let \(B_{\rm ord},B_{\rm Lob}\) be the Cauchy rows of original ordinary pools and the usual seven-node Lobatto quadrature. The ordinary identity, since \(Q=\lambda X\) and its \(G\) is \(X\), is
\[
 B_{\rm ord}-B_{\rm Lob}=\frac{\nu}{D_5N},\quad \nu\ne0 .
\]
Define the known rational polynomial
\[
 L(X)=\int_0^1\frac{F(X)-F(u)}{X-u}\,du -
                         \frac{F(X)-1}{42(X-1)},\qquad F=XD_5 .
\]
Both quotients under consideration are polynomials. Indeed the first integrand has degree five in \(u\), so the exact Lobatto rule evaluates it; at each nonterminal quadrature node \(F(u)=0\), at 1 it is 1. This proves
\[
       B_{\rm Lob}-\frac{1}{42(X-1)}=\frac{L(X)}{F(X)} .
\]
At each root of \(D_5\), the actual ordinary Cauchy row has no pole, and \(N\) has no root (these fixed labels are not effective). Taking the numerator there and using \(F=XD_5\) shows
\[
                        L E_4 U_4+\nu X=0\bmod D_5.               \tag{2}
\]
The five roots are distinct. This is a **linear** equation in the four lower coefficients of the monic quartic \(U_4\) and the common real constant \(\nu\).

Reduce the coefficient matrix modulo the place (1). Every denominator used in \(L\) is an integer unit at 109. The checked five-column coefficient matrix for \(1,X,X^2,X^3\) of the quartic and for \(\nu\) is
\[
       \left[(LE_4)\bmod D_5,\ (XLE_4)\bmod D_5,\ldots,
                (X^3LE_4)\bmod D_5,\ X\right]
\]
in the basis \(1,X,\ldots,X^4\). Its determinant is \(38\ne0\) modulo 109. The characteristic-zero system is therefore invertible, and Cramer's rule puts all actual coefficients of \(U_4,\nu\) in the algebraic inlet field, integral at this place. Solving the reduced system exactly gives
\[
                     U_4\equiv X^4+41X^3+74X^2+41X+72,\qquad
                     \nu\equiv91\pmod {109}.                    \tag{3}
\]
This deduction does not presume integral or algebraic later tableau entries. It determines the entire polynomial of the remaining effective labels before computing any of them. In particular \(N(0)=E_4(0)U_4(0)\ne0\): all four original factors of \(E_4(0)\) are nonzero, and the reconstructed quartic has nonzero constant. Therefore the numerical origin is **inactive** in the original tableau, not just in the first-ten prefix. Since every dirty block in this inlet is at a nonzero clock, \(U^0=0\); inactivity implies \(w^0=0\).

## 3. The actual eleventh stage contradicts the Cauchy quartic

The [new original one-head pivot budget](../erk12-nineteen-late-surplus-one-head-nonneutral-ingress/README.md#3-an-early-matched-pair-with-equal-head-is-impossible-at-this-one-head-rank) forbids an eleventh equal-head matched pair (same numerical clock, actual \(d,v,w\) values). An unequal-head matched pair would require \(Q(c)=0\) by subtracting the actual marker, hence clock zero. But \(w^0=0\), just proved. An eleventh dirty row must repeat an already seen block and is therefore matched; an eleventh clean row at zero or any of the four earlier clean labels is also matched. Thus stage 11 is a genuine new **nonzero clean** at normalized clock \(y=c_{11}/t\). This includes a possible first clean occurrence sharing a preceding dirty clock; it is not an equal-status match. It is an effective label, as before, so (2)–(3) give
\[
                             U_4(ty)=0.                          \tag{4}
\]

There is an independent equation from the actual eleventh row. The [grade-five charge construction](../erk12-nineteen-protected-two-five-q-first-affine-late-charge-commutator/README.md#1-the-donor-charge-is-a-genuine-grade-five-input-with-literal-early-support), as used in the original [regularity proof, §2](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md), gives a genuine grade-five input zero through physical 10. Its actual normalized advance at any clean stage \(Y\) is
\[
                  \Psi(Y) M(Y)-K(Y)^2/2-\delta B_*(Y).
\]
These are the explicit scalar coefficients calibrated on the actual first ten original rows:
\[
\begin{gathered}
 P_z=3z^2-15z+20,\quad K=X(X-2)(X-z),\quad E_r=(X-1)K,\quad E=(X-r)E_r,\\
 B_r=JE_r,\quad B_* =J(XE_r)+(5S_5+3+z)B_r,\quad
 S_5=-[X(z-2)^2+z^2-7z+12]/P_z,\quad D=S_5+(3+z+r)/5,\\
 W(X)=-2D_5(tX)/(3\Lambda'),\quad M=W-5B_r,\qquad
 C_*=\frac{K(r)^2}{2M(r)},\quad V=r+r(r-1)(2z+1-3r-5C_*),\\
 \tau=V(r-2)(r-z)/M(r),\quad P_*=-KK'-5C_*E_r,\quad
 \delta=\frac{P_*(x)-\tau(M(x)-5E(x))}{E(x)},\qquad
 \Psi=C_*-(X-r)\tau-\delta D .
\end{gathered}
\]
Here \(J\) is ordinary integration from zero. The nonzero calibrated slope \(\Lambda'=[8D_5(zt)/(z^2P_z)-D_5(2t)]/(z-2)\) is the same as in the previous origin-field proof. The relation \(W=-2D_5(tX)/(3\Lambda')\) is used **only on nonzero nonterminal clean rows**, where the actual shared-origin marker permits polynomial division by \(X\). It is not imposed at the literal origin. The true grade-six expression for the advance follows from the original charge identity on clean rows, with dirty corrections supplied by the existing stencil, not from treating later stages as individually accurate.

At stage 11 the advance is zero by strict triangularity. The same polynomial vanishes at the four older nonzero clean labels \(2,z,r,x\), and has degree at most six. Divide it exactly by their monic degree-four hull. This gives a polynomial \(J_{11}(Y)\) of degree at most two, with \(J_{11}(y)=0\) since the new \(y\) is distinct from those roots. Do not divide by a value at the origin. At the place (1), all the actual recipe denominators are units (in particular \(\Lambda'=14,M(r)=35,E(x)=101,D(r)=13,D(x)=54\)); the checker explicitly reconstructs them and the quotient. It gives
\[
                     J_{11}(Y)\equiv 40+91Y+46Y^2\pmod {109}.    \tag{5}
\]
The leader is a unit, so every genuine root \(y\) is integral at an extension of the established place. This arithmetic repeats the early charge part of the old [origin proof, §3](../erk12-late-surplus-two-three-shared-origin-complete/README.md#3-two-incompatible-equations-for-the-actual-eleventh-clock); no corrected Hermite moment line is needed.

But \(U_4(61Y)\) from (3) and \(40+91Y+46Y^2\) in (5) have gcd one over \(\mathbb F_{109}\). They have no common root even in its algebraic closure. Reduction of the same integral actual \(y\) in (4)–(5) gives a contradiction. This excludes the last nonneutral one-head original chart, irrespective of any choices of the later tableau.

The replay independently checks the new Cauchy matrix, its determinant and solution, the actual early charge polynomial and gcd; the pinned characteristic-zero inlet projections and their complete place guards already exist and are reused only up to the forward reconstructions described above. No new unrestricted stage count or assertion of native Lean verification is made.
