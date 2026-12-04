# Real DIRK14: the proper early independent gap with nonzero coupling is impossible at thirteen heads

**Theorem (scoped).** No original real ordinary lower triangular width-19 order-14 Runge–Kutta tableau with full \(E_{11}\), true \(M_6(2,2)\), both numerical \(q,bw\) pools live and thirteen heads has a proper second reverse clock \(\theta\ne0,1\), the [remaining early first-two independent pure return](../dirk14-m6-two-two-live-bw-thirteen-head-first-two-independent-gap-reduction/README.md), and \(g(\theta)\ne0\). This uses the genuinely free scale, not the fixed-origin test. The early zero-coupling and delayed gaps have separate proofs. No conclusion about an unrestricted width or another numerical rank cell is asserted here.

## 1. Substitute the *actual other root* into the genuine fifth equation

Use the [actual early other-root proof](../dirk14-m6-two-two-live-bw-thirteen-head-early-independent-other-root/README.md). For the first two real scalar detections use the common scale naming exterior \(1\) and carrier \(x\), with no row interchange. Then \(x^3-4x^2+6x-5=0\), and \(y,V,K,W_2,N_2\) denote the exact earlier elementary data from that proof. The two real exterior labels \(u,v\) at fourth and fifth have ratio \(W(z)=z^2W_2(z)\) in the common head normalization, \(z=u,v\). The effective carrier ratio in that normalization is \(K W_2(u)/N_2(u)\), with all three terms nonzero. The two literal carrier rows, degree caps and actual vanishing fourth tap into fifth give
\[
    Q_u(X)=W_2(u)N_2(X)-N_2(u)W_2(X),\qquad Q_u(u)=Q_u(v)=0 .
\]
The two labels are distinct, and \(N_2,W_2\) are independent over the exact cubic field, so \(Q_u\) is degree two at the actual \(u\). Put \(A(u)=[X^2]Q_u,\ B(u)=[X]Q_u\) and \(\mathcal V(u)=-B(u)-u A(u)\); actual \(A(u)\ne0\) and \(v=\mathcal V(u)/A(u)\). As formal polynomials in \(u\), both \(A,\mathcal V\) are affine: the quadratic coefficient of \(A\) cancels, and the quadratic coefficient of \(B\) is the negative of the linear coefficient of \(A\).

The genuine [fifth primitive residual](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-pure-fifth-cubic/README.md#3-the-exact-fifth-eliminant-all-removals-and-its-only-leading-drop), after dividing only the known old clock factors, is
\[
 C_3(u)v^3+C_2(u)v^2+C_1(u)v+C_0(u)=0 .
\]
Its interpolation uses the exact same effective ratio at \(x\) and the genuine nonzero exterior ratios, not the measured weighted-carrier amplitude. This residual is applicable to the genuine fifth just obtained; its diagonal was earned in the other-root proof, so no replacement fifth stage or artificial diagonal is used. Substituting the actual other root and clearing the nonzero \(A(u)\) gives
\[
 L(u)=A^3 C_0+A^2\mathcal V C_1+A\mathcal V^2 C_2+\mathcal V^3 C_3=0 .
\]
Here degree at most six follows directly from the displayed factors. **The degree-six coefficient vanishes in the original characteristic-zero cubic field**, not just upon reduction: with \(a_1=[u]A,\ v_1=[u]\mathcal V\) and \(c_{i,3}=[u^3]C_i\), it is \(a_1^2(a_1c_{0,3}+v_1c_{1,3})\), and the parent coefficients give \(a_1c_{0,3}+v_1c_{1,3}=0\) after exact reduction by \(x^3-4x^2+6x-5\). Both modes check it and the degree-five leading coefficient, which is
\[
               -4(1635861x^2-3110609x-2837305)/6121521875 .
\]
No prospective \(u\) factor is removed.

## 2. Five scale samples cannot come from the actual quadratic denominator

The original \(g=P\) has degree at most two and is nonzero by the actual thirteen-head origin lift with no proper formal factor. On each of the genuine four exterior labels \(z=1,y,u,v\), the original exact ratio law gives \(D(tz)/B_z\) a single nonzero common multiple of \(g(1-tz)\), where \(t\) is the absolute inverse scale and \(B_z\) is the actual ratio in the chosen normalization. At \(x\) the same equality follows using \(B_x=K W_2(u)/N_2(u)\): it is the effective ratio from the actual independent carrier pair and the pointwise canceled charge with \(F_0=f(\theta)=D(tx),G_0\ne0\). Thus the five constructed ratios
\[
 B_1=1,\quad B_x=K W_2(u)/N_2(u),\quad B_y=V,\quad
 B_u=u^2W_2(u),\quad B_v=v^2W_2(v)
\]
give five genuine or effective values of that same quadratic-or-lower polynomial. Comparing \(u,v\) separately to the unique quadratic interpolant on \(1,x,y\) gives two polynomials of degree at most six in \(t\). These use no pole placement beyond the original pointwise law, and allow degree drops of the true \(g\).

At prime 131 the original cubic for \(x\) has the simple roots \(101,24,10\), and \(L\) has full degree five with leading units \(69,126,94\) at those respective roots. Its complete irreducible factor degrees are \((1,4),(1,1,3),(1,2,2)\). Thus the algebraic \(x,u\) are integral at every relevant extended place. All 15 geometric places have nonzero \(A(u)\), so the *actual* other root \(v\) is also integral by Vieta. Both modes verify the earlier algebraic factors, genuine \(W_2(u),W_2(v),N_2(u)\), all clock gaps and interpolation denominators, and the genuine fifth residual at the resulting reduced other root. At all these places both scale equations retain degree six and are coprime. The leading-unit argument therefore first gives integrality of the actual \(t\) and then forbids any residue of it satisfying both. No unknown raw tableau coefficient is reduced or assigned a number field.

This contradiction rules out the proper early independent \(G_0\ne0\) branch. Together with the separately proved early zero-coupling and proper delayed branches and corrected-origin result, it can be used in the original thirteen-head dispatcher.

## Replay

Both modes verify the exact cubic-field top cancellation and leading coefficient from the pinned residual coefficients. Fast uses FLINT factor fields and compared Newton/cardinal fits; direct checks complete factor fields independently, computes field gcds by division, and evaluates the four-site divided differences for both degree-six scale constraints. No Lean-native result or unrestricted lower bound is asserted in this packet.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
