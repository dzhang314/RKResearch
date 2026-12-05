# No fourteen-clock minimal interior donor in the neutral full-spread chart

**Theorem.** There is no real nineteen-stage order-twelve tableau in the neutral, aligned late-surplus, full-spread chart with an adjoint escape of head length one, a single-clock second adjoint, an interior compensated donor with three nonzero recipient-clock pools, and **fourteen distinct numerical clocks**. Together with the earlier fifteen-clock exclusion, this leaves at most thirteen clocks for such a minimal donor. It does not exclude nineteen-stage tableaux in general.

The [fourteen-clock resonance](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md) forces a solitary quadratic-defect clock. The [single-Gaussian prefix](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md) reduces the remaining case to six distinct nonzero clean labels, in normalized order
\[
                         1,\quad 2,\quad x,\quad y,\quad w,\quad b.
\]
Clock 2 has two different cubic values before \(x\); it is the only exceptional fibre. Exactly one \(\gamma\in\{1,x,y\}\) is Gaussian, and \(w,b\) are the other two Gauss nodes. Write \(\phi=x+y,\ \pi=xy\). We will derive three linear equations in \(\phi,\pi\), then rule out every normalized Gaussian scale. No coefficient at the dirty clock, exceptional cubic value, or later fixed stage will be assigned.

## The five-dimensional interpolation and the two remaining values

Use \(L=A/s,\ Z=C/s,\ \mathbf H=LZ\mathbf v,\ \boldsymbol\chi=\mathbf H+4\mathbf v/3\) as in the preceding proof. Its four fixed polynomials are
\[
 P(z)=z^2(z-2)/4,\quad B(z)=(z-2)P(z),\quad
 K(z)=-z^2(6z^2-23z+21)/12,\quad D_0(z)=-z^2/4-5z/4+7/2 ,
\]
with \(J(z)=z^3(3z^2-15z+20)/48\) and \(K=J+D_0P\). On the first four nonzero clean labels we have \((z-2)v_z=B(z)\), \(\chi_z=K(z)\), including both classes at 2. On the first, third and fourth labels \(v_z=P(z)\).

As in the [two-outer exclusion](../erk12-late-surplus-one-adjoint-solitary-offgauss-two-outer-exclusion/README.md), a sixth-grade defect constant on the two classes at 2 must have the form \((z-2)v_zQ(z)+\chi_zD(z)\), where \(Q,D\) have degrees at most two and one. On the first four it therefore agrees with \(S=BQ+KD\). These polynomials \(S\) constitute precisely \(z^2\mathcal P_4\): the two quadratics \(B/z^2\) and \(K/z^2\) are coprime, and the former cannot divide a nonzero affine \(D\). The dimension is consequently five. Call the value of this unique decomposition at an actual clean row
\[
                   \widehat S(z)=(z-2)v_zQ(z)+\chi_zD(z).            \tag{1}
\]
For example, writing \(T=S/z^2,\ k=K/z^2\), choose \(D\) so \(T-kD\) vanishes to second order at 2, and then take \(Q=4(T-kD)/(z-2)^2\).

Put \(M(X)=X(X-1)(X-2)(X^2-\phi X+\pi)\), \(N(X)=XM(X)\). If \(S_0\in z^2\mathcal P_4\) agrees with a given constant-on-2 defect \(Y\) on \(1,2,x,y\), the difference from its true polynomial \(S\) is a multiple of \(N\): it has the four distinct nonzero zeros and a double zero at the origin. Thus
\[
  \left(Y(w)-\widehat S_0(w),\ Y(b)-\widehat S_0(b)\right)
     \text{ is proportional to }
  \left(\widehat N(w),\widehat N(b)\right).                            \tag{2}
\]
These pairs are ordinary two-component vectors. Only necessary determinant equations will be used; no component of either pair is assumed nonzero.

## The two Gaussian stages are determined up to the single clock scale

For each of the six choices of which Gaussian enters early and which enters fifth, the ratios \(w/\gamma,b/\gamma\) are fixed elements of \(\mathbb Q(\sqrt{15})\). Let \(G\) be the monic cubic on \(\gamma,w,b\) and let \(\omega\) be their appropriately permuted Gaussian weights \(5,8,5\). The actual four-clock cubic transfer gives
\[
    (z-2)v_z=
     \frac{\omega_\gamma G'(\gamma)}{\omega_zG'(z)}B(\gamma),
                                      \qquad z\in\{w,b\}.             \tag{3}
\]
The ratios of derivatives are independent of scale. At \(w\), \(\chi_w=J(w)+D_0(w)v_w\). The actual donor annihilates \(\boldsymbol\chi\), constant on the exceptional fibre, so \(\omega_b\chi_b=-\omega_\gamma K(\gamma)-\omega_w\chi_w\). This gives both Gaussian values of \(\chi\) too. The fifth label satisfies \(\Delta_w=(w-2)v_w-B(w)\ne0\) by the prefix theorem. As the only possible cubic mismatch at predecessors of \(b\) is at \(w\), its original coefficient there obeys
\[
 \lambda_w\Delta_w=\tfrac45\bigl(\chi_b-J(b)-D_0(b)v_b\bigr).         \tag{4}
\]

## Three genuine sixth-grade vectors give three linear equations

Use the following three vectors, recorded by their values on a clean target stage \(i\):
\[
 \begin{array}{ll}
 Y_0:& (L\boldsymbol\chi)_i+v_i,\\
 Y_1:& (LZ(Z-2I)\mathbf v)_i-2v_i/3,\\
 Y_2:& \displaystyle\sum_{j\ {\rm clean}}L_{ij}z_j^5-z_i^6/6+8v_i .
 \end{array}                                                         \tag{5}
\]
The first two are ordinary sixth-grade extensions with a cubic term. The last is the scalar quintic discrepancy plus a cubic multiple: the excluded dirty incoming sum is \(-2v_i/(f/s)\), and every dirty clock is \(f/s\). Each is constant on the two classes at 2. Indeed for cubic value \(h\) there the nonzero clean incoming totals at 1 and 2 are \(4(1+2h)/3,\ (1-h)/3\). Substituting into (5) gives \(-1/3,1/3,4/3\), respectively, for both values of \(h\).

To compute (2), interpolate each input of (5) on \(0,1,2,x,y\) by its unique degree-at-most-four polynomial. These are respectively
\[
                     K,\qquad XB-M/4,\qquad X^5-M .                 \tag{6}
\]
The latter two identities follow just by comparing leading coefficients. For \(T(X)=\sum_{k=1}^{4}t_kX^k\), its actual clean incoming sum is
\[
 I_z(T)+\bigl(2t_1+4t_2/3+(2-z)t_3\bigr)v_z+
            \tfrac45t_4\bigl(\chi_z-(4/3+z^2-2)v_z\bigr),\qquad
 I_z(T)=\int_0^z T(X)\,dX.                                          \tag{7}
\]
This is the preceding packet's scalar moment identity. For each vector (5) its polynomial \(S_0\) is obtained by substituting \(v_z=P(z),\ \chi_z=K(z)\) into (7) with (6), then adding the corresponding final terms in (5). The result is in \(z^2\mathcal P_4\), as direct algebra also checks. Substitution remains valid at 2 because the formula is affine and independent of the two distinct cubic values there.

At \(w\), (7) and (5) give the true value directly. At \(b\) add \(\lambda_w\) times the difference between the actual input at \(w\) and its value from (6). This computes all three two-component differences in (2). Denote them in (5) order by \(D_0^*,D_1^*,D_2^*\), and put \(N^*=(\widehat N(w),\widehat N(b))\). At fixed \(\gamma\), \(D_0^*\) is independent of \(\phi,\pi\), since the first interpolant in (6) is \(K\). The other two differences and \(N^*\) are affine in \(\phi,\pi\): \(M,N\) are affine and every operation in (1), (5)–(7) applied to them is linear. By (2) each of
\[
       \det(D_0^*,N^*),\qquad \det(D_0^*,D_1^*),\qquad
                               \det(D_0^*,D_2^*)                       \tag{8}
\]
vanishes. These are the promised three linear equations, with constant terms allowed. The certificate obtains their three coefficients by evaluation at \((0,0),(1,0),(0,1)\); these are coefficient extractions from proved affine forms, not supposed stage assignments.

## No Gaussian scale solves the equations

All entries come from the single indeterminate \(\gamma\), with \(w,b\) constant multiples of it. To clear denominators put \(d=(w-2)(b-2)\). The verifier multiplies the first coordinate of each pair by \(d\) and the second by \(d^2\Delta_w\); (3), (4) show these are sufficient, and the chart makes both multipliers nonzero. The three determinants in (8) now give polynomial rows \((A_i,B_i,C_i)\), meaning \(A_i\phi+B_i\pi+C_i=0\).

* If \(\gamma=1\), the determinant of these three rows is nonzero for all six Gaussian orders, as witnessed by its nonzero residue at the previously fixed place over \(10,000,019\). Thus the first clean site cannot be the early Gaussian.
* Otherwise \(\gamma=x\) or \(y\), so \(\pi=\gamma\phi-\gamma^2\). The three rows reduce to the two columns \((A_i+\gamma B_i,\ C_i-\gamma^2B_i)\). Their three two-by-two minors must all vanish. For each of the six orientations their degrees are \(45,45,43\). In characteristic zero the common factor \(\gamma^{11}d^6\Delta_w^3\) of degree 35 divides all three exactly; none of its factors is zero at an admissible stage. The remaining polynomials have degrees \(10,10,8\), retained at the good place. The first and third there are coprime in **every** orientation. Their ordinary characteristic-zero resultant is nonzero. This excludes all scales, not only those integral a priori or lying in the coefficient field.

The two alternatives exhaust the location of the early Gaussian. No physical tableau on the indicated fourteen-clock chart exists. The nonminimal-donor profiles and other clock counts are separate. Run the shared input verifier and then 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. This is a written real exclusion with exact arithmetic rather than a new Lean-verified or unrestricted bound.
