# A proper fourth and fifth with the same origin placement exclude rank sixteen

**Scope.** Consider the actual real ordinary width-20 order-14 lower-triangular tableau in the nonzero-moving, non-\(C(2)\), cleared three-mask \(f_4=4\) family, with \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,16,20)\), invariant adjoint rank three, no irregular poles, and a repeated exterior terminal. After the full literal same-head causal class projection, let \(o\) be the unique actual weighted origin and let \(z_i\) denote the first five distinct proper numerical witnesses in retained reflected order. This packet excludes both placements \(o\) before \(z_4\) and \(o\) after \(z_5\), without assumptions on the proper \(\beta\) coefficients or on how many rows repeat. The intermediate placement is separate.

## 1. True original budgets pay the explicit fourth and fifth

Use the notation and actual projected scalar/moment facts of the [early weighted-origin exclusion](../dirk14-width-twenty-unmarked-three-masks-early-projected-origin-exclusion/README.md): \(Y,N,U,\alpha=bw,\pi,E,Q=I-E\pi,X,B=\pi NE,v=\pi b,h=\pi\alpha\). The projected mask classes have \(v_i=h_i=0\); each exterior class, including the single origin after projection, has nonzero \(v_i,h_i\). The five proper witnesses exist by the actual moment argument there. At exactly \(e_9=16\) the genuine \(M_4\) has dimension four, so
\[
          M_4=U+\mathbb R\alpha,\qquad NU\subset M_5,\quad
                  (YN+N^2)U\subset M_6 .
\]
Here the last inclusion holds separately for both terms. The exact projection identities therefore give
\[
\begin{split}
 B(vP-hq)-vJP&\in h\mathcal P_{m-3}(X)
       &&(m=4,5,6,\ \deg P\le m,\ \deg q\le m-4),\\
 B(vP)-vJP&\in h\mathcal P_1(X)&&(\deg P\le3),\\
 K_B(vP)&\in h\mathcal P_{m-2}(X)&& (m=4,5,\ \deg P\le m).
\end{split}
\tag{1}
\]
For the scalar degree-three input, the true primitive error is in \(M_4\), but the projected correction can be in \(M_5\); this is explicitly priced as an affine, not a constant. For \(m=4,5,6\) the projection correction is in \(M_5\), and every mark \(\alpha q(Y)\) is in its original \(M_m\). The commutator correction is in \(M_6\) and the original commutator lies in \(M_{m+2}\). All products in (1) denote coordinate evaluations. No matrix or summation other than the actual projected ones is used.

Write \(V_t(x)=\prod_{i=1}^t(x-z_i)\). For \(t=4,5\), \(v X V_{t-1}(X)\) is zero on the entire strict prefix, because it is anchored at zero. Its commutator is zero there by triangularity. By (1) its moving multiplier has degree at most \(t-2\) and vanishes at the first \(t-1\) distinct proper witnesses with nonzero head. Thus it is zero at the \(t\)-th witness; on that row it is the negative diagonal squared times the nonzero pivot input. Both the fourth and fifth diagonals are therefore genuinely zero. This uses no claim about the third diagonal.

## 2. Exact strict-fourth and strict-fifth cuts, including the effective head

The following argument is valid separately at the fourth and fifth cuts regardless of the position of \(o\). At cut \(t\) let \(a=2\) if \(o\) is on its strict prefix, and \(a=1\) otherwise. Choose \(m=t+a-1\),
\[
               P\in x^{a-1}\mathcal P_{m-a+1},
       \qquad q=x^{a-1}q_*,\quad \deg q_*\le t-4 .
\]
The marked input is \(vP-h_*q_*\) with literal head \(h_*=X^{a-1}h\). Require it to vanish strictly before \(z_t\). There are \(t-1\) distinct proper prefix labels. Charge once each such label with two distinct proper head-to-base ratios, and set \(q_*=0\) there as well as imposing the \(t-1\) representative equations. Zero-base masks contribute no additional constraint. The origin, if present, sees zero input since \(a=2\).

The explicit pivot gives zero output through \(z_t\). By (1) its primitive values are \(vJP\) in \(h_*\mathcal P_{t-3}\) on this prefix: for \(a=2\), the multiplier in \(h\mathcal P_{m-3}\) vanishes at the **actual zero row** \(o\) because \(JP(0)=0\) and \(h_o\ne0\), so one factor of \(x\) is genuinely removed. Each charged proper clock also forces the output multiplier to vanish there. If the number charged is \(d\), the input pair dimension is at least \(t+1+\max(0,t-3-d)-(t-1)\), while the output rank is at most \(\max(0,t-2-d)\). Their difference is positive. Projection of input pairs to \(P\) is injective because there are \(t-1\) nonzero proper amplitudes and \(\deg q_*\le1\). Thus a nonzero \(P\) yields zero primitive at all \(t\) proper witnesses, and
\[
                              JP=\kappa x^a V_t,\quad \kappa\ne0 .
\]
At the first \(t-1\) witnesses, write \(w_i=h_i/v_i\) for the **raw projected** head amplitudes, equal to the actual class head values. Differentiating gives
\[
                    w_i q_*(z_i)=\kappa z_i V_t'(z_i).
\tag{2}
\]
The exponent on \(z_i\) is **one in both cases**. In the anchored case the input head is \(z_i w_i\), so it cancels one of the two powers from the primitive. In particular, using \(z_i^2/w_i\) as Hankel atoms in that case would be incorrect.

For \(t=4\), (2) with constant \(q_*\) gives \(w_i\propto z_i V_4'(z_i)\) at \(i=1,2,3\). Normalize this common scale to one, which does not change any membership in the head polynomial bands. For \(t=5\), the affine \(q_*\) and the two barycentric sums on the first four nodes give
\[
 \left[\sum_{i=1}^{4}\frac{z_i}{w_i}
          \binom{1}{z_i}\begin{pmatrix}1&z_i\end{pmatrix}\right]
            \binom{-z_5}{1}=0 .
\]
The first three already have \(z_i/w_i=1/V_4'(z_i)\), and the complete four such barycentric weights kill powers zero to two. The matrix in brackets is therefore a multiple of
\(\binom{1}{z_4}(1,z_4)\). Since \(z_5\ne z_4\), that multiple is zero. Hence
\[
                              w_i=z_i V_4'(z_i),\qquad 1\le i\le4 .
\tag{3}
\]
This conclusion also holds when the two cuts use different \(a\); it is not a contradiction by itself.

## 3. The equal-exponent proper-root comparison

Take \(U_3=V_3\), \(V=V_4=(x-u)U_3\), \(u=z_4\). Suppose the fourth and fifth use the same value of \(a\). Define \(L_a\) by \(x^a L_a P=J[x^{a-1}P]\). The numerical input \(v X^{a-1}U_3(X)\) is zero on the strict fourth prefix and the fourth is explicit. If \(a=1\) its degree is three, and its discrepancy in (1) is affine. If \(a=2\) its degree is four, and its discrepancy is affine with genuine root zero from the earlier weighted origin. Thus in both cases
\[
                 L_a U_3=D V'+E V,\quad \deg D\le1,\ E\text{ constant}.
\tag{4}
\]
Here (3) identifies the polynomial multiplier at all four proper witnesses; the allowed \(D\) is merely constant in the \(a=2\) case but the weaker affine bound suffices. Polynomial division by \(V\) gives (4) and \(E=-4D'\) by leading degree. Similarly, \(v X^{a-1}V(X)\) is zero through the explicit fifth. The degree is four or five; if anchored, the true origin factors the error once. At the first four witnesses its remaining multiplier is affine, and (3) gives
\[
                  L_a V=A V'+B_0V,\quad \deg A\le1,\ B_0\text{ constant}.
\tag{5}
\]
The formal operator \(x\partial+a\) inverts \(L_a\). Apply it to (4) and (5). With \(K_A=A'+B_0\), \(K_D=D'+E\), eliminate \(xV''\) at each root \(r\) of \(V\) to give
\[
                       A(r)U_3(r)=r(AK_D-DK_A)(r)V'(r).
\]
At the three roots of \(U_3\), nonzero and simple, the affine polynomial \(AK_D-DK_A\) must vanish, hence is identically zero. At \(u\), \(U_3(u)\ne0\) and so \(A(u)=0\). If \(A\equiv0\), (5) would make the monic quartic with nonzero constant an eigenvector for the distinct monomial eigenvalues \(1/(j+a)\), impossible. Then (5)'s differentiated equation at \(u\ne0\) forces \(K_A=0\), and the same affine identity forces \(K_D=0\). In particular \(D'=E=0\). From the leading coefficient of (5) and \(B_0=-A'\), 
\[
                  A=\frac{x-u}{3(a+4)},\qquad B_0=-\frac1{3(a+4)} .
\]

Normalize \(u=1\) by a nonzero rescaling of the clocks (or keep \(x-u\) and rescale at the end). Put \(d=3(a+4)\), \(e=2(a+5)\), \(B_1=J[x^{a-1}V]\), \(B_2=J[x^a V]\). The last identity and differentiation give
\[
 B_1=x^a(P_1V'+R_0V),\quad
 e B_2=(d x-a)B_1-x^a(x-1)V,\quad
 P_1=(x-1)/d,\quad R_0=-1/d .
\]
Consequently \(B_2=x^a(P_2V'+R_1V)\) with \(P_2=(d x-a)P_1/e\), \(R_1=((d x-a)R_0-(x-1))/e\). The primitive \(B_2\) also comes from a genuine zero strict-prefix scalar input at the fifth and has zero output at that explicit pivot. By (1), and the actual weighted origin root if \(a=2\), its effective multiplier is quadratic. The first four witnesses identify the affine/quadratic multipliers of \(B_1,B_2\) with \(P_1,P_2\) using (3) and polynomial interpolation. At \(r=z_5\), both are then required to equal the true primitive values with the **same** amplitude \(w_r\), yielding
\[
             (w_r-rV'(r)) P_j(r)=r V(r) R_{j-1}(r),\qquad j=1,2 .
\]
The common factor \(r V(r)\) is nonzero, but \(R_0P_2-R_1P_1=(x-1)^2/(de)\), nonzero at \(r\ne1\). This is the contradiction. The denominators are \(de=180\) for \(a=1\) and \(de=252\) for \(a=2\), both over the reals. Normalizing \(u\) is not an ordering step; all calculations are in actual physical chronology.

Thus if \(o\) precedes \(z_4\) use \(a=2\) at both cuts; if \(o\) follows \(z_5\) use \(a=1\) at both. The prior early-origin result already excludes \(o\) before \(z_3\). No count restriction outside this stated rank cell is asserted.

## Replay

The two exact replay paths check the actual cut margins, both effective-head exponents, the barycentric conclusion, and the two exact final primitive/residual evaluations. The fourth/fifth diagonal and true grade budgets are supplied mathematically above with the original input manifests.
