# The two-clock Heun obstruction with an arbitrary second abscissa

The [two-clock order-twelve exclusion](https://github.com/dzhang314/RKResearch/tree/f4279ba3d7a4f5c02d74de04551fdeb914b9a296/ai-generated/research/erk12-f3-heun-independent-two-clock-order12-veto) holds with the second old abscissa \(c_2=\alpha\) for **every nonzero real \(\alpha\)**. Keep its first honest clock \(b=1/5\), two independently moving clocks \(x,y\), fixed suffix, and the other physical, score and adjoint assumptions. The cubic barycentric premise of the pinned proof need not be imposed; it follows from the original order conditions. The result does not decide order eleven here or exclude arbitrary 19-stage methods.

The two-stage order-two head and its actual output evaluation now have the old matrix and derivative decoder
\[
 A_{\!0}\coloneqq
 \begin{pmatrix}0&0&0\\ \alpha&0&0\\
    1-\frac1{2\alpha}&\frac1{2\alpha}&0\end{pmatrix},\qquad
 D_\alpha(X)\coloneqq
 \left(1-X+3(1-\alpha^{-1})X(1-X),\
       3\alpha^{-1}X(1-X),\
       3X^2-2X\right).                                                 \tag{1}
\]
This decoder reproduces constants and abscissae, selects the first and third old stages at \(X=0,1\), and integrates to the third old row. In the reflected coordinate, the compensated size-three chain is \(-2K\), and the bush is \((3\alpha-2)K\), where \(K(T)=T(T-1)\). Use the **chain** in the rough-pair cancellation in the pinned proof. It has nonzero primitive error \(2(JK)(a)\) on the rough pair, also at \(\alpha=2/3\) where the bush defect vanishes. The size-four unary extension of the chain still has compensated source \(3E(K-KT)-6\mathbf X_K\), and hence gives \(-6\mathbf U\) on the honest and retained stages. These are the low-degree identities that allow us to run the original signed moment argument.

## The cubic adjoint numerator follows from order twelve

First isolate \(\nu S_t\) for the size-three chain \(t\), without assuming any barycentric representation for \(\nu\). The decoder is exact on the profiles through size two, so the rough and mirror stages agree on all profiles through size three. In particular the retained endpoint's extra mirror difference does not change its primitive of \(t\). The actual primitive error of \(t\) is zero on all scored sites except the rough pair: the honest integration of \(K\) gives this on the honest and retained slots, and the old scored first stage is at \(X=0\). The rough error is \(2(JK)(a)\); the mirror error is this value minus \(\nu S_t\). Comparing the order-four extension of \(t\) with the scalar order-four star therefore gives \(\nu S_t=0\), because the rough scores are \(1,-1\). Now use the root with children \(t,u\) and replace each child by its number of leaves, separately and together. These original identities have order at most twelve for \(|u|\le8\), and the nonzero common rough error of \(t\) shows that the two rough primitives of \(u\) coincide. Thus \(\nu S_u=0\) for all \(|u|\le8\), still without the barycentric premise.

The same original identities used in the pinned adjoint argument give \(\mathbf d_3^{\mathsf T}S_u=0\) for \(|u|\le8\): use a root with child \(u\) and up to three extra leaves, and \(u\) with up to four leaves added at its root. In each case the rough pair cancels by the previously earned agreement of the primitives and profiles, so the retained-stage correction vanishes as well. The two exact integrals are the same by reversing \(\int_0^1 T^3\int_0^{1-T}X^{|u|-1}\,dX\,dT\). The decoder contributions likewise cancel by this integration and scalar quadrature through degree eleven. Neither calculation uses a formula for \(\nu\).

On the honest slots the size-three chain and sizes four through eight stars give the polynomials \(-2X(X-1)\) and
\(X^j-\alpha^j D_{\alpha,2}(X)-D_{\alpha,3}(X)\) for \(3\le j\le7\). They span precisely the degree-at-most-seven polynomials vanishing at both endpoints: the displayed polynomials vanish there and have distinct degrees \(2,\ldots,7\). The size-four unary extension of the chain gives \(X^3\), filling out the space of degree-at-most-seven polynomials vanishing at \(X=0\). Since \(\nu\) is supported on the honest slots, it annihilates this entire space. In the genuine relation \(\mathbf d_3^{\mathsf T}=(\nu_i s(T_i))_i^{\mathsf T}\), the quadratic coefficient of \(s\) is nonzero by the pinned literal tail calculation, which does not use the barycentric premise. The same source polynomials multiplied by \(s(1-X)\) supply degrees eight and nine. It follows that \((T_i-1)\nu_i\) has zero moments through degree eight on the thirteen honest labels. By barycentric interpolation this is exactly
\[
                         \nu_i=\frac{C(T_i)}{(T_i-1)H'(T_i)},\qquad \deg C\le3.  \tag{2}
\]
Indeed such weights kill those nine moments by polynomial degree, and they form a four-dimensional space, the full nullspace of the nine Vandermonde rows. This proves the missing premise before it is used.

## Independence for the variable head

Only the independent early errors need a new check. For each of the nine actual size-five primitive columns, subtract the combination of \(\mathbf U,T\mathbf U\) determined by its first two honest entries. The replay computes these discrepancies using the literal old weights and the compensated recurrence, with polynomial coefficients in \(\alpha\). In the pinned tree enumeration, only columns 3 and 8 depend on \(\alpha\); both are affine. In particular, columns 1, 4 and 9 agree for every \(\alpha\ne0\). The check is done separately at the ordinary third tap, the singular third tap, and its fourth-row continuation.

- For \(x\ne15/43\), these three invariant columns alone give the guarded quintic projection of the pinned proof. In its exact field, column 4 determines \(U_y\) and column 9 fails.
- At \(x=15/43\), the invariant third-row equations force \(y=127/491\) and determine the third tap. The fourth-row coefficient and augmented ranks are \(2,3\) using only the invariant columns. The augmented minor from columns 1, 4 and 9 is \(126009618628608/11927020330427231544025\).

Thus the same three independent, totally isotropic vectors are forced at order twelve. Having derived (2), use the pinned proof's terminal identity, fixed tail ratios, and all three Jacobi-clock cases unchanged. They need no new assumptions on \(\alpha\); the replay delta does not recompute them.

Run `python3 replay.py` with SymPy. The three lines match `replay.expected.txt`. The upstream proof and replay are pinned in `UPSTREAM_SHA256SUMS`. This is an exact arithmetic extension, not a Lean verification.
