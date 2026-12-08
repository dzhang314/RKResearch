# One-stage saving for a prescribed common diagonal

The interpolation construction in [PRESCRIBED-COMMON-DIAGONAL.md](PRESCRIBED-COMMON-DIAGONAL.md) already gives a uniform quadratic upper bound. A translated clock grid saves one stage, for every prescribed diagonal and every admissible coefficient ring.

**Theorem.** Over a nonzero commutative unital ring in which \(p!\) is invertible, any specified common diagonal \(\gamma\) admits order at least \(p\) with \(p(p+1)/2-1\) stages for \(p\ge2\). For \(p=1\) one stage suffices. All coefficients are in \(\mathbb Z[1/p!][\gamma]\); if \(\gamma\ne0\), the method is strict SDIRK. Appending the tall-tree correction from the previous construction gives exact order with at most \(p(p+3)/2-1\) stages for \(p\ge2\).

**Proof.** Use the same formal stage polynomial \(f_t(X)=X^{|t|-1}/F(t)\) as in the preceding proof. Start with two stages with rows \(\gamma\) and \(1,\gamma\), hence clocks \(\gamma,\gamma+1\). Both stages are exact through grade two. For \(k=3,\dots,p\), add \(k\) stages on clocks \(c_i=\gamma+i\), \(0\le i<k\). If \(\ell_j\) is the Lagrange basis on the preceding \(k-1\) clocks \(x_j=\gamma+j\), set
\[
a_{ij}=\int_0^{c_i}\ell_j(X)\,dX-\gamma\ell_j(c_i)
\]
on the preceding layer and put \(\gamma\) on the new stage diagonal. All other entries vanish. For every polynomial \(f\) of degree at most \(k-2\), the sum of this row against the preceding samples \(f(x_j)\), plus the diagonal contribution \(\gamma f(c_i)\), equals the formal primitive at \(c_i\). In particular these are the actual row sums. Induction on tree size, exactly as in the earlier construction, proves that new stage tree weights through grade \(k\) are \(f_t(c_i)\). Integration of the final Lagrange basis from zero to one gives the required output weights. All grid differences and integration denominators are units. The count is \(2+3+\dots+p\). The original first stage is still a pure \(\gamma\)-stage and can be shared with the tall-tree correction, which adds \(p\) stages. No extra inverses are needed for exact order.

The earlier quadratic upper bound, not the more costly general height-preserving lift, is the relevant comparison. This refinement does not improve the currently known unrestricted real minima.

The exact arithmetic check below enumerates all rooted trees through order eight and verifies the denominator-cleared conditions at three distinct diagonal values modulo 101.

## Isolated-defect corollary

The prescribed-diagonal quadratic order construction (including the earlier one) is sufficient to remove the strict-SDIRK caveat in [the isolated-defect asymptotic theorem](../tree-isolation-sharp-growth/ASYMPTOTICS.md). Append the isolated-tree correction to a base of order at least \(n-1\), using the same prescribed diagonal. The base's quadratic stage cost is negligible relative to the worst-case isolated width. Hence the same precise logarithmic asymptotic holds for the largest minimum combined stage count of two order-at-least-\(n-1\) methods with that prescribed diagonal differing only on a selected order-\(n\) tree by a unit. This is an expressivity theorem, not a minimum ordinary-stage growth theorem.

## Exact order with only one additional stage

For \(p\ge2\) the exact-order bound improves further to \(p(p+1)/2\), saving \(p\) stages relative to the original prescribed-diagonal ledger. Add just one more stage to the final layer, at clock \(\gamma+p\), using the same preceding-layer interpolation formula. In the case \(p=2\), use the three stages with clocks \(\gamma,\gamma+1,\gamma+2\), with coefficients 1 and 2 from the first stage respectively. Each final stage remains exact through grade \(p\).

Define the linear functional \(L\) on polynomials of degree at most \(p\) by
\[
L(X^k)\coloneqq
\begin{cases}
1/(k+1),&0\le k<p,\\
0,&k=p.
\end{cases}
\]
Choose the output weights \(b_j=L(\ell_j)\), where \(\ell_j\) is the Lagrange basis on the \(p+1\) final clocks. The differences have absolute value at most \(p\), so no denominator not already inverted by \(p!\) occurs. For every tree through order \(p\), the polynomial stage weights give the required output using the first \(p\) moments of \(L\). But for the order-\((p+1)\) bush the elementary weight is exactly \(L(X^p)=0\). The denominator-cleared order condition therefore fails by the unit \(-1\), even when \((p+1)!\) is not invertible.

For \(p=1\), take the first two translated stages with weights \(\gamma+1,-\gamma\): their sum is 1 and the next bush weight vanishes. Thus exact order needs at most two stages in this case. The new exact replay checks 1,062 lower-order conditions and 24 zero bush weights, over the same three diagonals modulo 101. The earlier path padding remains valid independently, but is no longer needed for this improved existence bound.


## Exact order at the smaller at-least-order stage budget

If the next-grade residual is required only to be nonzero, rather than to be a unit for one universal tableau, no additional stage is needed. For \(p\ge3\), keep all preceding interpolation blocks and use \(p\) final clocks \(h,h+1,\ldots,h+p-1\), where \(h\in\{0,\ldots,p\}\). Each final stage is exact through grade \(p\) by the same interpolation argument.

Write \(q_h(X)=\prod_{j=0}^{p-1}(X-h-j)\). The degree-\((p-1)\) interpolant of \(X^p\) at these clocks is \(X^p-q_h(X)\). Therefore the denominator-cleared order-\((p+1)\) bush residual is
\[
E(h)=1+(p+1)\sum_{k=0}^{p-1}\frac{[X^k]q_h(X)}{k+1}.
\]
Its leading coefficient as a polynomial in \(h\) is \((p+1)(-1)^p\). Consequently the \(p\)-th forward difference is \((p+1)(-1)^p p!\). If all \(p+1\) candidate residues vanish, this identity makes \(p+1=0\) in the coefficient ring, in which case \(E(h)=1\), a contradiction. At least one candidate has exact order \(p\) with \(p(p+1)/2-1\) stages.

For \(p=2\), use the two stages with clocks \(\gamma,\gamma+t\), \(t=\pm1\), and ordinary two-point Lagrange integration. Their cleared grade-three bush residuals are
\[
E_t=1-3\gamma-\frac32t+3\gamma^2+3\gamma t.
\]
If both vanish, the cleared condition makes \(3\) a unit; subtracting them gives \(\gamma=1/2\), but then \(E_t=1/4\ne0\). Thus the same stage budget works for order two. Over a local ring the candidate can be chosen to have a unit residual by reducing modulo its maximal ideal. Over a general ring the preceding argument proves a nonzero residual, not necessarily a unit simultaneously at every maximal ideal. The previous one-extra-stage construction retains its stronger uniform zero-bush certificate.

