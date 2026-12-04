# The primary prefix polynomial recovers all four late measured clocks

**Theorem.** In the entire real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 chart \((2,3)\), choose the **primary** polynomial \(P\) from the [nodal theorem](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md): the interpolant of the actual head at seven distinct early clean labels, or the monic hull when only six distinct early clean labels occur. Write \(m_j=\int_0^1(1-X)^jP(X)\,dX\). Then \(m_2\ne0\). The four original measured clocks
\[
 \{c_{13},c_{14}\}=\{a,b\},\qquad c_{15}=c_{16}=v,\qquad c_{17}=u
\]
are determined by \(P\), up to interchanging \(a,b\). The values of the compensated ordinary score times the primary vector at these four labels are determined too, with the two positions at \(v\) pooled. This theorem does **not** assert \(m_2\ne0\) for every possible scalar model of a vector zero through 12: the terminal model \(F\) is a counterexample. Nor does it turn unspecified true shared-root data into fixed constants.

## Identify the discrete measure and prove its second moment is nonzero

Take the actual formal lift \((\mathbf p,P)\) used in the nodal theorem. For seven distinct early cleans it is \(P(C)\mathbf1-\mathbf w\) corrected by the five pure dirty indicators; for six distinct early cleans the term \(-\mathbf w\) is absent. In either case the first twelve numerical coordinates are zero. At 19 the indicators vanish: \(\operatorname{diag}(\mathbf b)U\subset\langle h\rangle\), whereas \(b_{19}\ne0\) and \(h_{19}=0\). The genuine grade-five head has \(w_{19}=0\) by the [clean-carrier theorem](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md). Thus \(p_{19}=P(1)\) in both cases.

Put \(d=1-u,\ \alpha=1-a,\ \beta=1-b\) and \(\mathcal S=\{\alpha,\beta,d,2d\}\). All four reflected clocks are distinct and nonzero by the [rigid physical adjoint chronology](../erk12-late-surplus-two-three-rigid-final-seven/README.md). For \(s\in\mathcal S\), let \(w_s^{\mathrm{out}}\) denote the sum of \(B_i p_i\) on the corresponding measured positions among 13–17. It is a single actual product at \(\alpha,\beta,d\) and a sum of the two at \(2d\); it is not the forward head \(w_i\). Original order gives
\[
 \begin{aligned}
 m_0-P(1)/42&=\sum_{s\in\mathcal S}w_s^{\mathrm{out}},\\
 m_j&=\sum_{s\in\mathcal S}s^j w_s^{\mathrm{out}},
                        &&1\le j\le5 .
 \end{aligned}                                                     \tag{1}
\]
Indeed each mark costs at most \(6+5=11\). The localized row \(h\) kills the original numerical input, so replacing \(\mathbf b^\top\) by \(B=\mathbf b^\top+\gamma h\) does not change these marked moments. We have \(B_{18}=0\), and at 19 only the unmarked term survives with \(B_{19}=1/42\).

If \(m_2=0\), the [Hermite law](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) gives \(m_3=m_4=m_5=0\) as well. Equation (1) for these four moments is the Vandermonde system at the four distinct nodes, multiplied by nonzero \(s^2\). All four scores would be zero. In particular \(B_{13}p_{13}=B_{14}p_{14}=0\). Both compensated scores are nonzero; we show that at least one of the two clean numerical reads is nonzero in every physical census.

* With seven distinct early cleans and coprime monic \(Q=X-\xi\), on a new nonterminal clean \(j\) the numerical read is \(P(j)-F(j)/(j-\xi)=-F(\xi)H_7(j)/[H_7(\xi)(j-\xi)]\ne0\). Both measured \(a,b\) are new.
* With seven distinct early cleans and a shared root, the shared clock \(\xi\) is one of the seven, and the primary interpolant is \(F/(X-\xi)+\lambda\ell_\xi\). On an inactive shared root the early reading is zero, whereas \(F'(\xi)\ne0\). On an active shared half, double with an early clean, or newly measured shared label, the sole early clean differs from the continued value \(F'(\xi)\), by respectively the [weighted-pool and rigidity argument](../erk12-late-surplus-two-three-finite-eleventh/README.md#1-the-usual-quadratic-and-the-exceptional-identity) and the rigid census. More explicitly, on an active unmarked root the only alternative has six distinct labels and is treated below; at an active \(u,a,b\) the nonzero weighted difference \(\sum_{\rm clean}(g-\gamma B)(w-w_*)=\gamma w_*\omega_\xi\) must be carried by the sole earlier clean; at the shared double with an earlier clean its nonzero residual is \(R_i(w_i-w_*)=-w_*\omega_\xi\). Thus \(\lambda\ne0\) for each listed case. At least one of \(a,b\) is both new and nonshared (even when the other equals \(\xi\)). Its actual read is \(\lambda\ell_\xi(j)\ne0\).
* With six distinct early clean labels, both \(a,b\) are new. Their values are \(H_6(a),H_6(b)\ne0\). This argument is the same for the early duplicated clean and the alternative of an early duplicated dirty status; neither introduces an unknown pole reading into the choice \(P=H_6\).

This contradicts the supposed zero of \(m_2\). In particular (2) in the Hermite law determines \(d=m_3/(3m_2)\) for every such primary polynomial. The moment map has rank one on the actual two-dimensional first-twelve space of grade-six scalar aliases, with kernel precisely the terminal direction.

## Determine the unordered pair without a tail search

Define \(\mu_0=(m_0-P(1)/42)/m_2\), \(\mu_1=m_1/m_2\), and let \(S=\alpha+\beta,\ T=\alpha\beta\). Multiplying the four-atom moments (1) by the monic polynomial
\[
                 K(Y)=(Y-d)(Y-2d)(Y^2-SY+T)
\]
gives two recurrences: the integrals of \(K\) and \(YK\) against the terminal-removed four-atom row both vanish. Substitute \(m_3/m_2=3d,\ m_4/m_2=8d^2,\ m_5/m_2=20d^3\). The recurrence from \(YK\) gives \(S=2d+2\mu_1T\). The other now gives
\[
 T\big(1-4d^2\mu_1^2-3d\mu_1+2d^2\mu_0\big)
                                =d^2(4d\mu_1-1).                  \tag{2}
\]
The right-hand side is nonzero. Otherwise \(4d\mu_1=1\) and the first recurrence makes \(T-2dS+4d^2=0\), forcing one of \(\alpha,\beta\) to equal the distinct doubled clock \(2d\). Thus the bracket in (2) is nonzero too. It follows that \(T,S\) are rational functions of the actual scalar moments, and \(\alpha,\beta\) are the two roots of \(Y^2-SY+T\). For a real tableau its discriminant is strictly positive and neither root is \(0,d,2d\). These conditions give practical rejection tests; they are not hypotheses needed to divide by a guessed quantity.

Finally, for each \(s\in\mathcal S\) take the cubic Lagrange cardinal polynomial \(\ell_s\) on the four **reflected** nodes. Applying (3) of the Hermite law and (1) to \(\ell_s\) yields
\[
   s^2 w_s^{\mathrm{out}}
           =m_2\big[\ell_s(2d)+d\,\ell_s'(2d)\big].              \tag{3}
\]
For \(s\ne2d\) this is nonzero: \(\ell_s'(2d)=K'(2d)/[(2d-s)K'(s)]\). Hence all three individual non-double products \(B_ip_i\) at the half and the two measured new scores are nonzero. At the double (3) specifies only the sum, not the separate two coefficients. All formulae are unchanged if a multiple of the terminal alias \(F\) is added consistently to the primary pair, because \(F(1)=1,\int F=1/42\) and its positive-degree reflected moments through five vanish.

This is a scoped original-tableau proof with symbolic verification; no unrestricted stage bound or native Lean theorem is claimed.
