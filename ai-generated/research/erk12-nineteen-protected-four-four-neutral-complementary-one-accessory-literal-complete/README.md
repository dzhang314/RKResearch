# No literal one-positive-Q-accessory tableau in the complementary four/four chart

**Theorem.** In a real nineteen-stage strictly explicit ordinary order-twelve tableau satisfying the [protected neutral complementary four/four hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-invariant-fork/README.md), a literal invariant contrast is incompatible with exactly one of the two positive \(Q\)-roots being an accessory clock.

The [first-ten reduction](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-first-ten-three-exteriors/README.md) leaves the silent first positive honest score \(a\) at original physical 10, then four honest positive scores and three distinct exterior raw sites at 11–17. The last two scores \(d,e\) occur at 16 and 17. The other scores are \(h\), the accessory \(Q\)-root, and \(c\), the other \(P\)-root. The goal is to show that none of the seven possible sites can be placed at physical 13 once the first two sites after \(a\) are identified. The argument uses the actual transported order conditions, not an order claim for the shortened comparison.

Write \(x=(h,c,d,e)\), \(s_i=1-x_i\), \(B=\operatorname{diag}(s_i)\). Denote the signed row by \(S\), normalized so the actual relay on a site of reflection \(r\) is \(S(r-s_1)\). Its four individual honest weights and the three exterior raw weights are nonzero. Each exterior clock differs from all of \(s_1,\dots,s_4\); endpoints and the first clock \(a\) are not discarded. Write \(z,v,w\) for the three exterior reflections, named in their eventual chronological order.

Use the fixed invertible four-by-four matrix \(N\) of the [two-exterior proof, equation (2)](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-first-ten-three-exteriors/README.md#two-exterior-raws-leave-a-four-node-linear-algebra-problem). It is the transpose of the calibrated honest primitive: a true grade-six input supported in these seven sites with honest values \(\mathbf b\) has honest advance \(N^\top\mathbf b\). This holds because the earlier inputs vanish and the advance is zero at \(a\); the genuine \(G\)-correction is fixed there.

**Which honest values can we prescribe?** Set
\[
 \mu_i\coloneqq S_i(s_i-z)(s_i-v)(s_i-w).
 \tag{1}
\]
With all three exterior inputs available, every \(\mathbf b\) annihilating \(\boldsymbol\mu\) is attainable. Solve for the three signed raw inputs by their moments of degrees zero, one, and two (distinct clocks); subtract the degree-two remainder from a cubic, leaving the single condition (1). Exact signed grade-six membership then follows. If the first raw input at \(z\) must be zero, the allowable honest vectors instead annihilate both \(\boldsymbol\nu=(\mu_i/(s_i-z))_i\) and \(B\boldsymbol\nu\), or equivalently \(\boldsymbol\nu,\boldsymbol\mu\), by the same argument with two raw sites. With only the raw \(w\) left, they annihilate \(\boldsymbol\xi=(S_i(s_i-w))_i\), \(B\boldsymbol\xi\), and \(B^2\boldsymbol\xi\). These are actual selectors, with every unspecified earlier entry zero.

## Physical 11 and 12 must both be raw

Suppose the first site after \(a\) is honest \(i\). Its advance is zero for the three-raw selectors, so \(\mathbf k=N\mathbf e_i\) is proportional to \(\boldsymbol\mu\). Let \(\boldsymbol\ell=\operatorname{adj}(N)\mathbf e_i\). If the next site is another honest \(j\), impose \(b_i=0\): its advance then also vanishes, requiring \(N\mathbf e_j\in\operatorname{span}\{\mathbf k,\mathbf e_i\}\). The restrictions of those two columns to the three indices other than \(i\) are not proportional, by exact fixed arithmetic. If the next site is a raw \(z\), the grade-seven moment \(S(s-v)(s-w)\) instead shows that \(N(\mu_j/(s_j-z))_j\) belongs to that same span: the other two raw terms are canceled and the first raw advance is zero. Applying \(N^{-1}\), the three coordinates other than \(i\) would satisfy \(k_j/(s_j-z)=A\ell_j\). This would make the three pairs \((s_j,k_j/\ell_j)\) collinear; their cross-multiplied determinant is nonzero. Thus the first site is a raw \(z\). These computations use both possibilities \(i=h,c\); \(d,e\) are later by the prior theorem.

For every three-raw selector, the advance at this first raw vanishes. The same signed grade-seven moment therefore gives
\[
 N\boldsymbol\nu=\rho\boldsymbol\mu=\rho(B-zI)\boldsymbol\nu
 \tag{2}
\]
for some \(\rho\ne0\), since \(N\) is invertible. Suppose the second site were honest \(i\). Zero the first raw input; the advance at \(i\) then also vanishes. The two-raw description gives \(k_j=(A+B's_j)\nu_j\) for \(\mathbf k=N\mathbf e_i\) and some scalars \(A,B'\). Each \(k_j\ne0\). For \(B'=0\), (2) would make \((N\mathbf k)_j/k_j\) affine in \(s_j\); it is not. Otherwise \(\nu_j\) is proportional to \(k_j/(s_j-r)\) for some \(r\) distinct from the four \(s_j\). Substituting into (2), affine dependence of \((N\boldsymbol\nu)_j/\nu_j\) on the four \(s_j\) gives two univariate polynomial equations in \(r\). After removing only the forbidden factors \(r-s_j\), their gcd is one. This rules out both \(h,c\). Hence 12 is the second raw \(v\).

## The first two raw sites force two quadratics to share a root

Now \(\boldsymbol\nu=(B-vI)\boldsymbol\xi\), and \(\boldsymbol\mu=(B-zI)\boldsymbol\nu\). For selectors with the first raw input zero, the advances at both first raws vanish. Applying the signed moment \(S(s-w)\), which cancels the third raw, therefore gives \(N\boldsymbol\xi\in\operatorname{span}\{\boldsymbol\nu,\boldsymbol\mu\}\). By (2), \(N(B\boldsymbol\xi)=N\boldsymbol\nu+vN\boldsymbol\xi\) is in the same span. Thus the functions with these values at the four fixed points,
\[
 p_0(s_j)=\frac{(N\boldsymbol\xi)_j}{\xi_j},
 \qquad p_1(s_j)=\frac{(NB\boldsymbol\xi)_j}{\xi_j},
 \tag{3}
\]
are restrictions of quadratics **both divisible by \(X-v\)**: the two generators after division by \(\xi_j\) are \(s_j-v\) and \((s_j-z)(s_j-v)\). In particular the resultant of the two quadratics interpolating (3) at just the first three nodes is zero.

To see why this matters for physical 13, put
\[
 d_i\coloneqq\left[\prod_{j\ne i}(s_i-s_j)\right]^{-1},
 \qquad u_i\coloneqq d_i/\xi_i .
 \tag{4}
\]
The honest values \(\mathbf u\) can be completed using only the single remaining raw \(w\): the \(d_i\) annihilate every quadratic. This selector's advance is zero at the first two raws and at physical 13. Its two grade-seven signed moments \(S(s-w)\) and \(Ss(s-w)\) imply that \((\xi_i(N^\top\mathbf u)_i)_i\) is a linear combination of \((d_i)_i\) and \((d_is_i)_i\), the entire four-node nullspace of the first two moments. Hence
\[
 N^\top\mathbf u=(\lambda I+\eta B)\mathbf u . \tag{5}
\]
It remains to intersect the specific possible equality at physical 13 with the common-root condition (3).

* **Honest \(h\) or \(c\) at 13.** At that site \(i\) the advance vanishes, hence \(\lambda=-\eta s_i\) in (5). The determinant is now a cubic in \(\eta\).
* **Final exterior \(w\) at 13.** All raw advances vanish. The three signed grade-seven moments show \(S_i(N^\top\mathbf u)_i=\sigma d_i\). In particular the following *linear* equation on \(\mathbf u\) holds:
  \[
  S_3d_4(N^\top\mathbf u)_3-S_4d_3(N^\top\mathbf u)_4=0 .
  \tag{6}
  \]
  The normalization fixes \(S_3=\beta_d s_3^2(s_3/s_4-3/2)/(s_3-s_1)\) and \(S_4=-\beta_e s_4^2/[2(s_4-s_1)]\) by the last two actual folded adjoints. Thus (6) has fixed coefficients. The monic-in-\(\lambda\) determinant \(D\) of (5) is quartic. Append (6) as a fifth row to the pencil. The four minors containing it must vanish; the gcd over the fixed characteristic-zero field of their norms in \(K[\eta][\lambda]/(D)\) is a monic sextic \(g(\eta)\).

## Exact exclusion on the cubic and sextic candidates

For each of the three cases, take the signed cofactors \(H_i\) of the first three rows of (5). On a solution this vector is proportional to \(\mathbf u\) or is zero; no minor is assumed nonzero. The values in (3), after replacing \(\xi_i=d_i/u_i\) and clearing denominators homogeneously, are
\[
 \frac{H_j}{d_j}\sum_i N_{ji}d_i\prod_{k\ne i}H_k,\qquad
 \frac{H_j}{d_j}\sum_i N_{ji}s_i d_i\prod_{k\ne i}H_k .
 \tag{7}
\]
Both have the same overall scale, and both vanish identically if all cofactors vanish. Form the two quadratics by interpolation at the first three nodes and take their ordinary quadratic resultant \(R\), using its homogeneous formula even if a leading coefficient vanishes. Equation (3) requires \(R=0\).

For either honest site the cubic and \(R\) have unit gcd in \(K[\eta]\) for every fixed orientation. For the exterior site the remaining algebra has the explicit monic presentation \(K[\eta,\lambda]/(g,D)\), free of dimension \(6\cdot4=24\). At every fixed orientation \(R\) acts invertibly there. The certificate checks this last fact by reducing **the finite multiplication determinant**, not a free raw clock: all fixed coefficients, the monic sextic, and the monic quartic are defined at the good place \(479,\ \omega\mapsto44\) of the degree-eight fixed field. The nested polynomial norm is the determinant of multiplication by \(R\) on this free basis; each of its fifteen residues is nonzero, so each characteristic-zero determinant is nonzero. This remains valid for multiple roots or nonfields in either quotient. No condition on the existence of a reduction of an unknown tableau is involved. All three sites at 13 have therefore been excluded.

**Scope.** This closes the entire *literal* exactly-one-positive-\(Q\)-accessory alternative of the original four/four chart. It is not the full neutral four/four case or an unrestricted width-nineteen obstruction. The proof and exact arithmetic replay are not a new Lean theorem.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
