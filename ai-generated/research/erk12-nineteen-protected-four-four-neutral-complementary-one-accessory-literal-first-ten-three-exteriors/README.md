# The literal one-positive-accessory branch forces physical 10 and three exterior raws

**Theorem.** Consider the real nineteen-stage strictly explicit ordinary order-twelve protected neutral complementary four/four chart with a literal contrast and exactly one positive \(Q\)-accessory. The first positive honest score is **physical 10**. Both nondirty raw peers of the positive accessory \(h\) precede it. Between this score and the two final scores there are exactly three raws, all exterior to the \(h\)-fibre and all with nonzero signed relay. The three exterior clocks are distinct. This does not exclude the resulting physical-ten case or an unrestricted nineteen-stage method.

The previous [second-exterior theorem](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-second-exterior/README.md) gives a silent first positive \(a\) at 10 or 11 and at least two later exteriors. The other four positive sites are \(h,c,d,e\), with \(d,e\) at 16,17. The only possible other late raw is one \(h\)-peer \(R\). The [single-accessory fibre analysis](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-tail/README.md) shows that late exteriors have distinct clocks: the dirty indicator and the sole nonzero off-\(Q\) accessory vector precede \(a\); on every other nondirty exterior clock all eligible raw features agree, so full retained rank allows at most one. They have nonzero signed weights and no exterior can share a clock with \(h,c,d,e\). They may have an endpoint clock or the clock of \(a\). No general nonzero-raw-ordinary-weight hypothesis is used.

## Two exterior raws leave a four-node linear-algebra problem

Use the reflected interior clocks \(s_i=1-x_i\), \(i=1,2,3,4\), where \((x_1,x_2,x_3,x_4)=(h,c,d,e)\), not necessarily in chronological order. Let \(z,v\) be the two distinct exterior reflections. On the four sites put
\[
 \mu_i\coloneqq S_i(s_i-z)(s_i-v),\qquad i=1,\dots,4 . \tag{1}
\]
Each \(\mu_i\ne0\), where \(S\) is the folded signed row. We allow a preliminary site \(R\) only in the case where \(R\) immediately follows \(a\); all inputs in the next construction are set to zero there as well as at \(a\).

An actual grade-six selector can have *any* four honest values \(\mathbf b\) satisfying
\(\sum_i\mu_i b_i=\sum_i s_i\mu_i b_i=0\). Complete these four values using the two actual exterior values: first make the signed zeroth and first moments zero, possible since \(S_z,S_v,z-v\ne0\); divide each remaining cubic by \((s-z)(s-v)\). Its quotient has degree at most one and its remainder is already annihilated, so all four signed moments vanish. The lifted vectors also kill the literal contrast. This is genuine membership in the exact grade-six space, not a restriction just on formal values.

Put \(F\) monic on zero and the five positive nodes, \(G=JF\), \(F_k=F/(X-k)\), and set
\[
 N_{ji}\coloneqq
 \frac{JF_{x_j}(x_i)-G(x_i)JF_{x_j}(a)/G(a)}{F'(x_j)} .
 \tag{2}
\]
The actual honest advance of this input is \(N^\top\mathbf b\): use the anchored degree-six cardinal interpolant and the true \(G\)-multiple correction at \(a\), where the advance vanishes. The potential preliminary \(R\)-advance also vanishes, since no earlier input is nonzero. The signed grade-seven annihilator \(S(s-z)(s-v)\) cancels both exterior advances; thus the honest advance annihilates \(\boldsymbol\mu\). Since this holds on the entire codimension-two input space,
\[
 N\boldsymbol\mu=(\lambda+\rho\,\mathrm{diag}(s_i))\boldsymbol\mu .
 \tag{3}
\]
Here and below \(\lambda\) denotes a scalar multiple of the identity in a matrix sum.

The fixed matrix \(N\) is invertible. Consequently the space of dual vectors
\[
 V\coloneqq N^{-1}\operatorname{span}\{\boldsymbol\mu,\mathrm{diag}(s_i)\boldsymbol\mu\}
\]
is two-dimensional and contains \(\boldsymbol\mu\). **Strictness puts a second particular vector in \(V\).** Consider the first of the six active sites (the two exterior and four honest sites). Its true advance is zero on every selector above, whether or not the stipulated preliminary zero-input \(R\) is present.

* If this first site is honest, say \(i\), then \(N\mathbf e_i\) annihilates the entire codimension-two input space, so \(\mathbf e_i\in V\).
* If it is the raw at \(z\) (interchange the two exterior labels if needed), the grade-seven moment \(S(s-v)\) cancels the other raw. The first raw advance and any preliminary \(R\)-advance are zero. Therefore \((\mu_i/(s_i-z))_i\in V\).

Either second vector is independent of \(\boldsymbol\mu\) and hence spans \(V\) together with it. In particular \(\boldsymbol\theta=\operatorname{adj}(N)\boldsymbol\mu\in V\). In the second case \(\theta_i/\mu_i=A+B/(s_i-z)\), a fractional-linear function of the four \(s_i\). In the first case the ratios are constant except possibly at one coordinate. In either case \(\delta_{ij}\coloneqq\theta_i\mu_j-\theta_j\mu_i\) satisfies the same cross-ratio equation, with no division by a difference of ratios:
\[
 (s_1-s_3)(s_2-s_4)\delta_{12}\delta_{34}-
 (s_1-s_2)(s_3-s_4)\delta_{13}\delta_{24}=0 . \tag{4}
\]

## Physical eleven and the preliminary-peer alternative are both impossible

If \(a\) is at 11, the [second-exterior theorem](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-second-exterior/README.md) leaves exactly the six active sites and no \(R\). The true silent selector \(\mathbf e_a\) has zero signed moments and grade six. Its honest first column is \(k_i=[JF_a(x_i)-G(x_i)JF_a(a)/G(a)]/F'(a)\). In this no-\(R\) case the moment \(S(s-z)(s-v)\) of its advance gives the additional linear equation \(\boldsymbol\mu^\top\mathbf k=0\).

For clarity, here is exactly how the finite check uses these equations. Let \(D\) be the monic-in-\(\lambda\) determinant of (3). Append \(\mathbf k^\top\) to the four pencil rows. The four maximal minors using that new row must vanish. Their norms in the free rank-four algebra \(K[\rho][\lambda]/(D)\) all have degree nine in \(\rho\); their common monic gcd has degree six. Take \(\boldsymbol\mu\) in (4) to be the signed cofactors of the first three pencil rows. At a physical solution those cofactors are a multiple of its four-vector or all zero; either way (4) must vanish. The norm of (4) is coprime to the sextic in characteristic zero at every fixed orientation. Thus \(a\) is not physical 11 and must instead be physical 10.

If \(a\) is at 10 and its next site **is** a surviving \(h\)-raw \(R\), there are again just the two exteriors and four honest sites after that preliminary \(R\). We do **not** assert \(\boldsymbol\mu^\top\mathbf k=0\), because the silent column can now reach \(R\). Use instead the true grade-six repeated-clock selector
\[
 \mathbf w\coloneqq\mathbf e_h-(S_h/S_R)\mathbf e_R .
 \tag{5}
\]
Its advance at \(a\) and at \(R\) vanishes by strictness. Its honest advance is the \(h\)-column of \(N^\top\): the honest interpolant is the cardinal at \(h\). The moment \(S(s-z)(s-v)\) now gives \((N\boldsymbol\mu)_1=0\). Since \(\mu_1\ne0\), equation (3) forces \(\lambda=-\rho s_1\). The determinant of the resulting one-parameter pencil has degree three. Its gcd with the cross-ratio polynomial (4), evaluated on the same signed cofactors, is again one at all fixed orientations. This excludes a preliminary \(R\).

## A later \(h\)-raw cannot occur either

If \(R\) follows \(a\), (5) still has its known honest advance \(K^h_j\), the \(h\)-cardinal calibrated at \(a\). It has a nonzero read at \(c\) and \(h\), so \(R\) precedes both (it precedes \(h\) independently by the actual strict-prefix theorem). At least one exterior follows \(R\): otherwise pairing that advance with \(\Omega(s-s_c)\) would give zero, whereas \((s_d-s_c)\Omega_dK_d^h+(s_e-s_c)\Omega_eK_e^h\ne0\) at every fixed orientation. These are the same genuine moments and fixed nonzero values as in the [two-column computation](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-second-exterior/README.md). Since the preceding section excludes \(R\) immediately after \(a\), the only order left has an exterior at 11, \(R\) at 12, then one exterior \(I\) and the scores \(h,c\) at 13–15.

Here (5) has zero advance at both preceding raws, including \(R\). Its true moments \(\Omega,\Omega s,S\) on the last five sites therefore give exactly the [five-site signed reconstruction](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-silent-first-complete/README.md#2-the-first-score-moments-determine-the-signed-weights), with just one changed input: the honest first column is \(K^h\) calibrated at \(a\), not \(K^a\). The new \(K_c^h,K_h^h\) denominators are nonzero. The exterior reflection is still distinct from the four relevant reflected clocks and its relay is nonzero. The same two folded ordinary adjoints determine the taps into \(d,e\) in terms of the three internal unknowns. The same five signed polynomial-interpolation constraints must hold. The separate modified-column certificate recomputes all ninety characteristic-zero gcds; each is one. This excludes the last possibility of a post-ten \(h\)-raw, so all three late raw sites are exterior.

**Replay.** The two scripts use python-flint 0.9.0 and the pinned degree-eight splitting field; no free clock, tap, or signed weight is reduced to a prime. The 15 fixed orientations represent all 120 permutations. This is a scoped mathematical proof and exact replay, not a new native Lean endpoint.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B cross_ratio.py | diff -u cross_ratio.expected.txt -
    python -B h_column.py | diff -u h_column.expected.txt -
