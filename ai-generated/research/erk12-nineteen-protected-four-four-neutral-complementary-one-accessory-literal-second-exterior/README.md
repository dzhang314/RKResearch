# The silent first score needs two later exterior raw stages

**Theorem.** In the original real width-19 ordinary ERK12 protected neutral complementary four/four **literal one-positive-\(Q\)-accessory** chart, at least two retained raw stages after the first honest positive score have nonzero folded relay. In particular if the silent first score is physical 11, both raw sites between it and the last two scores are exterior sites, not peers at \(h\), the positive accessory \(Q\)-root.

Use the [first-score reduction](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-silent-first/README.md): the nonaccessory positive \(Q\)-root \(a\) is the first honest score at 10 or 11; at least one later raw has nonzero relay. The [one-accessory tail](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-tail/README.md) gives the other four positive scores \(h,c,d,e\), where \(c,d,e\) are \(P\)-roots, \(d,e\) occur at 16,17, and \(h\) need not precede \(c\). Write \(s_j=1-j\) for a positive forward clock, \(t=s_h,\ u=s_c,\ y=s_d,\ x=s_e\). Normalize the signed row \(S\) so that \(\Omega_j=S_j(s_j-t)\). All retained raws after \(a\) except possible \(h\)-peers have nonzero relay. The two \(h\)-raws precede \(h\); at least one precedes \(a\), since the [original nonzero \(Au^h\) at every honest positive](../erk12-nineteen-protected-four-four-neutral-complementary-origin-primitive/README.md#2-origin-partition-and-the-one-positive-accessory-case) requires an earlier \(h\)-raw. Thus at most one \(h\)-raw can follow \(a\). This already proves the two-exterior assertion when \(a\) is at 10, since three raws follow it.

Assume \(a\) is at 11 and a raw \(R\) on the \(h\)-fibre follows it. The other raw \(I\) is exterior, with \(\Omega_I\ne0\) and reflected clock \(z\ne t,u,y,x\). Both \(R\) and \(h\) have nonzero signed weight by the original rank-two raw-feature argument. The point is to extract a *second* genuine grade-six selector whose honest interpolant is known even though the signed \(h\)-score is not silent.

## The repeated \(h\)-clock yields an independent first column

Besides the silent indicator \(\mathbf e_a\), the actual comparison vector
\[
 \mathbf w\coloneqq \mathbf e_h-(S_h/S_R)\mathbf e_R
 \tag{1}
\]
lies in grade six: it kills \(S\mathcal P_3\) because \(s_R=s_h\), and its literal lift kills the omitted contrast. Its honest interpolant is the full cardinal at \(h\). Both selectors have zero advance at \(a\) by strictness. For \(k=a,h\), let
\[
 K^k_j\coloneqq
 \bigl(JF_k(j)-G(j)JF_k(a)/G(a)\bigr)/F'(k),
 \qquad F_k(X)\coloneqq F(X)/(X-k),\quad G\coloneqq JF.
 \tag{2}
\]
These are the honest advances of the two selectors, calibrated at the **same** first clock \(a\), by the true grade-seven honest trace \(G\mathcal P_0\); the cardinal differs from \(F_k/F'(k)\) by a multiple of \(F\). In particular \(K_c^h,K_h^h\ne0\). The raw \(R\) precedes \(h\), and also \(c\): otherwise (1) would have no donor at \(c\) before either \(R\) or \(h\), contradicting \(K_c^h\ne0\).

Scale the raw \(I\)-coordinate by \(\Omega_I\), so its new relay is one. Denote the two scaled raw advances there by \(K^k_I\); no advance at \(R\) is inferred from the silent indicator. For each \(k=a,h\), the genuine grade-seven moments \(\Omega,\Omega(s-z)\) give
\[
 \begin{split}
 K^k_I&=-\Omega_cK_c^k-\Omega_dK_d^k-\Omega_eK_e^k,\\
 0&=\Omega_c(u-z)K_c^k+\Omega_d(y-z)K_d^k+\Omega_e(x-z)K_e^k .
 \end{split}
 \tag{3}
\]
Both \(h\) and \(R\) have zero relay, so there are no missing terms. The final values \(\Omega_d=\beta_d y^2(y/x-3/2)\) and \(\Omega_e=-\beta_e x^2/2\) are known. Eliminating \(\Omega_c(u-z)\) in (3) fixes \(z\):
\[
 z=\frac{y\Delta_d+x\Delta_e}{\Delta_d+\Delta_e},\qquad
 \Delta_j\coloneqq\Omega_j(K_c^aK_j^h-K_c^hK_j^a).
 \tag{4}
\]
At all fixed orientations \(\Delta_d+\Delta_e\ne0\), the resulting \(z\) differs from every fixed score, and both \(K_I^a,K_I^h\) are nonzero. In particular, \(\mathbf w\) has a nonzero advance at \(I\). It cannot have this advance before either of its only inputs: since \(R\) already precedes \(h\), \(R\) precedes \(I\) too. Consequently \(R\) is at 12 and \(I,h,c\) are the sites 13–15 in some order.

## The fixed column leaves three taps and five inconsistent equations

Now \(\bar A\mathbf w\) has zero entry at \(R\) by strictness. Its true signed zeroth moment therefore gives
\[
 S_h=-[S_IK_I^h+S_cK_c^h+S_dK_d^h+S_eK_e^h]/K_h^h .
 \tag{5}
\]
Here \(S_j=\Omega_j/(s_j-t)\) for \(j=I,c,d,e\). Thus all relevant signed weights and relays are fixed in the degree-eight Lobatto field. No original positive or negative raw coefficient, no free clock and no signed weight was fixed arbitrarily.

On the last five sites \(I,h,c,d,e\) the two true folded ordinary adjoints determine both taps into \(d,e\) from each of 13–15 in terms of the three internal strict taps among those three stages. The five additional necessary affine equations are the same [folded-annihilator evaluations](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-silent-first-complete/README.md#3-five-genuine-comparisons-suffice): for \(\Omega\bar A\) and for the fourth integrated-by-parts residual, divide by the nonzero signed weights, interpolate quadratically on \(I,d,e\), and compare at \(c,h\); for the fifth residual interpolate cubically on \(I,c,d,e\) and compare at \(h\). Nothing before 13 contributes to *these columns*, even though the earlier \(R\)-site was essential for (1)–(5).

For each of 15 fixed-clock orientations and six orders of \(I,h,c\), direct Gaussian elimination over the characteristic-zero field gives coefficient rank **3** and augmented rank **4**. The required taps do not exist. This proves the theorem. It does not exclude two or three exterior raws or solve the unrestricted nineteen-stage question.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    python -B check.py | diff -u check.expected.txt -
