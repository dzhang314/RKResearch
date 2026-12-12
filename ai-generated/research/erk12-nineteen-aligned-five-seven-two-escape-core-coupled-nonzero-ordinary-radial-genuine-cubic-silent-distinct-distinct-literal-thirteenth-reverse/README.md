# Further reverse reads at the actual stages 14 and 13

**Theorem.** In the regular real nineteen-stage, order-twelve, silent-literal-origin, distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) chart, the literal stages 14 and 13 satisfy the reverse row equations below. Stage14 cannot be a numerical unit. In the zero-affine branch the second new double is not a unit either, and the two new double labels have at most one valid reverse orientation. The actual normalized 15/16 match is rational over the original first-eight coefficient field in this branch. These are necessary constraints, not a classification of feasible candidate pairs or a change to the unrestricted real ERK12 interval **19–20**. Written characteristic-zero proof with exact arithmetic replay, not native Lean.

## 1. A true grade-four reverse calculation at physical14

Use \(Y=I-C\) and the original rows \(\boldsymbol\beta^{\mathsf T}=\boldsymbol b^{\mathsf T}Y,\boldsymbol h^{\mathsf T}\). By the [literal match theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-reverse-pair/README.md), the first four reverse active positions are precisely physical \(18,17,16,15\), with reflected clocks \(\tau,\upsilon,\rho,\rho\), where \(\tau,\upsilon,\rho\) are distinct and \(\tau\rho(\rho-2\upsilon)\ne0\). Write \(a_i=\beta_i/h_i\) on active sites. Define the genuine row
\[
 \boldsymbol z^{\mathsf T}\coloneqq
 \left[\boldsymbol\beta^{\mathsf T}(Y-\rho I/2)
                 +(1-\rho/(2\tau))\boldsymbol h^{\mathsf T}\right](Y-\rho I).
\]
It vanishes at physical18 and 17 by their paid ratio formulas, at both matched sites by the factor \(Y-\rho I\), and at physical19 because both original rows are zero there. Thus \(\boldsymbol z^{\mathsf T}A\) vanishes on physical14 through 19.

The [true three-cost weighted row spaces](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#3-the-actual-aligned-grade-guard-and-the-two-pole-forms) and [multiclock reverse flags](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#1-the-entire-clock-filtration-of-the-backward-flag) give
\[
 \begin{aligned}
 (\boldsymbol\beta^{\mathsf T}Y^j)A-\boldsymbol\beta^{\mathsf T}Y^{j+1}/(j+2)
     &\in \boldsymbol h^{\mathsf T}P_j(Y) &&(j=0,1,2),\\
 (\boldsymbol h^{\mathsf T}Y^j)A
     &\in \boldsymbol h^{\mathsf T}P_{j+1}(Y) &&(j=0,1).
 \end{aligned}
\]
In particular the weighted primitive of the \(\boldsymbol\beta\)-part of \(\boldsymbol z^{\mathsf T}\) is \(\boldsymbol\beta^{\mathsf T}Y(Y-\rho I)^2/4\), and its remaining advanced row is \(\boldsymbol h^{\mathsf T}\) times a polynomial of degree at most two. The read at \(\rho\) makes that polynomial vanish there. Its other two reads, at \(\tau,\upsilon\), determine the remaining affine factor. Explicitly the genuine equation is
\[
 \begin{aligned}
 \boldsymbol z^{\mathsf T}A
   &=[\,\boldsymbol\beta^{\mathsf T}Y(Y-\rho I)/4+
                      \boldsymbol h^{\mathsf T}Q_{\mathrm r}(Y)\,](Y-\rho I),\\
 4\tau(\rho-2\upsilon)Q_{\mathrm r}(y)
   &\coloneqq\tau\rho\upsilon+
                [(\tau-\rho)(\rho-2\upsilon)-\rho\upsilon]y .
 \end{aligned}
\]
The denominator is genuinely nonzero. At physical14, \(y_{14}=1-c_{14}\ne\rho\) by the active multiplicity cap. Thus
\[
                        a_{14}y_{14}(y_{14}-\rho)/4+
                                        Q_{\mathrm r}(y_{14})=0.
\]
In particular \(y_{14}=0\) would force \(Q_{\mathrm r}(0)=0\), hence \(\upsilon=0\) since \(\rho\ne0\). This would make physical14 and 17 another new double besides the literal 15/16 match. In the nonzero-affine branch a second new double is impossible. In the [zero-affine branch](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md), exactly two new full pairs exist and one must include physical13 by the literal match theorem. A full 14/17 pair would leave 13 singleton. Both cases contradict \(y_{14}=0\).

## 2. A true grade-five reverse calculation at physical13

Keep the normalized forward heads \(V,W\) and the normalized coupling \(\eta\) of the literal match theorem, with \(\boldsymbol\sigma^{\mathsf T}\coloneqq\boldsymbol b^{\mathsf T}\operatorname{diag}(\boldsymbol W)\). This is a nonzero scalar renormalization of the original \(B\mathbf w\) row. In this chart \(L_5=\boldsymbol h^{\mathsf T}P_3(Y)\oplus\mathbb R\boldsymbol\sigma^{\mathsf T}\), because the \(B\mathbf w\) complementary coefficient is genuinely nonzero. For a reflected clock \(y\), use the forward marker value
\[
                    \widehat P(y)\coloneqq P((1-y)/t),
\]
and write \(\mathcal R_i,\mathcal S_i\) for the forward square coefficients in the normalized coordinates. The couplings in these same units give
\[
       \frac{\sigma_i}{h_i}=\frac{V_i-\mathcal R_i}{\eta},\qquad
       a_i=\frac{y_i(V_i-\mathcal S_i)}{\eta\,\widehat P(y_i)}
                               \quad\text{when }\widehat P(y_i)\ne0 .
\]
The second formula uses the true \(W=P-mV\) and \(b_iV_i=h_iq_i/\eta\). At every actual double \(\widehat P(y_i)\ne0\) by the true grade-eight normalization result, so both divisions are earned there.

Advancing the degree-three \(\boldsymbol\beta\) scalar part of the preceding row incurs one further weighted cost, placing its residual in \(L_5\). Advancing the degree-two \(\boldsymbol h\)-part also belongs to \(L_5\) since that part is in \(L_4\). Thus
\[
 \begin{aligned}
 P_4(y)&\coloneqq y^4/20-\rho y^3/8+\rho^2y^2/12,\\
 \boldsymbol z^{\mathsf T}A^2
     &=\boldsymbol\beta^{\mathsf T}P_4(Y)
                 +\boldsymbol h^{\mathsf T}g_3(Y)
                 +\kappa\boldsymbol\sigma^{\mathsf T},\qquad \deg g_3\le3 .
 \end{aligned}
\]
The scalar expression is the weighted primitive of \(y(y-\rho)^2/4\) for the original density \(y\,dy\). Strictness makes this row vanish at physical13 through 19 since its input already vanishes at 14 through 19.

At the true matched pair, subtract the two equations after dividing each by its nonzero \(h_i\). Their heads differ and their common \(\widehat P(\rho)\) is nonzero, so
\[
           \kappa=-\rho P_4(\rho)/\widehat P(\rho)\ne0,
                 \qquad P_4(\rho)=\rho^4/120 .
\]
No additional branch with \(P_4(\rho)=0\) exists over the real field in this chart: \(\rho\ne0\) by the paid match. The true four clocks \(\tau,\upsilon,\rho,y_{14}\) are distinct. Equality of \(y_{14}\) with \(\tau\) or \(\upsilon\) would use a second new double without 13, excluded in both affine cases as in §1. Therefore their four actual reads determine \(g_3\) uniquely, and physical13 must satisfy the resulting same grade-five row equation. If \(\ell\ne0\), this is a necessary single-row test, not an additional claim of a new repeat.

## 3. Orient the two new doubles in the zero-affine branch

If \(\ell=0\), physical13 is at the other new double, whose second member is one of 14, 17 or 18. At that common reflected clock \(y\), both actual heads are different and both rows for \(\boldsymbol z^{\mathsf T}A^2\) vanish. Subtracting as at \(\rho\) gives
\[
                    \widehat P(\rho)\,y P_4(y)
                         -\rho P_4(\rho)\widehat P(y)=0 .
\]
This is a polynomial of degree at most five in \(y\), with the known root \(\rho\). It is nonzero at \(y=0\): the factor \(P_4(\rho)=\rho^4/120\) is nonzero and \(\widehat P(0)=P(1/t)\ne0\) from \(D_5(1)=1\). The other double differs from \(\rho\), so after the known division the degree cap is four and a unit is excluded. The conclusion concerns the two true clocks, not their reductions at a place.

Since \(\widehat P(y)\) is a fixed nonzero multiple of \(D_5(1-y)\), and \(D_5(1-y)=-D_5(y)\), the test is equivalently
\[
                  D_5(\rho)y^3(6y^2-15\rho y+10\rho^2)
                             =\rho^5D_5(y).
\]
Both reflected clocks are nonzero and avoid the zeros of \(D_5\). With \(s=y/\rho\) and \(C_2(s)=6s^2-15s+10\), if **both** orientations held then \(C_2(s)C_2(1/s)=1\). But the exact difference is \(60(s-1)^4/s^2\), nonzero for these distinct clocks. Thus at most one orientation is possible.

The two new doubles are determined as an unordered quadratic over the original first-eight coefficient field: factor the known root 2 out of the zero-affine cubic, then apply the affine reflection \(1-tX\). If their reflected sum and product are \(\Sigma,\Pi\), evaluate the last polynomial test at \((\rho,\Sigma-\rho)\) and take its remainder modulo \(\rho^2-\Sigma\rho+\Pi\). For an actual tableau this remainder vanishes at its matched root and not at the other root, by orientation uniqueness. It is thus genuinely affine with a nonzero leader, so its unique rational root lies in the preceding coefficient field. No quadratic root was selected by an assumed ordering, and satisfaction of this one equation is not sufficient for a tableau.

The replay checks the affine first reverse fit, the weighted primitive, the exact divided degree and the orientation identity. It does not infer any of the genuine clock equalities from numerical residues.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
