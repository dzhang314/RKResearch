# A clock-local terminal annihilator can remove an actual stage

**Reusable theorem.** Take a real ordinary lower triangular order-fourteen tableau with nonzero last weight \(b_s\) and last clock \(a\). Let \(\eta_s\ne0\) for a covector \(\eta\) supported only on the numerical clock \(a\), and assume all original rooted stage profiles through grade six agree on its physical support. Grade is one less than tree order.
* If \(\eta\in\operatorname{Ann}E_{12}\), the last stage can be removed with an order-preserving rank-one correction.
* If \(\eta\in\operatorname{Ann}E_{11}\), the same is true if an explicit weighted suffix condition below holds.
Both statements allow arbitrary earlier rows at the same clock, arbitrary signed weights, and arbitrary positions of the support. At width 20 these are complete exclusions by the unrestricted real width-19 proof. Mere annihilation of \(E_{11}\) without the suffix condition does not imply this conclusion.

In particular, for either cutoff, the profile-equality hypothesis is automatic if \(\eta\) is supported at just two rows. Its total sum must be zero, so it directly compares their true stage values through the assumed cutoff. This is a stronger physical transfer than folding only a trailing equal-profile block.

## 1. Shift weights and obtain a causal correction functional

Normalize \(D_1=A^{\mathsf T}\mathbf b-(I-C)\mathbf b=0\) by the [legal last-row correction](../dirk14-width-twenty-terminal-profile-block-fold/README.md#1-the-true-terminal-block-has-a-distinguished-left-eigenrow). It preserves all genuine rooted data through grade thirteen, so preserves all the hypotheses. Set
\[
       \lambda=b_s/\eta_s,\qquad
       \widehat{\mathbf b}=\mathbf b-\lambda\eta,\qquad
       r=A^{\mathsf T}\eta-(1-a)\eta .
\]
The last weight of \(\widehat{\mathbf b}\) is zero, and \(r_s=0\) because the normalized last diagonal is \(1-a\) by the actual \(D_1\) equation. The last row is not retained. Write \(A_0,C_0,\mathbf b_0\) for the earlier tableau submatrix, clock matrix, and restriction of \(\widehat{\mathbf b}\), and also \(r\) for the retained covector. Since the \(\eta\)-support lies entirely at clock \(a\), the true residual is
\[
                       A_0^{\mathsf T}\mathbf b_0-(I-C_0)\mathbf b_0=-\lambda r .
\]
If \(\eta\) kills \(E_{12}\), \(r\) kills earlier true \(E_{11}\) by unary advancement. If \(\eta\) only kills \(E_{11}\), it kills earlier \(E_{10}\). In either case the constant vector is killed. These statements use the original stage vectors before the terminal row, unchanged by truncation.

If \(r\ne0\), let \(t\) be its rightmost nonzero column. Select \(\mathbf v\) supported in the earlier suffix at indices at least \(t\), and require
\[
                \mathbf b_0^{\mathsf T}\mathbf v=\lambda .
\]
In the \(E_{12}\) case such a row with nonzero \(\mathbf b_0\)-weight necessarily exists: the displayed true residual cannot have a nonzero column after the last ordinary live row of a lower triangular array. In the \(E_{11}\) case also require \(\mathbf b_0^{\mathsf T} C_0\mathbf v=a\lambda\). This is possible if the earlier suffix contains a nonzero new weight at clock \(a\) or two distinct nonzero-weight clocks, and is the stated suffix condition. Use \(A_0'=A_0+\mathbf v r^{\mathsf T}\). It is lower triangular and has exactly the old retained clocks. Its true \(D_1'=0\), and in the second case \(\mathbf b_0^{\mathsf T}A_0'\mathbf v=(1-a)\lambda\). If \(r=0\), no correction is needed in either case.

## 2. The last high elementary weights

For any original rooted vector \(v\), the output lost by changing to the retained weights before correction is \(\lambda \eta^{\mathsf T}v\). On a product of grade at most thirteen, if both positive factors have grade at most the annihilated cutoff, one factor has grade at most six and is constant on the \(\eta\)-support. Hence that lost output is zero. At a unary extension,
\[
              \eta^{\mathsf T} A v
                   =r^{\mathsf T}v_{\rm earlier}+(1-a)\eta^{\mathsf T}v .
\]

In the \(E_{12}\) case all earlier stage values are unchanged by the rank-one correction through grade twelve. At grade thirteen a product has all positive factors of grade at most twelve, with no lost output or correction. A unary extension uses a grade-twelve input and adds exactly \(\mathbf b_0^{\mathsf T}\mathbf v\,r^{\mathsf T}v=\lambda r^{\mathsf T}v\) to the earlier output, matching the lost output by the last identity.

In the \(E_{11}\) case the same argument gives no earlier change through grade eleven, and at grade twelve the vector correction is precisely \(\mathbf v\eta^{\mathsf T}v_t\) for the original rooted vector \(v_t\). At grade thirteen a product with a grade-twelve factor has just one further positive grade, hence multiplies that factor by \(c\). The new weighted correction is \(a\lambda\eta^{\mathsf T}v_t\), matching the old lost output on the common clock \(a\). For a unary extension of a grade-twelve input the new \(D_1'=0\) gives the correction
\[
                   \lambda r^{\mathsf T}v_{\rm earlier}
                         +(1-a)\lambda\eta^{\mathsf T}v ,
\]
again exactly the old loss. All other products have no change at these grades. If \(r=0\), the same formulas show that there is no lost high output in either case.

Therefore the corrected earlier real tableau has the full original ordinary order conditions through fourteen. At original width 20 this contradicts the [unrestricted real width-19 exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

## Replay

Both exact modes check the rank-one adjoint and two-clock algebra and the grade budgets. The conditional true-order transfer is the mathematical argument above; it is not an assertion about an arbitrary numerical repeat or a new Lean-native theorem.
