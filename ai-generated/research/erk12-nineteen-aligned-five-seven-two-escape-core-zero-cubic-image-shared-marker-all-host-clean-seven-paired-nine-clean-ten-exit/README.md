# The four nonmidpoint hosts also forbid a clean tenth after a paired ninth

**Theorem.** In the actual real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), retain the nonzero affine terminal marker sharing an interior fixed abscissa \(\eta\). Suppose 7 and 9 are clean and physical 8 is raw at the nonzero, full-rank paired clock \(X_8=X_9\). Then 10 is not clean, for **every** interior host \(\eta\). The new calculation handles the four nonmidpoint hosts together; the [midpoint packet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-midpoint-clean-seven-paired-nine-clean-ten-exit/README.md) handles \(\eta=1/2\). Together with the [clean-ninth rigidity](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-clean-nine-rigidity/README.md) and the [origin eighth exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-origin-eight-clean-nine-exit/README.md), this means **clean7 and clean9 force raw10** in the shared-affine six-quiet inventory. They do not exclude that raw tenth, or any raw ninth alternative. The unrestricted real ERK12 interval remains **19–20**. This is exact original-row arithmetic, not native Lean.

## 1. Original equations and the common quartic proof field

Use \(t=c_3\), \(S=X_6=X_7\), \(r=X_8=X_9\), \(z=X_{10}\), \(T(X)=3X^2-15X+20\) and \(P(Y)=D_5(Y)/(Y-\eta)\) from the midpoint proof. The [six-quiet core inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md) and the [reverse placement theorem](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#5-in-the-shared-marker-case-the-final-seven-physical-slots-are-clean) place the two clean host peers at physical 15 and 16. Every early clean site here, including the prospective tenth, is nonhost. Thus the two true reduced original-row equations for a clean tenth and the Cauchy equation are precisely \(Q_0=Q_1=H=0\) as in the midpoint proof. In particular \(H=0\) is fraction-free and does not require a unit Cauchy coefficient, while \(Q_0,Q_1\) use only the actual nonzero physical divisors listed there.

The normalized polynomial inputs for \(Q_i\), before taking the monic quotient by \((z-2)(z-S)(z-r)\), have the form
\[
                  a_i(S,r,z)P(2t)+b_i(S,r,z)P(tz).
\]
The replay rederives both coefficient pairs from the actual paid original-row system and independently verifies the exact identities \(T(S)\mid a_i\) and \(T(S)\mid b_i(S,r,2)\). These auxiliary identities do not set \(T(S)=0\) in any actual real tableau; they will identify all lifts of one algebraic projection factor.

Use the same \(K,R_1,A_i,B_i,J_i\) as in the midpoint proof: \(K=R_1=0\) are the clean7 and clean9 marker relations, \(A_1=\operatorname{Res}_z(Q_0,Q_1)\), \(A_2=\operatorname{Res}_z(Q_0,H)\), \(B_i=\operatorname{Res}_r(R_1,A_i)\), \(J_i=\operatorname{Res}_S(K,B_i)\). Every actual prefix yields all the corresponding projected zeros regardless of any nominal degree drop. The proof never assumes the converse for an actual finite clock.

The other four hosts are the roots of \(66\eta^4-132\eta^3+84\eta^2-18\eta+1\). The replay works once over their common characteristic-zero field, represented by
\[
        \alpha=33(2\eta-1),\qquad
        \alpha^4-990\alpha^2+179685=0 .
\]
The last polynomial is verified irreducible over \(\mathbb Q\); we use the same quotient identities for each of its four embeddings. Coefficients are reduced modulo this monic quartic throughout.

## 2. Exact norms and the degree-272 divisor

Define \(L=[S^3]K\), \(L_r=[r^3]R_1\), and
\[
      H_8=\operatorname{Res}_S(K,T),\qquad
      H_{16}=\operatorname{Res}_S(K,L_r)/L .
\]
Here \(L\) and \(P(2t)\) have degree four. In the unscaled formulas \([S^2]L_r=2L\), so the two leading coefficients vanish together at \(L=0\). The exact quotient by \(L\) is checked in the common field. The characteristic-zero degrees of \((L,P(2t),H_8,H_{16})\) are \((4,4,8,16)\).

The replay computes both exact norms \(J_i\), of degrees 633 and 502, using small resultant determinants and factored leading terms. To be explicit, for a cubic \(f\) with leading coefficient \(\ell\) and a polynomial \(g\) of degree \(m\), the Horner pseudoremainder \(g_{\rm red}\) is of degree \(d\le2\) and equals \(\ell^{m-2}g\) at the roots of \(f\). This follows inductively by multiplying each Horner step by \(\ell\) and replacing the cubic monomial by the genuinely lower three terms of \(f\). Thus
\[
       \operatorname{Res}(f,g_{\rm red})
         =\ell^{d+3(m-2)-m}\operatorname{Res}(f,g).
\]
The general cubic/quadratic determinant is evaluated in the quartic field. This keeps the middle and outer norm operations small: the exponent from the \(r\)-norm becomes a power of \(\operatorname{Res}_S(K,L_r)\) in the \(S\)-norm, and the exponent from the \(S\)-norm becomes a power of \(L\). Both are removed by exact univariate division in \(t\), with full polynomial product identities checked. Newton inversion of the reversed divisor is only an algorithm for exact polynomial division; it is not numerical inversion or interpolation. The resulting polynomials are the true \(J_i\), up to constant nonzero scalars introduced when clearing coefficient denominators.

Both exact \(J_i\) are divisible by
\[
                 D=L^{28}P(2t)^{12}H_8^6H_{16}^4 .
\]
Its degree is 272, and the two exact deflated polynomials have degrees 361 and 230. Their coefficients have denominators prime to 1697. At that prime the four host embeddings \(\eta=216,337,1361,1482\) are checked, with both full degrees retained and constant common gcd at each. Thus the deflated pair has no common root in characteristic zero at **any** of these embeddings: both leaders are units, so a putative common algebraic root would be integral and reduce to a common root. Consequently every actual \(t\) is a root of one of the four exact factors in \(D\).

The replay independently recomputes the ordinary nested resultants over the prime field and compares their normalized polys and all four artifact factors to the reductions of the exact common-field computations. It checks the latter factors have unit leaders, are simple before taking powers, and are pairwise coprime at all four host residues. Actual candidate scales therefore have integral \(t\) at any selected place above 1697. We may use any such place containing the finitely many algebraic clocks being reconstructed.

## 3. The real or finite original exclusions, with no residue-only drop

For the finite-\(S\) calculations use the auxiliary products \(L_rB_i\). Every actual prefix satisfying \(K=B_1=B_2=0\) also satisfies those products. These products can include an additional **exact** \(L_r=0\) witness but do not exclude any actual prefix. The four factor cases are:

* **\(P(2t)=0\).** This is impossible by the original nonzero clean5 advance and the shared marker calibration.
* **\(L=0\).** The actual \(K\) then has degree two in \(S\), since its quadratic leader remains a unit in the residue field. Thus an actual \(S\) would be integral. The specialized \(K,L_rB_1,L_rB_2\) have constant common gcd at each of the four such residue roots per host. No actual finite \(S\) is possible.
* **\(H_8=0\).** The exact \(K\) has nonzero cubic leading coefficient (the factor is coprime to \(L\)). By the definition of \(H_8\), every exact root \(t\) of it gives a finite common root \(\widehat S\) of \(K\) and \(T\), over an algebraic closure. This statement holds for every embedding, with no isolated choice of roots: the leading coefficient of \(K\) is nonzero, so its resultant is, up to a nonzero factor, the product of the values of \(T\) at its three finite roots. At such a root \(\widehat S\), \(P(t\widehat S)=0\). The four roots of \(P\) are simple and nonzero; choose \(r\) and \(z\) corresponding to two of the other three roots after scaling by \(t\). They differ from \(2\), because \(P(2t)\ne0\) on this factor, and from one another and \(\widehat S\). From the exact \(R_1\) formula, \(R_1(t,\widehat S,r)=0\): the first numerator term uses \(P(tr)=0\), the second uses \(T(\widehat S)=0\), and \(K=0\). In each normalized row polynomial the \(a_i\) term vanishes at \(T=0\); the \(b_iP(tz)\) term vanishes at \(z=2\) by the verified coefficient identity and at \(z=\widehat S,r\) by \(P(tz)=0\). The monic quotients therefore specialize to exact divisions there, and both vanish at the chosen fresh \(z\). Finally take the six clocks \(0,2t\) and the four roots of \(P\). Their reflected hull is divisible by \(\mathcal F_0\), so this same \(z\) satisfies \(H=0\) by the fraction-free Cauchy construction. This proves \(B_1=B_2=0\) at the **same exact finite** \(\widehat S\) for each such scale root; it is a formal witness to projection degeneracy, not a tableau. All common \(S\) values, including \(\widehat S\) and any actual candidate, are integral since \(K\) has unit cubic leader. Their characteristic-zero common gcd has degree at most one, because the good-place common gcd for \(K,L_rB_1,L_rB_2\) is linear at all eight residue roots per host. Hence an actual \(S\) would equal this \(\widehat S\). But \(T(\widehat S)=0\) is impossible for real \(S\), with discriminant \(-15\).
* **\(H_{16}=0\).** Again \(K\) has unit cubic leader. The exact equality \(\operatorname{Res}_S(K,L_r)=0\) yields a finite common \(\widehat S\) with \(L_r(\widehat S)=0\). This \(\widehat S\) satisfies both auxiliary products. At all sixteen residue roots per host the common gcd of \(K,L_rB_1,L_rB_2\) is linear; with the unit leading coefficient, the exact common gcd thus has degree at most one. An actual \(S\) must equal the same \(\widehat S\). The actual \(R_1(t,\widehat S,r)\) therefore has **exactly** zero cubic coefficient in characteristic zero, not just a vanishing residue. Its true quadratic leading coefficient is a unit in every tested field. Any actual \(r\) would be integral, but the two actual polynomial conditions \(A_1=A_2=0\), together with this quadratic \(R_1=0\), have constant residue gcd at all sixteen roots for each host. That excludes a common finite \(r\). No residue-only degree loss has been used to lower the actual equation.

These good-place gcd bounds use only one monic input of full true degree (\(K\) or \(R_1\)): every actual common root is integral from that input, and the degree of any common characteristic-zero factor cannot exceed the degree of the residue gcd. This statement includes the leading-coefficient cases because the known exact zero coefficients are removed before the full-degree comparison.

Together with the midpoint packet, the scoped clean10 exclusion now holds at all five fixed shared hosts. Neither the raw tenth nor the raw ninth has been replaced by a clean-status formula.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
