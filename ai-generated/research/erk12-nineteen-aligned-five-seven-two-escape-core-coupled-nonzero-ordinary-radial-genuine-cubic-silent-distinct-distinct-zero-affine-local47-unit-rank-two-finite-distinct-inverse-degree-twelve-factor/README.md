# The six-degree inverse factor and a guarded degree-twelve projection

**Result and scope.** On the paid nonvertical real regular width-nineteen zero-affine chart at \(47\), keep the original integral affine place, unit primitive marker, canonical nonzero residue rank two, finite distinct nonzero reflected new clocks, \(B_4\ne0\), and actual \(\Delta\ne0\). The same two genuine inverse cubics used in the canonical degree-18 pencil admit a universal second factorization. The factor associated with \(\beta=\psi=0\) has exact generic \(r\)-degree six and leaves a necessary \(r\)-polynomial of degree at most twelve on coefficient-paid scales. **Even true inverse lines on \(\beta=0\) satisfy the quotient equation.** This is a structural support cut, not a global nonidentity on every admitted scale, a completed large-block computation, or an unrestricted ERK12 improvement (**19–20**).

## 1. Padded binary identities, signs and literal top-column factors

Take the original inverse formulas for a monic line \(L=Z^4+bZ^3+pZ^2+jZ+k\). Put \(a=b-D_4,\ C=D_3+D_4a-p,\ \alpha=a^2+C,\ \beta=pa-j+D_2,\ \gamma=ja-k+D_1\), and
\[
 \psi=p(D_3-p)+D_4j-D_2b+k-D_1=p\alpha-b\beta-\gamma,\quad
 \chi=jC-D_0-aD_1-D_4\gamma .
\]
Use the literal [inverse and third equations](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-global-inverse-cubic-syzygy/README.md):
\(F_2=\beta^2+\alpha\psi,\ F_1=\gamma\beta+\alpha\chi,\quad
\beta F_1-\gamma F_2=\alpha J_3\).
In the universal polynomial ring of the eight intercepts/slopes of \(b,p,j,k\) in the affine pencil coordinate \(h\), write \(b_1,p_1\) for the respective slopes. Homogenize \(\alpha,\beta,\gamma,\psi,\chi\) to binary degree two and \(F_1,F_2,J_3\) to binary degree three. If \(\mu\) is the homogenizing variable, the literal fourth-degree identities are
\[
         \mu F_2=\beta^2+\alpha\psi,\quad \mu F_1=\gamma\beta+\alpha\chi ,
         \qquad\beta F_1-\gamma F_2=\alpha J_3
\]
(the last identity has degree five). The quadratic leaders in \(h\) of \(\alpha,\beta,\psi\) are \(b_1^2,b_1p_1,-p_1^2\). Below all resultants use the fixed binary degrees, including when specialized affine leaders vanish.

Set
\[
 A=\operatorname{Res}_{2,2}(\alpha,\beta)/b_1,\qquad
 E=\operatorname{Res}_{2,2}(\psi,\beta)/p_1,\qquad
 R_{23}=\operatorname{Res}_{3,3}(F_2,J_3),\quad
 R_{21}=\operatorname{Res}_{3,3}(F_2,F_1).
\]
Each quotient by a slope is literal: in the ascending Sylvester matrix only the two quadratic leaders can occupy the highest-power column, so divide that column **before** evaluating any slope. Equivalently, for quadratic \(f,g\), with \(c_{ij}=f_i g_j-g_i f_j\), the ordered determinant is
\(-\det\left(\begin{smallmatrix}c_{10}&c_{20}\\c_{20}&c_{21}\end{smallmatrix}\right)\); the appropriate last-column entries have the indicated slope factor. No slope asserted nonzero solely from an actual \(B_4\) value.

The standard multiplicativity and remainder identities of binary resultants hold as polynomial identities (first check on full-degree separated roots, then specialize). The chosen signs give \(\operatorname{Res}(\mu,\alpha)=b_1^2,\ \operatorname{Res}(\mu,\beta)=b_1p_1\), and swapping two quadratics introduces no sign. With \(\mu F_2\) as first polynomial and reducing at the quadratic roots,
\[
       \operatorname{Res}_{3,2}(F_2,\alpha)=A^2,\qquad
       \operatorname{Res}_{3,2}(F_2,\beta)=AE.
\]
Indeed in the first product the raw right hand side is \(\operatorname{Res}(\beta,\alpha)^2\), and in the second it is
\(\operatorname{Res}(\alpha,\beta)\operatorname{Res}(\psi,\beta)\); cancel the stated \(\mu\)-resultants in the universal domain. The degree-five syzygy then gives \(A^2R_{23}=AE R_{21}\), hence
\[
                            A R_{23}=E R_{21}.                \tag{1}
\]
None of these cancellations is a division by a specialized zero.

The two universal polynomials \(A,E\) are coprime. \(A\) does not involve either coefficient of \(k\). The leading coefficient in \(k_0\) of \(E\), at degree two, is \(p_1b_1^2\) by evaluating \(\psi\) at both \(\beta\)-roots and using \(\operatorname{lc}(\beta)^2\). Thus a common divisor, necessarily independent of \(k\), would divide \(p_1b_1^2\). But for \(p=0,\ b=D_4+h,\ j=D_2-1\) one has \(p_1=0,\ \beta=1,\ \alpha\) monic, so \(A=1\). To show \(b_1\nmid A\), take \(b=D_4+\eta h,\ p=h,\ j=D_2-1\). In the last-column-divided ascending Sylvester matrix, at \(\eta=0\) the last column is \((0,0,0,1)^{\mathsf T}\) and the remaining determinant is
\(\det\left(\begin{smallmatrix}D_3&-1&0\\0&D_3&-1\\1&0&0\end{smallmatrix}\right)=1\).
Thus over the universal ring there is one literal polynomial \(Q\) with
\[
                              R_{23}=E Q,\qquad R_{21}=A Q.    \tag{2}
\]

## 2. Why a true inverse line also satisfies the quotient at \(\beta=0\)

The following preservation is universal for an actual **finite** inverse line in the pencil, with its representative normalized by \(B_4=1\); it assumes no special scale, no nonzero evaluated \(E,A\) or slope, and no nonzero \(\beta\). Translate the actual \(h\) to zero. This is legitimate for \(Q\): the binary resultants and the slope divisors are translation invariant, so \(Q\) is too by the universal identity, including at specializations. The actual line has monic quadratic inverse \(q_0(Z)=Z^2-SZ+P_0\) with \(Lq_0=\kappa\ne0\bmod D\). In particular the actual \(\alpha\ne0\) by the original inverse-relation argument in the [genuine pencil proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-q2-vertical-inverse-pencil-selector/README.md#1-exact-inverse-quotient-and-two-degree-four-conditions).

In the fixed quintic algebra deform \(q_0\) to \(q_\epsilon(Z)=Z^2-(S+\epsilon)Z+P_0\), and normalize its inverse to monic quartic \(L_\epsilon\). Both inversion and leading-coefficient normalization are regular at \(\epsilon=0\): multiplication by the original \(q_0\) is a unit, and its inverse's leading coefficient is \(1/\kappa\ne0\). Thus \(L_0=L\). Its genuine inverse equation gives \(\beta_\epsilon=\alpha_\epsilon(S+\epsilon+D_4)\), nonzero over the rational-function field, even when the initial \(\beta=0\).

Keep this line at \(h=0\) and vary the four pencil slopes independently. Then \(R_{23}=0\) identically in the slopes, since \(h=0\) is still a true common inverse line. But \(E\) is not identically zero as a polynomial in these varying slopes: set \(b_1=p_1=1\); the quadratic \(\beta(h)\) is then monic with nonzero constant, regardless of \(k_1\). At any of its (possibly repeated) finite roots \(h_i\ne0\), \(\psi(h_i)\) has \(k_1\)-coefficient \(h_i\ne0\). A generic \(k_1\) therefore separates all the \(\psi,\beta\) roots. Equation (2) forces \(Q=0\) identically in the slopes over the rational-function field in \(\epsilon\). The coefficients are regular at zero, so specialize \(\epsilon=0\) and then the true slopes. This pays \(Q=0\) at the actual line, even when \(E=0\), instead of removing a possible β-zero genuine point. This is an algebraic deformation of line-coefficient data to certify a polynomial identity; it asserts no deformation or realization by physical tableaux.

## 3. Actual canonical reductions, T32 degree witness and exceptional scales

On the genuine \(\Delta\)-unit chart use the canonical signed identities \(\Delta m_i=bU_i+V_i\) and monic line normalization. Invoke the [verified ninth-pivot compensation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-unit-ninth-pivot-quotient-plan/README.md) \(b=b_0+\Delta h,\ m_i=c_i+U_i h\). Here \(b_1=\Delta,\ p_1=U_2\) in the compensated pencil. Write \(\widehat\alpha=\Delta\alpha,\ \widehat\beta=\Delta\beta,\ \widehat\psi=\Delta^2\psi\) in the uncompensated \(b\) representation. The first two have coefficient bidegree at most \((11,2)\) in \(T,r\); the last has at most \((22,4)\). Their \(b^2\) leaders are \(\Delta,U_2,-U_2^2\) respectively. The exact affine change of the quadratic resultant gives
\[
 \operatorname{Res}_b(\widehat\alpha,\widehat\beta)=\Delta A,\qquad
 \frac{\operatorname{Res}_b(\widehat\psi,\widehat\beta)}{U_2}=\Delta^2 E .
\]
For the second identity the left side denotes a literal last-column division, with replacement entry \(-U_2\widehat\beta_j-\widehat\psi_j\) for \(j=0,1\), not an evaluated inverse. Its bidegree bound is \((55,10)\) by the two quadratic rows of each type and the replaced column; the first raw resultant has bound \((44,8)\). Gauss with the proved primitive canonical \(\Delta\) yields exact polynomials \(A,E\) of bidegree at most **\((33,6)\)**. In contrast, the final division \(R_{23}/E\) is at this stage an identity in the exact **coefficient localization** paying \(d_2\) and the norm of \(U_0\) for the \(b_0(r)\) construction. No global Gauss-primitivity of \(E\) after canonical substitution is presumed.

On the [complete T32 receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-t32-delta-unit-literal-ninth-pivot-selector/receipt.txt), \(R_{23}\) has degree 18, no \(\Delta\) factor at that scale, and the compensation units are paid. The two rejected degree-three r-factors have genuine full \(F_2,J_3\) cubic degrees and triple gcd 1. Thus all of their \(r\)-roots have a finite common \(F_2,J_3\) zero and no common \(F_1\) zero there. The syzygy forces \(\beta=0\), and then \(\alpha\ne0\) since \(F_1=0\) would otherwise follow. Hence \(\psi=0,\gamma=p\alpha\) at each root. This implies \(E=0\) even if \(p_1=0\): in that case the padded \((2,2)\) matrix for \(\psi,\beta\) has independent finite-root and highest-coordinate (infinity) null vectors. Dividing only the last column can raise rank by at most one, so its determinant still vanishes. These six distinct geometric \(r\)-roots therefore divide \(E(32,r)\). That polynomial is not identically zero by (2), the paid coefficient normalization and \(R_{23}(32,r)\ne0\). Thus \(\deg_r E=6\) both at T32 and generically, and \(\deg_r Q\le12\) generically and across the coefficient-paid locus (higher coefficients vanish identically in the localization). The remaining archived degrees \(1+1+10\) at T32 give its degree-twelve necessary inverse support. The held small replay independently checks the exact signed factorizations and these two monic products, without re-solving any T32 fibres.

For the remaining large scale family, the preceding drop-support comparison guarantees \(R_{23}\ne0\) where its original \(d_2,U_0,U_2\) coefficient-norm hypotheses hold and away from its explicit \(T=9\) projected exception. On that part \(E(T,r)\) is nonzero by (2). At any newly evaluated scale one must still check the actual degrees/leading values to divide. A vanishing leading coefficient may lower the degree; normalize by the true leader on that component. At a coefficient-norm failure, identically-zero \(E\) or \(R_{23}\), or a genuinely identically-zero specialized \(Q\), this is not a finite root claim. Preserve that component OPEN or use a separately justified primary degree-18 route. In particular the exact degree-six witness at one scale does **not** prove nonidentity on all 1641 scales. A whole identically-zero inverse b-pencil at a fixed actual Δ-unit \(r\) still uses the previously proved invertible-plane obstruction, not a fabricated constant gcd.

## 4. Held coefficient check and larger-cost boundary

The sole replay is **only the already paid T32 coefficient comparison**. It authenticates the historical \(R_{23}\) and factor lines without computing its b-fibres again. It independently obtains the two quadratic Bezout quotients and signed \(R_{21}\) using the very small raw \(F_1,F_2\) formulas and exact \(\Delta^9\). It tests (1), both quotients when nonzero, and the degree-six/degree-twelve monic factor partition of the archived receipt. No factor search, original reverse rerun, new physical conclusion, or large block is enabled.

    sha256sum --strict -c SHA256SUMS
    sha256sum --strict -c JOIN_INPUTS.sha256
    timeout 9s python3 replay.py /path/to/ai-generated/research

Caps: 6 seconds wall, 4 CPU, 1 GiB address space, 12 KiB output, 512 KiB authenticated reads. Python 3.10+ and python-flint 0.9.0. Unit leading and exact multiplication-back always checked; an exceptional input or cap is not exclusion evidence.

A later useful first gate for the large scale quotient would produce the raw determinant, the small quadratic quotient and the six Bézout coefficient arrays only. Native short-\(r\) arrays use the same low-degree products; an alternative makes 37 fixed raw evaluations over the already paid scalar quotient and interpolates exact degrees (11 nodes also give the divided-column quadratic kernel; 13 give the raw Bézout entries). With shared raw \(F_2,J_3,\widehat\beta,\widehat\psi\) intermediates, a conservative budget is at most 200 scalar-quotient products per node and fewer than 1000 non-scalar products for the two short polynomial divisions/auxiliary powers; interpolation weights are prime-field scalars. A first projection-only experiment might be capped at 75 seconds wall/65 CPU and \(1\) GiB **pending a separate driver review**; these are budgets, not measured runtime or a guarantee. The degree-12 quotient may lower subsequent rank-two reverse width, but its coefficient-norm, E-leader, identically-zero, and rank-at-most-one strata would have to remain separate. No large projection or reverse census is authorized by this note.
