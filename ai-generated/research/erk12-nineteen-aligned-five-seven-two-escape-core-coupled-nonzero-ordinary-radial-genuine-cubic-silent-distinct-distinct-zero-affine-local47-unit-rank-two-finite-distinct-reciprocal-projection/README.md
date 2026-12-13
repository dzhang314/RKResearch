# Reciprocal finite-distinct projection with full moving degree

**Proposition.** On the [same paid finite-distinct unit-marker rank-two chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-polynomial-inverse-projection/README.md), the reciprocal reflected clocks give a necessary projection of bidegree at most \((100,84)\) in scale and reciprocal match. At every admissible reciprocal match the reverse equation has degree exactly four in its companion, with unit leading coefficient. The old and reciprocal projections have exactly the same vertical scale set over the algebraic closure, even at scales where the determinant polynomial drops degree or vanishes. This is written algebra only. It neither computes this projection nor asserts a new residue or real ERK12 exclusion. The unrestricted interval remains **19–20**.

## 1. Preserve the actual orientation without a degree-drop branch

Keep the paid regular real width-nineteen zero-affine \(F\) assumptions at \(47\), including the integral affine \(r\), unit \(t\), original rank/clock normalization, unit filled guard, unit primitive fixed marker, and nonzero canonical residue rank two. The two true relevant new clocks are integral and their reflected residues \(\rho,y\) are nonzero and distinct. The original reverse law is \(D(y)=W(s)D(\rho)\), \(s=y/\rho\), with \(D\) the fixed monic quintic and \(W(s)=6s^5-15s^4+10s^3\). The two \(D\)-values are units. The additional subchart here keeps the nonzero high inverse read \(B_4\); the change of variables itself does not need to invert it.

Set \(u=1/\rho,\ v=1/y\) in the residue field, and introduce
\[
 G(X)=X^5D(1/X),\qquad C(u,v)=6u^2-15uv+10v^2,\qquad G(0)=1.
\]
Thus \(s=u/v\), and \(u,v,v-u\) are actual units. Clearing the unit factors in the genuine reverse equation gives \(u^2G(v)=C(u,v)G(u)\), not the comparison with \(\rho,y\) interchanged. Since \(C-u^2=5(v-u)(2v-u)\), exact polynomial division by \(v-u\) gives the necessary equation
\[
 H(u,v)=u^2\,\frac{G(v)-G(u)}{v-u}-5(2v-u)G(u)=0.
\]
Its total degree in \(u,v\) is at most six. Its coefficient of \(v^4\) is exactly \(u^2 D(0)\); no higher power occurs. In particular \(H(u,\cdot)\) has degree four for every admissible \(u\), even at original ratios such as \(s=2\) where the old projection's reverse leader may drop. This does not divide by \(H\) or by a determinant evaluated at a physical root.

## 2. Give the exact polynomial line and determinant

For the old monic divided quintic \(\ell_z(Z)=(D(Z)-D(z))/(Z-z)\), write \(\Lambda(a;Z)=a^4\ell_{1-1/a}(Z)\). Each \(Z\)-coefficient is a polynomial in \(a\) of degree at most four; explicitly the coefficient of \(Z^j\) is
\[
             \sum_{k=j+1}^{5}D_k\,a^{4-k+j+1}(a-1)^{k-j-1}.
\]
The reciprocal polynomial representative is
\[
 \mathcal L'(u,v;Z)=\frac{C(u,v)\Lambda(u;Z)-uv\,\Lambda(v;Z)}{u-v}.
\]
The numerator vanishes identically at \(u=v\) because \(C(u,u)=u^2\); the division is polynomial. Its \(Z\)-coefficients have total \(u,v\)-degree at most five and \(v\)-degree at most four. Indeed the numerator has total degree at most six and \(v\)-degree at most five, and the divisor has degree one in either sense. With \(W(u/v)=u^3C(u,v)/v^5\), the old polynomial line \(L_{\rho,s}\) satisfies
\[
          \mathcal L'(u,v)=u v^4 L_{1/u,u/v}.
\]
The nonzero scalar \(uv^4\) preserves the original inverse line and all three homogeneous line equations. This relation is an identity in the localized polynomial ring, not only an observation on solutions of \(H=0\).

Use the [base-safe coefficient matrix](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-safe-deflation/README.md), with five reads \((L_0-D_1B_4,B_1,B_2,B_3,B_4)\) and columns of \(T\)-degrees at most \(7,7,11\). Define \(P'(T,u,v)=\det M_{\mathcal L'}(T)\). Its \(T\)-degree is at most 25, total \(u,v\)-degree at most 15, and \(v\)-degree at most 12. This is the same determinant applied to a scaled line, so
\[
           P'(T,u,v)=(u v^4)^3\,{\cal P}(T,1/u,u/v)
\]
where \(\mathcal P\) is the old deflated determinant. On actual candidate pairs the coefficient vector in the base-safe proof is nonzero, hence \(P'=0\); no base scale is dropped because its known zero-matrix \(r\) might differ from the physical \(r\).

## 3. Fixed padded resultant degree, with all specialized drops paid

Take the ordered Sylvester determinant \(S'(T,u)=\operatorname{Syl}^{(4,12)}_v(H,P')\), padded at the indicated degrees. It has twelve shifted \(H\)-rows and four shifted \(P'\)-rows. Each determinant product contains four \(P'\)-coefficients, so the \(T\)-degree is at most \(4\cdot25=100\). For the degree in \(u\), each coefficient of \(v^j\) in \(H\) has \(u\)-degree at most \(6-j\); the corresponding bound in \(P'\) is \(15-j\). In any nonzero Sylvester product the sum of the sixteen unshifted coefficient indices \(j\) is \(4\cdot12\). With ascending coefficients this follows from summing all column indices \(0,\ldots,15\) and subtracting the two shift sums \(0+\cdots+11\) and \(0+\cdots+3\). Therefore
\[
            \deg_u S'\le 12\cdot6+4\cdot15-4\cdot12=84 .
\]
The use of padded rows does not assume that \(P'\) actually has degree twelve. All omitted leaders are literal zeros. At fixed \(u\ne0\) the \(H\)-leader \(h=u^2D(0)\) is nonzero, and the same sign convention \(H\) first gives
\[
           S'(T,u)=h^{12}\det\big(\text{multiplication by }P'
                         \text{ on }\mathbb F_{47}(u)[T][v]/(H/h)\big).
\]
The quotient is always by a monic quartic in this expression. It is well defined for repeated roots and when \(P'\) specializes to any lower degree, a nonzero constant, or the zero polynomial. In particular a single common finite \(v\) makes the resultant vanish. At a nonvertical scale the equation has at most 84 geometric \(u\)-roots and at most four \(v\)-roots per nonzero \(u\); the original line, clock, and \(r\)-fibre tests are still necessary.

## 4. Exact vertical equivalence at each scale

Let \(K\) be any field extending \(\mathbb F_{47}\). Specialize \(T=\alpha\in K\), or use the same argument over the generic field \(\mathbb F_{47}(T)\). The old padded projection is \(\operatorname{Syl}^{(5,12)}_\rho({\cal R},{\cal P})\) with
\[
          {\cal R}=\frac{D(s\rho)-W(s)D(\rho)}{s-1}.
\]
Its first polynomial has full degree five over \(K(s)\), since its nonzero generic leader \(-5s^3(s-2)\) does not depend on \(T\). The new first polynomial similarly has full degree four over \(K(u)\). For a fixed \(T\), each resultant is identically zero in its remaining parameter exactly when its two polynomials have a common positive-degree factor over the respective fraction field. This statement includes the case \(P'=0\) or \({\cal P}=0\), using \(\gcd(H,0)=H\) or \(\gcd({\cal R},0)={\cal R}\). A specialized degree drop of the second polynomial only changes the unit leader power converting the actual-degree resultant into the padded one over the fraction field. It therefore cannot affect this criterion.

No horizontal factor can disappear or appear in passing between the two fraction-field tests:
1. The \(\rho\)-constant and \(\rho\)-linear coefficients of \({\cal R}\), after division by the nonzero constants \(D_0,D_1\), are \((1-W)/(s-1)\) and \((s-W)/(s-1)\), whose difference is exactly one. Thus \({\cal R}\) is primitive over \(K[s]\), so it has no pure \(s\)-factor; in particular no \(s\) or \(s-1\) factor. It has no \(\rho\)-factor either, since its \(\rho\)-constant coefficient is a nonzero polynomial.
2. The only possible content factor of \(H\) over \(K[u]\) is \(u\), by its leader. But \(H(0,v)=-10vG(0)\ne0\) as a polynomial. Moreover \(H(u,0)=u(6G(u)-1)\ne0\) and \(H(u,u)=u^2G'(u)-5uG(u)\ne0\) as polynomials, so neither \(v\) nor \(v-u\) divides it.
3. On inverting \(\rho s(s-1)\) and \(uv(u-v)\), respectively, the two polynomial rings are isomorphic by \(\rho=1/u,\ s=u/v\) and \(u=1/\rho,\ v=1/(s\rho)\). There \({\cal R}(1/u,u/v)=-H/(u^2v^4)\) and \(\mathcal P(T,1/u,u/v)=P'/(u^3v^{12})\). These factors are units. By the first two checks and Gauss's lemma, common positive-degree factors from either fraction-field test are precisely common nonunit factors in these isomorphic localized polynomial rings. No \(B_4\), marker value, or specialized determinant is inverted in this equivalence.

It follows that the old and new vertical \(T\)-sets agree identically, even over residue extensions and at scales with degree changes. Nonidentity of the old resultant thus proves nonidentity of the new one without a second global witness. A single old ratio probe gives only an upper bound on the common vertical set. If such a probe leaves a **specified squarefree bounding polynomial** \(J(T)\) on the [admitted scale base](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts/README.md), exact classification would only require \(S'\) reduced in \((\mathbb F_{47}[T]/J)[u]\). There every coefficient can be tested with a gcd against \(J\), and the monic \(v\)-division in the norm uses only the Laurent unit \(u^2D(0)\), not a possibly zero-divisor \(T\)-coefficient. This observation is not a replay or permission to reconstruct the global bivariate projection. At any remaining vertical scale further original-equation filters are still needed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
