# Residue identities in the ten-distinct silent-clock rational chart

Work in the paired invisible fourth-grade ERK16 width-25 case of the [paired-axis theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-small-pair-axis/README.md), with ten physical silent \(\mathbf g\)-sites at ten distinct numerical labels and no quartic polynomial model for their values. This is a different chart from the nonuniform repeated ghost case. All true seed sites form three live pairs; their ordinary pools cancel. The physical census \(6+10+9=25\) gives exactly nine distinct live nonseed sites including the literal origin and terminal, with the fixed Lobatto rule. The genuine \(F_8\) is \(W+\mathbb R\mathbf f_t\), with \(W=V+\mathbf g\,\mathbb R[X]_{\le4}(\mathbf c)\) and \(V\) the pure indicator span of the three actual forward seed fibres. The terminal pure cardinal has scalar model
\[
                       D(X)\coloneqq X L'_8(X)/72 .
\]
Its zero set is exactly the eight nonterminal live nonseed labels. This note gives two residue identities and excludes their zero ordinary-side scalar, not the entire rational chart.

Let \(G=\{i:g_i\ne0\}\), and \(\Lambda\) be the monic polynomial on its ten distinct numerical labels. The actual head \(\mathbf h\) has no zero read there by the paired-axis exclusion. The moments of \(h_i g_i\) vanish through degree seven and those of \(h_i g_i^2\) through degree three. Consequently unique polynomials \(M,P\) satisfy
\[
         h_i g_i=\frac{M(c_i)}{\Lambda'(c_i)},\qquad
         h_i g_i^2=\frac{P(c_i)}{\Lambda'(c_i)} \qquad(i\in G),
         \qquad \deg M\le1,\quad \deg P\le5 .
 \tag{1}
\]
For instance the indicated polynomial ranks give the full kernels by the Lagrange leading-coefficient identity. In particular \(M(c_i)\ne0,\ P(c_i)\ne0\) on \(G\), and the actual ghost values are \(g_i=P(c_i)/M(c_i)\). If \(M\) is affine nonconstant and divides \(P\), there is a polynomial model of degree at most four, already excluded. A constant \(M\) remains possible when \(\deg P=5\); in all remaining cases \(\gcd(M,P)=1\).

**Theorem.** There are nonzero constants \(K,\lambda\) with \(K=-\lambda\), and a polynomial \(S\) of degree at most four and scalar \(\kappa\ne0\), for which
\[
     P(X)\sum_{i=1}^{25}\frac{h_i}{X-c_i}
                    =\frac{M(X)^2}{\Lambda(X)}+\frac{K}{D(X)},\qquad
     D M^2+P S M+\kappa P^2=\lambda\Lambda .
 \tag{2}
\]
In particular \(h_iP(c_i)=K/D'(c_i)\ne0\) at every nonterminal live nonseed site. Here \(K\) is an actual signed scalar in the original tableau.

## 1. Earn the residue and exclude \(K=0\)

The moments of \(\mathbf h\odot P(\mathbf c)\) vanish through degree six by \(L_3=E_{11}^\perp\). The actual ghost contribution \(h_iP(c_i)=M(c_i)^2/\Lambda'(c_i)\) has the same zero moments, since it is \(M(c_i)\) times the first row of (1). The three seed-fibre contributions are zero label by label: \(\mathbf h\) kills the literal pure indicator columns in \(V\). The literal terminal contribution is zero because \(h_t=0\). Thus the remaining signed values \(h_iP(c_i)\) are supported on the eight distinct nonterminal live nonseed labels and have seven zero moments. They have exactly the form \(K/D'(c_i)\), with the constant \(K\) absorbing the leading coefficient of \(D\). Lagrange partial fractions give
\[
            \sum_i \frac{h_i P(c_i)}{X-c_i}
                          =\frac{M(X)^2}{\Lambda(X)}+\frac{K}{D(X)} .
\]
The difference between this left side and \(P(X)\sum_i h_i/(X-c_i)\) is a polynomial depending only on the moments of \(\mathbf h\) up to degree \(\deg P-1\), all zero. This proves the first identity in (2).

If \(K=0\), every root of \(P\) must be a **simple** root of \(D\). To see this, a root \(u\) of \(P\) is neither a zero of \(\Lambda\) by (1) nor a zero of \(M\) by coprimality, so the right-hand rational function \(M^2/\Lambda\) is finite and nonzero there. If \(u\) were not a nonterminal live nonseed label the head sum would have no pole there, since the seed pools cancel, the ghost labels are not roots of \(P\), and \(h_t=0\); the left side would then vanish. If \(u\) has multiplicity two or more, the left side vanishes even with a simple pole. Thus \(P\) is a constant or a factor on distinct fixed zero/interior labels of degree at most five. Constant \(P\) is also impossible by the stopped test below.

At the first physical nonseed live proper receiver with \(c_iP(c_i)\ne0\), use the actual column \(C(P(\mathbf c)-M(C)\mathbf g)\) and clear its physical \(V\)-entries by the literal \(Q\)-indicators. All \(G\) inputs vanish by (1), earlier live nonseed inputs vanish by choice, and the origin contributes zero. There are no extra silent slots. The pure corrections advance through grade seven and the genuine scalar forward primitive for \(XP\) has degree at most six and grade at most seven. Their reads vanish there by the actual weighted pure fit and its nonzero ordinary weight. Strictness thus gives \(\int_0^{c_i} X P(X)\,dX=0\). The independent prime-103 replay verifies all such finite stops on fixed factors of degree zero through five, including either presence or absence of zero among the factors and every complementary interior receiver. All are nonzero. This proves \(K\ne0\), and in particular every one of the eight nonterminal live nonseed values \(h_iP(c_i)\) is nonzero.

## 2. Match the terminal cardinal and get \(K=-\lambda\)

The actual column \(\mathbf g^{\odot2}\in F_8\) is not in \(W\): its fit there would give a degree-at-most-four polynomial model for \(\mathbf g\) on its nonzero support. Consequently \(F_8=W+\mathbb R\mathbf g^{\odot2}\). The literal terminal pure cardinal \(\mathbf f_t\notin W\) therefore gives, on the ten ghost clocks, the actual relation \(D(c_i)+g_i S(c_i)+\kappa g_i^2=0\) with degree of \(S\) at most four and \(\kappa\ne0\), absorbing signs in the coefficients. Multiply by \(M(c_i)^2\) and use (1). The polynomial \(D M^2+P S M+\kappa P^2\) has degree at most ten and vanishes at the ten numerical ghost labels, giving the second identity in (2), initially allowing \(\lambda=0\).

A constant \(P\) is impossible by the same forward stopped test for \(XP\) as in Section 1 (for a constant the integral is manifestly nonzero). Since \(K\ne0\), \(P\) has no zero at any zero of \(D\), and (1) shows it is coprime to \(\Lambda\) as well. The first identity in (2) therefore implies that \(P\) divides \(M^2D+K\Lambda\): at any root of \(P\) the head sum is analytic and the denominator \(D\Lambda\) is nonzero, so this includes the full multiplicity. Subtract the second identity; then \(P\mid(K+\lambda)\Lambda\). As \(P\) is nonconstant and coprime to \(\Lambda\), \(K+\lambda=0\), completing the claim.

These are necessary conditions and an exclusion of \(K=0\), not an exclusion of the ten-distinct rational chart with \(K\ne0\).
