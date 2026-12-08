# The complete living-quadratic exclusion for the multiclock aligned ERK12 two-escape chart

**Theorem.** Suppose a real strict nineteen-stage tableau has ordinary order twelve, actual alignment \(bA=b(I-C)\), true pure ranks \((f_5,f_6)=(5,7)\), full sixth clock spread \(F_6=F_5+CF_5\), and the two-escape fifth-adjoint flag
\[
                     W=L_5=\operatorname{Ann}E_6,\qquad
                     \dim(W+WC)=7 .
\]
If the second adjoint \(h=2b(I-C)A-b(I-C)^2\) has more than one numerical active clock, then
\[
                            B d=0,\qquad
                 B=\operatorname{diag}(b),\quad
                 d=Ac-c^{\odot 2}/2.
\]
This excludes the entire multiclock nonzero-\(Bd\) chart without imposing signs, distinctness of all original clocks, or a fixed number of zero weights. The other nonzero second-adjoint product \(h\odot d\) is not yet discharged in the noncore case. The one-clock \(h\), other forward and reverse ranks, and nonaligned charts remain outside this result. **The unrestricted real ERK12 interval remains 19–20.** This is a written proof with characteristic-zero exact arithmetic, not a native Lean certificate.

The last remaining nonzero-\(Bd\) case is the quadratic fit in the all-living independent endpoint-marker chart. Its two genuine paired prefixes constrain the coefficient field to one of two irreducible finite algebraic fields. The original scalar quadrature then requires a three-column moment matrix to have deficient rank; an exact single good-place determinant excludes each of the two entire fields, not merely selected real roots.

## 1. The guarded original paired data

The [two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) gives \(\dim BF_5=4\) or 5 provided \(Bd\ne0\). The former was completely excluded by the [rank-four living quadratic argument](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md). The [all-living paired reduction](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md) excludes the dependent marker alternative at rank five, and the [linear fit exclusion](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-linear-fit-exclusion/README.md) excludes degree one. It suffices to exclude the rank-five independent-marker quadratic.

In this remaining case all nineteen original ordinary weights are individually nonzero. There are eleven distinct active \(h\)-clocks and eight quiet living stages, of which the literal origin and terminal have \(c=0,1\) and \(b_1=b_{19}=1/42\). The six nonendpoint quiet physical stages are at distinct clocks disjoint from \(Z(D_5)\). The dirty fit, after harmless nonzero scalar normalization, is a monic quadratic
\[
 P(X)=X^2-SX+R,\qquad
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
It is genuinely coprime to \(D_5\), and \(R\ne0,\ R'=1-S+R\ne0\). The fit in reflected coordinates has monic coefficients \(S'=2-S,R'\).

Denote the first and second quiet clocks in the forward paid scan by \(p,a\), and those in the reverse paid scan in reflected coordinates by \(q,b\) (the lowercase \(b\) in the succeeding scalar equations denotes this single reflected clock, not the ordinary weight row). The two ordered physical pairs occupy four distinct nonendpoint quiet stages. Their numerical physical clocks are precisely
\[
                              p,\ a,\ 1-q,\ 1-b .             \tag{1}
\]
All four are distinct and lie outside \(Z(D_5)\). They are not asserted to be in numerical increasing order. The exact first primitive and second-clock reductions of the [linear-fit packet, quadratic section](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-linear-fit-exclusion/README.md#4-in-the-quadratic-case-the-two-quiet-scores-determine-the-monic-fit) give
\[
 \begin{split}
 3p^2-4Sp+6R&=0,& a&=3R/S,\\
 3q^2-4S'q+6R'&=0,& b&=3R'/S'.
 \end{split}                                                 \tag{2}
\]
Here \(S,S',p,q\ne0\) are genuine guards, as are \(p\ne a,\ q\ne b\). In particular
\[
                    9R-2S^2\ne0,\qquad 9R'-2(S')^2\ne0 .
\]
If \(9R=2S^2\), the first equation of (2) would become \(3(p-2S/3)^2=0\), forcing \(p=2S/3=3R/S=a\), contrary to actual distinctness. The reverse case is identical.

The true two-sided accessory equations from the earlier paired proof are
\[
 \begin{split}
 p^5D_5(a)&=a^3(6a^2-15pa+10p^2)D_5(p),\\
 q^5D_5(b)&=b^3(6b^2-15qb+10q^2)D_5(q).
 \end{split}                                                 \tag{3}
\]
No existence of tableaux with just these necessary equations is assumed. Their origin is the paid initial four-cost comparison in both directions, not a full-order claim for the transposed tableau.

## 2. One symmetric coefficient field and one nonsymmetric coefficient field

Put \(G=3p^2-4Sp+6R\). Substitute the actual \(a=3R/S\) into the forward equation (3) and multiply by \(S^5\), an actual nonzero denominator. It yields the integer polynomial equation
\[
 \begin{split}
 M(p,S,R)={}&p^5 S^5 D_5(3R/S)\\
 &-(3R)^3\bigl[6(3R)^2-15p(3R)S+10p^2 S^2\bigr]D_5(p)=0 .
 \end{split}                                                 \tag{4}
\]
The first term means its ordinary polynomial expansion, so no rational pole remains. Divide \(M\) by \(G\) as a polynomial in \(p\) over \(\mathbb Q[S,R]\) (leading coefficient of \(G\) is 3). The remainder is genuinely affine:
\[
                       M\bmod G=A(S,R)p+B(S,R).
\]
Here \(A,B\) are rational polynomials whose only possible coefficient denominators are powers of 3. The replay builds them directly by exact division, not a numerical root fit.

The exact resultant factors as
\[
          \operatorname{Res}_p(G,M\bmod G)
                     =6 R^5(9R-2S^2)F(S,R),                \tag{5}
\]
with an integer polynomial \(F\) of total degree 10, \(S\)-degree 8 and \(R\)-degree 9. The proof of this identity and the polynomial itself are constructively given by the short replay (we do not store a second hand-expanded copy of its large coefficients). All removed factors are nonzero at an actual solution, by §1. Consequently the two actual marker conditions imply
\[
                         F(S,R)=F(2-S,1-S+R)=0 .             \tag{6}
\]

If \(S=1\), its integer primitive univariate specialisation
\[
                              F_{\rm sym}(R)=\operatorname{prim}F(1,R)
\]
has degree nine. No additional division on \(R\) is required.

If \(S\ne1\), set \(T=S-1,\ U=R-T/2\), so reflection changes \(T\) to \(-T\) and fixes \(U\). Split the exact polynomial
\[
               F(1+T,U+T/2)
                 = E_0(T^2,U)+T O_0(T^2,U)
\]
into its even and odd parts. Equations (6) with \(T\ne0\) give \(E_0(T^2,U)=O_0(T^2,U)=0\). Clear the fixed rational coefficient denominators and primitive-normalize each part, denoting the resulting integer polynomials by \(E(X,U),O(X,U)\). This only removes nonzero rational constants. Their respective bidegrees in \(X,U\) are \((5,9),(4,8)\); the leading coefficients in \(U\) are the **constant** nonzero integers
\[
                   365820364800,\qquad670670668800 .
\]
Their exact resultant in \(U\), after removing integer content, is a nonzero polynomial \(H(X)\) of degree 44 and nonzero constant term. Thus the actual \(T\ne0\) satisfies
\[
                       F_{\rm asym}(T)=H(T^2)=0 ,
\]
where the latter integer primitive polynomial has degree 88. Any degree drops at a coefficient specialization are covered by this necessary resultant; the displayed constant leaders in \(U\) also give an explicit degree-preserving local route below.

Both univariate polynomials are **irreducible over \(\mathbb Q\)**, not just numerically root-isolated. The replay proves this without depending on a large rational factorization. At primes with nonzero leading coefficient, the squarefree reduction has the following complete irreducible factor degree multisets:
\[
\begin{array}{c|r|l}
 \text{polynomial}&\text{prime}&\text{factor degrees}\\\hline
 F_{\rm sym}&19&1,8\\
 &23&2,2,2,3\\\hline
 F_{\rm asym}&19&9,9,11,11,22,26\\
 &23&6,12,12,18,18,22\\
 &37&4,84
\end{array}
\]
Every finite irreducible factor returned by exact finite-field factorization is separately verified by the Frobenius/Rabin test: for its degree \(n\), \(X^{\ell^n}\equiv X\) modulo that factor, whereas for each prime divisor \(d\mid n\) the gcd with \(X^{\ell^{n/d}}-X\) is 1. The code verifies their exact product, squarefreeness, leading coefficient preservation, and the displayed multisets. A proper factor over \(\mathbb Q\) of a primitive integer polynomial would reduce to a subset of the irreducible factors with the same positive degree at every listed prime. The intersections of possible subset-sum degrees are \(\{0,9\}\) and \(\{0,88\}\), respectively. This proves both characteristic-zero irreducibilities by Gauss's lemma. In particular all actual roots within each branch are conjugate; no real root sign restriction is required.

## 3. The original quiet scalar rule makes an impossible moment matrix

The six nonendpoint quiet clocks have the exact signed quadrature of \(P\,dX\) from the [paired reduction, quiet rule](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md#2-the-exact-quiet-numerical-and-scalar-spaces):
\[
            \sum_{i\in S^\circ} b_i P(c_i) f(c_i)
                          =\sum_{\xi\in Z(D_5)} \bar b_\xi
                                              P(\xi) f(\xi)
                                \quad(f\in P_9).
\]
The right weights \(\bar b_\xi\) are those of the fixed, positive seven-node Lobatto rule after removing its two endpoint weights (each \(1/42\)); they are not inferred from a numerical fit. The fixed rule is exact through degree eleven.

By (1), the hull of the six quiet clocks has the exact factorization
\[
 \begin{split}
 J_6(X)&=H_4(X)M_2(X),\\
 H_4(X)&=(X-p)(X-a)(X-1+q)(X-1+b),
 \end{split}
\]
where \(M_2\) is the monic quadratic of the two other actual quiet stages. Its coefficients need not be algebraic for the following contradiction. Test the genuine quiet rule with \(f(X)=J_6(X)X^j\), \(j=0,1,2,3\), of degree at most nine. The left side is zero on all six actual labels. For every polynomial of degree at most eleven the fixed interior evaluation is the rational functional
\[
     \mathcal I(f)=\int_0^1 f(X)\,dX-\frac{f(0)+f(1)}{42},
\]
by its exact rule and fixed endpoints. Therefore the four true necessary equations are
\[
                   \mathcal I(P H_4 M_2 X^j)=0,\qquad
                                    0\le j\le3 .              \tag{7}
\]
The degree is at most \(2+4+2+3=11\), exactly inside the guard. In particular the \(4\times3\) matrix
\[
                \mathcal M_{ij}=\mathcal I(PH_4 X^{i+j}),
                            \quad0\le i\le3,\quad0\le j\le2
\]
has a nonzero kernel, given by the three coefficients of the monic \(M_2\). Its first \(3\times3\) determinant must vanish.

We prove this determinant is nonzero on the *entire* possible coefficient fields from §2. The only modular computations in this last step evaluate polynomials in algebraic coefficient fields at proved degree-preserving integral places, not arbitrary real unknowns.

## 4. Symmetric field: exact good place over 19

In the \(S=1\) case, \(R\) is a root of the irreducible degree-nine \(F_{\rm sym}\). Its leading coefficient is a unit at 19, and \(R=7\bmod19\) is a simple root of this reduction, both checked exactly. Thus there is a place above 19 of the algebraic coefficient field where the actual \(R\) reduces to 7: one may take the simple-root lift and use the irreducibility to embed the field of any actual root into that local algebraic closure. Equivalently choose such a root in the splitting field and pull the place back by a conjugating automorphism. Extend the place to include the actual \(p,q\), which are algebraic by their true quadratic equations (2).

At this place \(R\) is integral, and \(p,q\) are integral because their equations (2) have leading coefficient 3, a unit. Here \(S'=S=1,R'=R\). The rational marker remainder coefficients \(A,B\) reduce to \(13,18\bmod19\) in both directions (their coefficient denominators are prime units). Hence \(A\) is a unit, and the actual necessary remainder equation forces \(p=q=3\bmod19\). Both second clocks \(a,b\) reduce to 2 via the guarded \(3R/S\). No hypothetical second root of the primitive is discarded: every actual root in the marker equation has this residue at the chosen place.

The four physical clocks reduce to \(3,2,17,18\) and \(S=1,R=7\). The exact rational moments of \(\mathcal I\) have prime-unit denominators because all relevant monomial degrees are at most eleven and 42 is a 19-unit. The replay evaluates the four rows of the moment matrix in this residue field:
\[
       \mathcal M\bmod19=
       \begin{pmatrix}
         6&3&9\\3&9&12\\9&12&1\\12&1&2
       \end{pmatrix}.
\]
The first \(3\times3\) determinant is \(12\bmod19\), nonzero. Thus that determinant is nonzero in the actual characteristic-zero field and cannot vanish in (7). This contradiction covers every root of \(F_{\rm sym}\), not just a selected real root of a numerical equation.

## 5. Nonsymmetric field: exact good place over 41

If \(S\ne1\), the actual \(T=S-1\) is a root of the irreducible degree-88 polynomial \(F_{\rm asym}\). Its leading coefficient is a 41-unit, and \(T=3\bmod41\) is a simple root of its reduction. By the same irreducible-field embedding argument choose a place where the actual \(T\) has that residue, and extend it to the fields containing the actual \(U,p,q\). These are finite algebraic extensions: \(U\) solves the degree-nine polynomial \(E(T^2,U)=0\) with nonzero constant leading coefficient, and the two primitive equations are nonzero genuine quadratics.

The actual \(T\) is integral by the leading-unit normalization of \(F_{\rm asym}\). The actual \(U\) is then integral by the degree-nine equation \(E(T^2,U)=0\), whose leading coefficient \(365820364800\) is a 41-unit (the accompanying degree-eight leading coefficient is a 41-unit too). At \(T=3\bmod41\), the reductions of \(E(9,U)\) and \(O(9,U)\) have their true degrees nine and eight, and their exact monic gcd in \(\mathbb F_{41}[U]\) is
\[
                                  U-16 .
\]
Therefore the residue of any actual common root is \(U=16\bmod41\), even if the residue field of the extension is bigger than the prime field. There is no need to assume rational recovery of \(U\) over \(\mathbb Q(T)\), and no leading-term degeneration of \(U\) is omitted.

In particular \(S=1+T\) and \(R=U+T/2\) are integral and reduce to \(S=4,R=38\); the opposite \(S'=2-S,R'=1-S+R\) reduce to nonzero values. Hence \(a=3R/S,\ b=3R'/S'\) are integral and reduce to \(8,9\) respectively. The original \(p,q\) are integral by (2) as before. The forward and reflected marker remainder coefficients reduce respectively to \((35,4)\) and \((6,10)\), so both linear leaders are units and the actual roots have \(p=28,q=12\bmod41\). The four physical clocks (1) reduce to \(28,8,30,33\), distinct.

The actual rational moment coefficients are integral at this place, all denominator factors in degree-at-most-eleven monomial integrals and the endpoint 42 being units. Their exact evaluation gives
\[
       \mathcal M\bmod41=
       \begin{pmatrix}
          18&40&31\\40&31&31\\31&31&12\\31&12&11
       \end{pmatrix}.
\]
Its first \(3\times3\) determinant is \(26\bmod41\), nonzero, contradicting (7) in characteristic zero. All actual roots of the primitive/remainder systems and both reflections are covered by the two integral-place proofs. The unknown remaining quiet clocks were used only in the nonzero real kernel of (7); no arbitrary modular reduction of their values was attempted.

This excludes nonsymmetric coefficients as well as symmetric ones. Thus the last all-living quadratic case, all of rank five, and together with the preceding rank-four proof the entire multiclock nonzero-\(Bd\) branch are impossible.

## Reproducibility

The exact checker constructs the marker resultant, its centered even/odd elimination, and the degree-nine and degree-88 polynomials from the small original scalar formulas. It verifies the integer resultants and rational coefficient divisions, all finite irreducibility factor products and Frobenius tests, the two individual simple good places and the constant \(U\)-leaders, the actual remainder residues and all four moment minors. It completed in under one second in the research environment with SymPy 1.14.0 and python-flint 0.9.0; no heavy numeric search or stored giant intermediates are required.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u replay.expected.txt -
