# No third proper site on the exceptional two-amplitude branch

In the nine-row [endpoint-pilot chart](../dirk14-degree-nine-endpoint-seed-transfer/README.md), the original order-nine requirements admit **at most three distinct proper subsequent sites** if the subsequent sites are all measured, are pairwise distinct and avoid the two old clean sites. The third is attainable in the [positive twelve-row example](../dirk14-degree-nine-twelve-real-rows-all-ninth-traces/README.md). The cap uses two arguments: the full polynomial-residual geometry has [no fourth site](../dirk14-degree-nine-regular-geometry-complete-cap/README.md), and the only pair of amplitude equalities that could escape that geometry is incompatible with a **third** site. This closes the latter case. It is not a nonexistence result for arbitrary twenty-stage DIRK methods.

Keep the hypotheses of seed transfer, including the endpoint seed, off-seed Cauchy pole, rank and nonsingularity assumptions, and the specific eighth- and ninth-order Jacobi spaces of the disjoint construction. Normalize the two clean donor abscissae to \(0,1\) using the nonzero physical scale \(s\). The two named eighth-order profiles both vanish on that unit row.

## Why the scale must be one of the six Jacobi roots

If \(j(1)\ne0\), both profiles must have zero amplitude: their values on every measured site vanish. In the notation of the [first-site calculation](../dirk14-degree-nine-singular-first-site-decic/README.md), this makes the quadrature residual zero on all three \(p_u,W_5,W_6\), without any assumption on the ninth profiles. Write \(\mathcal I f(X)=\int_0^X f(t)\,dt\) and temporarily \(P=W_5\). Both \(P\) and \(XP+\mathcal I P\) belong to their span: the latter has degree six and annihilates endpoint evaluations, integral and old Cauchy contrast, as in the first-site calculation. Both therefore integrate exactly in the suffix. At a first proper site \(u\) this forces \(\mathcal I P(u)=0\) and a zero first diagonal, by the two equations for their primitives, since the non-anchor roots of \(\mathcal I P\) are simple. The former identity and the seed yield equation (7) of the first-site calculation:
\[
 (\mathcal I p_u)(u)=\frac{245u^4(u-1)^4}{14u^2-14u+3}\ne0.
\]
Its derivation used only \(F(P)=F(\mathcal I P)=0\), not \(j(1)=0\). The zero diagonal would make this also the residual of \(p_u\), which was zero. Thus \(j(1)=0\) even for one proper site. Since \(j(X)=XJ_6(1-sX)\), the scale is one of the six roots covered by the regular and first-site calculations; we have not assumed the eighth discrepancy is nonzero.

## A seventh-degree condition for the second site

If either equality \(K=\kappa F(j)\), \(g_3=\eta F(j)\) fails, the last two original ninth-profile equations force the full polynomial-residual condition. Suppose then that both hold. The first-site proof gives the first abscissa \(u\) as a root of its decic, and fixes the old contrast \(F\) and the first diagonal \(T_{11}=0\). Write \(U=p_u\), the normalized low polynomial of the donor (not indexed by abscissa \(u\)). Rescale \(P=W_5\) to the normalization in equation (5) there, and put
\[
 E(X)\coloneqq\mathcal I P(X),\qquad D(X)\coloneqq E(X)+(X-u)P(X),\qquad
 \eta=\frac{(\mathcal I U)(u)}{j(u)}.                                                       \tag{1}
\]
On the second row, at a proper site \(v\ne u\), the two exact integrands \(P,XP+E\) have primitives \(E,XE\). Subtract \(u\) times the first equation from the second and substitute back. This yields
\[
 T_{22}D(v)=(v-u)E(v),\qquad
 T_{21}=\frac{E(v)^2}{P(u)D(v)},\qquad T_{22}=\frac{(v-u)E(v)}{D(v)}.                   \tag{2}
\]
If \(D(v)=0\), the first identity forces \(E(v)=0\), and then \(P(v)=0\). The non-anchor roots of \(E\) are simple, precluding this possibility. Likewise \(P(u)\ne0\). Substitute (2) into the physical eighth-order condition \((\mathcal I U)(v)-T_{21}U(u)-T_{22}U(v)=\eta j(v)\). The polynomial to vanish is
\[
 G(X)\coloneqq D(X)[(\mathcal I U)(X)-\eta j(X)]-
 E(X)^2 U(u)/P(u)-(X-u)E(X)U(X).                                                         \tag{3}
\]
Its degree is at most thirteen. At each old site \(0,1\), \(E\) has a double zero, and both \(D,(\mathcal I U)-\eta j\) vanish. At \(u\), both these latter factors and \(E\) vanish as well. Thus \([X(X-1)(X-u)]^2\) divides (3) **in characteristic zero**. Its quotient is the promised septic. Only its non-anchor, non-first-site roots are relevant.

## A field certificate that covers every first and second site

The scale satisfies the irreducible sextic from the regular-geometry proof. The first-site decic over \(\mathbb Q(s)\) has an irreducible degree-ten reduction at \(p=577,s=549\). The septic over \(\mathbb Q(s,u)\) has an irreducible degree-seven reduction at \(p=541,s=391,u=116\). In each step the earlier defining equations have simple indicated roots modulo the prime, all evaluated denominators are units and the new polynomial retains its full degree. Hensel's lemma embeds the earlier number field in the corresponding \(p\)-adic field at those residues. The polynomial can be scaled to be monic integral there, so irreducible reduction proves irreducibility in characteristic zero. The replay checks irreducibility itself by Frobenius powering, not merely by a factorization report.

In particular every possible \((s,u,v)\) is a conjugate of a single algebraic triple. To prove that an element of this tower does not vanish one can evaluate it at a **different** simple reduction with all three coordinates in the prime field. This avoids numerical elimination on 28 first-site candidates.

## Three test polynomials for the third site

Put \(B(X)\coloneqq X(X-1)(X-u)(X-v)\). The value \(F(B)\ne0\) throughout the tower (see the nonzero reductions below). For \(k=1,2,3\), put
\[
 c_k\coloneqq F(BX^k)/F(B),\qquad p_k(X)\coloneqq B(X)(X^k-c_k).                       \tag{4}
\]
These are in the contrast kernel and vanish at both old sites. Their degrees are at most seven. By the first-site proof, the five named original test polynomials span every such polynomial, and every one has residual in \(V=\langle h,j,Xj\rangle\). No assumption of the full six-dimensional polynomial-residual condition is used. Each \(p_k\) vanishes at \(u,v\), so at \(1,u,v\) its residual is just its primitive. There is a unique \(m_k\in V\) interpolating those three primitive values, since \(h(1)j(u)j(v)(v-u)\ne0\); this too is verified throughout the tower. Writing
\[
 q_k(X)\coloneqq[(\mathcal I p_k)(X)-m_k(X)]/B(X)                                      \tag{5}
\]
gives polynomials of degree at most four: the numerator vanishes at all four sites including zero and has degree at most eight. At a third proper site \(w\ne u,v\), all earlier taps on \(p_k\) vanish. The single new diagonal \(\sigma\) would have to satisfy
\[
 q_k(w)=\sigma(w^k-c_k),\qquad k=1,2,3.                                                   \tag{6}
\]
In particular \(w\) is a common root of the two polynomials
\[
 q_1(X)(X^k-c_k)-q_k(X)(X-c_1),\qquad k=2,3.                                            \tag{7}
\]
One good reduction suffices to prove they are coprime in the number field. At \(p=541\) take \((s,u,v)=(391,352,414)\). The tests \(j(u),j(v),h(1),F(B)\) and the interpolation determinant are nonzero, and the two polynomials retain the maximal possible degrees six and seven. The \(13\times13\) Sylvester determinant is \(320\bmod541\), hence nonzero in the entire algebraic tower. The replay verifies two further simple reductions at different primes. There is no third site satisfying (6), even if \(j(w)=0\). Thus on three or more distinct proper sites the original conditions necessarily give the full polynomial-residual geometry, whether or not the simpler two-amplitude determinant is zero. The full geometry excludes a fourth.

This exact-arithmetic replay is not a Lean formalization. Repeated measured sites, interposed unmeasured stages, other seed or decoder patterns, and overlap/weight patterns without the same Jacobi requirement are not excluded.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
