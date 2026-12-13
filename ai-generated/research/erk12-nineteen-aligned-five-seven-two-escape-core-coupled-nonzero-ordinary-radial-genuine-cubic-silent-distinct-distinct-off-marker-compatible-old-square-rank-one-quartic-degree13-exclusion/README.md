# Remove the quartic and degree-thirteen scales from the old rank-one projection

**Proposition.** In the [paid separated off-marker compatible old-square rank-one chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-compatible-old-square-rank-one-cleared-scale-selector/README.md), the quartic \(L_t=1584t^4-1320t^3+360t^2-36t+1\) and the degree-thirteen scale factor in the [observed exact projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-compatible-old-square-rank-one-cleared-scale-selector/receipt.txt) are impossible. The remaining degree-nine and degree-forty-eight factors each have exactly one finite common \(r\) over their scale field. This is a source-only interpretation of the degree-134 padded resultant, not new arithmetic or an exclusion of those two remaining factors.

## Multiplicity and the padded determinant

Use the exact \(F_5,G_6,C,D,\mathcal T\) notation of the [projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-compatible-old-square-rank-one-cleared-scale-selector/README.md), with fixed \(r\)-degree padding \(5,6\). The archived primitive resultant differs from the corresponding determinant over \(\mathbb Q[t]\) by a nonzero rational scalar only. At a root \(a\) of an irreducible scale factor with exponent \(k\), work in \(\mathbb Q(a)[[t-a]]\). The order of the determinant is \(k\): the scale factor is separable, all other factors there are units, and the rational scalar is a unit. If the specialization of a matrix has corank \(d\), an invertible constant column change puts \(d\) columns in its specialization kernel. Those columns are divisible entrywise by \(t-a\), so \(d\le k\).

Here the Sylvester map has inputs \(\deg U<6,\ \deg V<5\) and output \(UF_5+VG_6\). On each admitted scale \(F_5\) retains degree five. If the two specialized nonzero polynomials have monic gcd \(J\) of degree \(d\), their kernel consists of
\[
                 (U,V)=(G_6/J,-F_5/J)\,B,\qquad \deg B<d .
\]
Indeed the condition from \(V\) is precisely \(\deg B<d\), and the condition from \(U\) follows as \(\deg G_6\le6\). This proves the corank assertion also when \(G_6\) has degree five at \(L_t\); it does not substitute a different Sylvester determinant after the degree drop.

## The degree-thirteen factor is the true zero-secant support

In the [earlier exact zero-secant computation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-secants-exit/README.md) the reduced numerators of \(d_s,c_s\) have \(r\)-resultant \(-32Q_t^2 F_{13}\), with \(F_{13}\) irreducible of degree thirteen. The reduced numerator of \(c_s\) is genuinely linear in \(r\), with leading coefficient of degree at most four in \(t\). At a root \(a\) of \(F_{13}\) its leader cannot vanish. Therefore even if the other polynomial loses a leader there, the old resultant zero forces the sole finite root of this linear polynomial to be a root of both (the linear-polynomial product formula with its nonzero leader).

The identities \(C=AQ_t r\,c_s\) and \(D=AQ_t f_r\,d_s\) hold as rational functions with polynomial left sides. The respective reduced numerators divide those polynomial left sides: their reduced denominators divide the indicated scaling multipliers in the polynomial UFD. Thus the formal above common root has \(C=D=0\) **by polynomial divisibility**, without specializing any old inverse. At this scale \(L_t,Q_t\ne0\) by their degrees, and \(C=2(L_t(2-r)-2Q_t)\) identifies the finite root \(r_0=2-2Q_t/L_t\). The formulas give \(F_5=G_6=0\) there since \(C=D=0\) makes \(B_c=0\). Consequently \(F_{13}\) divides the new projection; it must be its unique observed degree-thirteen factor, which has exponent one.

The actual specialized degrees are \(5,6\). Because the full common gcd then has degree at most one by the Sylvester corank bound, \(r_0\) is the only common root. An actual point must have \(C,D\ne0\) by the paid true nonzero secant leader and late product, so this scale field is excluded for **all** its real embeddings. The formal \(r_0\) was not treated as an actual late head.

## The quartic multiplicity is exhausted at the forbidden formal \(r=0\)

Let \(a\) be any root of the observed \(L_t\), which is simple. Since \(Q_t(a)\ne0\), \(x=L_t/Q_t\) is a uniformizer of \(\mathcal O=\mathbb Q(a)[[t-a]]\). Use the polynomial formulas with \(z=2-r\) and \(N=xz/2-1\); no physical denominator at \(r=0\) is inverted. In the following exact expansions \(O((r,x)^2)\) means the square of that ideal in the formal two-variable ring. From \(F_5(t,0)=-128L_t\) and the source formula,
\[
                 F_5=-64Q_t[(b_1+1)r+2x]+O((r,x)^2).
\]
For the linear \(r\)-coefficient at \(x=0\), use \(C=-4Q_t,\ D(0)=0,\ [r]D=2Q_t b_1,\ A_0(0)=16,\ M_h(0)=4\). Here \(b_1+1=4-40a\ne0\), since \(a\) has degree four. Hence \(F_5\) has a unique formal root \(r_*\in x\mathcal O\) with residue \(0\): recursive comparison of coefficients solves each new coefficient using this nonzero \(r\)-derivative.

The same formulas that give the exact \(tr\)-division yield
\[
 \begin{split}
 V_a&=3q_h-2h-2zN=-2(b_1+1)r-4x+O((r,x)^2),\\
 F_5+4M_hB_c&=-wr^2 C V_a,\qquad V_1=(w/t)V_a,\\
 G_6&=2B_cP_1(M_h+4Z_{0h})-rC g_h V_1+4r^2P_1(CW_1+2wD).
 \end{split}
\]
At \(r_*\) the first formula and \(F_5=0\) give \(V_a=O(x^2)\). Here \(M_h\) is a unit at the formal centre, with value \(4\), so \(B_c=O(x^4)\) and \(V_1=O(x^2)\). Also \(W_1=w(h-Z)\) and \(D\) vanish at the centre (\(h=Z=2,\ D=0\)), thus are \(O(x)\). The three terms of \(G_6(r_*)\) consequently have orders at least \(4,3,3\). In particular \(G_6(r_*)\in x^3\mathcal O\).

The evaluated \(r^5\)-leader of \(F_5\) is a unit on \(L_t\), by the observed specialized degrees \((5,5)\). After removing that scalar, monic division gives \(F_5/\operatorname{lc}(F_5)=(r-r_*)F_4\), with \(F_4\) monic and integral of degree four. The **padded** resultant, up to that unit leader to the sixth power, is \(G_6(r_*)\) times \(\operatorname{Res}_{(4,6)}(F_4,G_6)\). This follows from the product over roots in the fraction field and holds for the fixed padding before specialization. For monic \(F_4\) the latter factor is also the determinant of multiplication by the integral \(G_6\) on the free monic quotient, so it is integral even at the loss of a \(G_6\) leader. It is a unit: the observed total order is exactly three and the first factor already has order at least three. Its specialization therefore has no common root of \(F_4\) with \(G_6\), over any extension, irrespective of the degree drop. The only actual finite common root could be \(r=0\), forbidden by the original true harmonic constant term.

## Exact remaining scope

After these two exclusions, only the observed factors of degrees nine and forty-eight remain. Both have exponent one and specialized degrees \((5,6)\); the determinant zero and corank bound give one exact monic linear gcd in each scale field, not merely one projected \(r\)-slot. Original nonvanishing and the two strict real discriminants must still be checked at their actual real embeddings. No tableau or surviving embedding is asserted here. The unrestricted real ERK12 interval remains **19–20**.

    sha256sum --strict -c SHA256SUMS
    sha256sum --strict -c JOIN_INPUTS.sha256
