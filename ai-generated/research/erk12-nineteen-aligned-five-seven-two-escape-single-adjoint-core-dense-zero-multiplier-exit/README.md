# The dense localized cubic cannot have zero terminal multiplier

**Theorem.** In the real strict nineteen-stage aligned full-spread \((f_5,f_6)=(5,7)\), two-escape single-clock core, take the dense \(\alpha=0,\delta=0\) chart of the [raw cubic census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-localized-census/README.md). The actual terminal marker
\[
                    XD_5(c)-e_{19}=a_0d+vM_3(c)+wN_1(c)
\]
cannot have \(N_1=0\). This excludes the entire zero-multiplier dense chart for \(\beta=0\) and \(\beta\ne0\), including both allowed quadratic images. This is a scoped characteristic-zero contradiction, not a native Lean certificate or a global stage increase. Real ERK12 remains **19–20**.

## 1. Two actual Cauchy functions

Use the dense raw census: the genuine row flag is
\(W=\mathbb Rh\oplus gP_2(c)\oplus\mathbb R(Bw)^{\mathsf T}\), and the actual cubic square is uniform, \(v^2=vR_3(c)\), \(\deg R_3\le3\). Thus the seven \((g\odot v)\)-labels can be counted exactly as follows. When \(\beta=0\), its support consists of the seven distinct singleton raw cubic sites, with nonzero \(g_i v_i\) on all of them. When \(\beta\ne0\), the raw cubic support off the \(h\)-clock has six distinct singleton labels with nonzero \(g_i v_i\). The only possible extra label of this product is the \(h\)-clock. Its moments through degree five vanish by genuine grades \(3+3+5\le11\); hence six distinct nonzero pools are impossible and the additional \(h\)-clock pool must be nonzero. In either case take their monic seven-label hull \(H_7\). The exact Cauchy function of \(g\odot v\) is \(\Gamma/H_7\), with \(\Gamma\ne0\), by those six zero moments.

The grade-six row \(g\odot v\) annihilates \(E_5\) and vanishes at literal19. This seven-dimensional pure subspace is \(W+WC\): both spaces have dimension seven since that terminal axis has genuine scalar model \(F(X)=XD_5(X)\) of degree six and is not in \(E_5\). On the at least six raw cubic labels the \(h\)- and \(Bw\)-profiles vanish and \(g\) is nonzero; hence interpolation of its \(gP_3\)-component identifies it with the actual uniform cubic:
\[
                g\odot v=gR_3(c)+\eta h+(Bw)^{\mathsf T}L_1(c),
                         \qquad \deg L_1\le1.                     \tag{1}
\]
No ordinate has been recovered from a clock without a genuine raw read.

Suppose \(N_1=0\). Every nonliteral clean site has \(F(c)=0\) by the true marker. Pure \(w\) is zero at literal19. Any nonclean site with nonzero ordinary weight belongs to the \(h\)-support, by the localized ordinary images \(Bd=\lambda h,\ Bv=\beta h\). When that support is nonclean all its ordinary weights are proportional to its \(h\)-reads: the dirty quadratic amplitude is uniform if \(\lambda\ne0\), and the cubic amplitude is uniform and nonzero if \(\beta\ne0\). Its entire contribution to the \(Bw\)-pool vanishes by \(hw=0\) at that single clock. If both ordinary images vanish, all nonclean sites are raw and contribute nothing. Thus the ordinary \(Bw\) pools have support inside the six fixed roots of \(F\), and their seven zero moments (through degree six) make them all zero. This does not assert that the actual row \(Bw\) vanishes.

Let \(\mathcal G\) be the actual scalar Cauchy function of \(g\). The \(h\)-pool vanishes, and the last term of (1) has zero pools. Multiplication by \(R_3\) commutes with the Cauchy transform of \(g\) here because its initial moments through degree eight vanish. Therefore
\[
                     \mathcal G(X)=\frac{\Gamma}{H_7(X)R_3(X)}.
\]
Its decay \(O(X^{-10})\) forces \(\deg R_3=3\). Since a scalar Cauchy transform has only simple real poles, the three roots of \(R_3\) are distinct real labels outside \(H_7\). They can only be nonterminal clean labels: every \(v\)-active label belongs to \(H_7\), and \(g\odot d=0\), \(g_{19}=0\). Consequently under \(N_1=0\) the cubic \(R_3\) is, up to nonzero scale, a product of three distinct factors of the fixed \(F\).

## 2. The original forward half clock excludes all such cubics

The original [genuine first-five reserve](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md), §2, transferred by the [single-clock structure](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md), has \(d_5=0\), \(p=c_4=c_5=2c_3\ne0\), and \(v_4=-4v_3\ne0\). Uniformity and the unequal pair give \(v_5=0\). Thus stage5 is clean and its actual zero-multiplier marker gives \(F(p)=0\). The same clock at stage4 gives \(R_3(p)=v_4\ne0\), and the earlier actual cubic read gives
\[
                              R_3(p)+4R_3(p/2)=0.
\]
This is a **forward** half relation, not an invocation of the previous reverse ratio. Normalize \(R_3\) to monic. At a place above 491 all six roots of \(F\) remain integral and split into the distinct simple residues \(0,45,232,246,260,447\). The nonzero fixed node \(p\) has one of the five nonzero residues, and the three chosen roots of \(R_3\) are distinct from it. The replay checks that every one of those \(5\binom53=50\) forward-half values is nonzero in residue. Thus the actual real equality is impossible. This completes the dense zero-multiplier exclusion.

## Replay

The standard-library checker verifies the complete simple split and every forward-half test.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
