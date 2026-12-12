# Recover the zero-affine tail branch from the first eight physical middle stages

**Theorem.** In the regular real nineteen-stage, order-twelve, silent-literal-origin, distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) chart, the genuine grade-eight relation of the [late-double theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-late-double/README.md) has a nonzero coefficient of \(\Theta\) and can be uniquely normalized by it on the **whole** middle band. This does not assume that the first ten middle coordinates already find that relation. In its identically-zero affine-quotient branch, the original first-eight profile \((H,I)\) gives a four-by-three rank filter without adjoining either stage eleven or stage twelve. The physical hull then has exactly three distinct doubled clocks and exactly ten singleton clocks. This is a necessary reduction, not exclusion of the regular \(F\) intersection or a change to the unrestricted interval **19–20**. This is written characteristic-zero mathematics with exact replay, not native Lean.

## 1. Normalize the true grade-eight relation without assuming an early pivot

There is at least one genuine relation \(a_8(X)V+c_8(X)=0\) on all middle positions \(3,\ldots,18\), with \(\deg a_8\le5\), \(c_8=P q_3+\gamma\Theta\), and \(\deg q_3\le3\). Indeed the eleven terminal-zero band columns restrict to dimension at most ten because the independent literal-stage-two direction is in the restriction kernel; this is the dimension argument underlying the late-double proof before choosing its first-ten rank minor. For any such relation the same hull proof applies: \(a_8\ne0\) by the nine known earlier clock labels, and the square norm
\[
                    \mathcal D=a_8^2\mathcal U-a_8c_8\mathcal S-c_8^2
\]
is a nonzero scalar times the physical hull \(T_{16}\), by the genuine normalized Hankel determinant. Neither conclusion uses the method used to compute \(a_8,c_8\) from early rows.

Suppose \(\gamma=0\). At each of the five simple real fixed roots of \(P\), \(c_8=\mathcal U=0\). Therefore \(\mathcal D=0\), so there is a physical active fibre there. If \(a_8\ne0\) there, its head is zero. If \(a_8=0\) there, the norm vanishes at least doubly. The [physical multiplicity theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md#2-exact-common-denominator-from-the-physical-pole-budgets) then gives exactly two distinct heads at this fibre. Their true square, \(V(V-\mathcal S)=0\), again gives a zero head. The genuine ordinary coupling \(b_i v_i=h_i p(c_i)\) at that active zero head forces \(p\) to vanish. Applying this at all five fixed roots is impossible because \(p\) is a nonzero affine polynomial. Hence every nonzero genuine relation has \(\gamma\ne0\). The linear projection of the space of genuine relations to this scalar is injective, so the space has dimension one. Normalize by \(\gamma=1\). This is a claim about the entire middle restriction; if the first-ten fit has smaller rank, normalization alone does not identify the true global relation from those ten rows.

In the fixed coordinate \(Z=tX\), the polynomial \(\Theta(X)=T_0(Z)/t\) uses \(T_0(Z)=(Z-1)\Psi(Z)\). The replay checks
\[
 T_0(Z)\left(221760Z^4-443520Z^3+298872Z^2-77112Z+\frac{29778}{5}\right)
                     \equiv 1\pmod{D_5(Z)}
\]
over \(\mathbb Q\). Thus \(\Theta\) does not vanish at any fixed root of \(P\). In particular an actual double clock cannot be one of those roots: at a double the normalized \(c_8\) must vanish, but there \(c_8=\Theta\ne0\).

## 2. The zero-affine branch has three doubles and an early rank test

The exact affine quotient \(\ell\) of \(a_8H+c_8I\) by the nine distinct old labels is defined using this genuine relation even if its early rank is not yet known. If \(\ell=0\), \(\gcd(H,I)=1\) and their genuine degrees give \(a_8=Iu,\ c_8=-Hu\) with \(\deg u\le3\). The complete pair at 2 forces \(u(2)=0\). Substitution in the square norm yields, up to a nonzero scalar,
\[
       T_{16}=u^2\, (X-1)Q(X)\mathcal T(X)(X-X_{10})U(X).
\]
Here the product after \(u^2\) is exactly the original degree-ten cleared eleventh square: its six old singleton factors and its genuine quartic \(U\) are those of the [unordered projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/README.md#1-both-stages-satisfy-the-original-eleventh-quartic). Comparing degree sixteen gives \(\deg u=3\) exactly. No active multiplicity exceeds two and all members of the hull are actual real clocks. Therefore \(u\) has three distinct real roots, the degree-ten factor is squarefree and real-rooted, and their supports are disjoint. Repeated roots of that degree-ten factor outside \(u\) would be active doubles too, but every double forces \(a_8=c_8=0\), whose gcd is exactly \(u\) by \(\gcd(H,I)=1\). Thus repeated roots there are impossible. The only earlier double is 2; any other root of \(u\) is new relative to the first ten middle positions, whose eight singleton clocks are all in the degree-ten factor. The remaining six slots are exactly the two new double pairs and the other two roots of \(U\).

Reduction of \(c_8=-Hu=P q_3+\Theta\) modulo \(P\) gives \(Hu=-\Theta\bmod P\). The fixed inverse above forces \(H\) to be coprime to \(P\), and
\[
                              u=-H^{-1}\Theta\bmod P
\]
is the unique representative of degree less than five. Its degree-four coefficient must vanish, its degree must actually be three, and \(u(2)=0\). If the late chronological comparison used an earlier unit copy, \(u(1/t)=0\) is also necessary. These checks use only the genuine profile built from the eight old physical middle stages \(3,\ldots,10\), not the values of their two later root candidates.

For a denominator-free rank condition, use the fixed inverse polynomial \(J\) in §1. Set \(L=(Z-2t)H(Z/t)J(Z)\bmod D_5(Z)\). The existence of \(u=(X-2)u_2(X)\) with \(\deg u_2\le2\) forces a nonzero combination of \(L,ZL,Z^2L\) to be a constant modulo \(D_5\). Consequently the \(4\times3\) matrix of their coefficients of \(Z^1,\ldots,Z^4\) has rank at most two. Conversely if \(H\) is a unit modulo \(P\), this rank test is equivalent to the degree-four and root-at-2 constraints on the unique candidate \(u\): \(Z-2t\) and \(J\) are units there too, since \(D_5(2t)\ne0\) and \(J\) is the checked inverse of \(T_0\). Thus a nonzero kernel vector cannot map to zero and may be rescaled to produce the needed constant \(-1\). This does not by itself give a tableau, the degree-three guard or all the real clock constraints.

The replay verifies the fixed inverse exactly and evaluates all four minors on three previously valid first-eight residue prefixes. In particular every minor is nonzero at the good curve point \(23,t=22,r=6\), where the rational construction and its exact unit denominators specialize, so the gates are nonzero functions of the original parameter on \(F\). This is not a complete characteristic-zero intersection computation, and no disappearance of the zero-affine branch is inferred from a residue witness alone.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
