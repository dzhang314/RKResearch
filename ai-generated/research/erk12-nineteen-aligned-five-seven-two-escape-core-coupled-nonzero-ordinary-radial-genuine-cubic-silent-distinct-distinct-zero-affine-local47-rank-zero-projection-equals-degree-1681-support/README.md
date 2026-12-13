# Every remaining projected scale has a canonical rank-zero residue witness

**Theorem.** Let \(C_{\mathrm{still}}\) be the [degree-1681 monic squarefree scale projector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-scale-support-degree-1681-and-midpoint-target/README.md) for the shared paid real regular nineteen-stage zero-affine \(F\) chart at \(47\). In the algebraic closure of \(\mathbb F_{47}\), its root set equals the projection in \(T\) of the canonical affine residue locus \(\bar F=0,\ \bar M=0\) with the guard in §1. In particular, at every one of the 1681 scales there is **at least one** rank-zero coordinate \(r\); this is not a claim about every coordinate in the fibre, or about a true lift. The same receipt excludes two true double poles with a **nonzero** canonical residue matrix in the stated paid scope. No new arithmetic run, no physical rank-zero exclusion, and no unrestricted real ERK12 improvement (still **19–20**).

## 1. Guard and verified geometric counts

Use precisely the [bounded both-poles selector](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/README.md) and its independently observed [exact receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-nonzero-amplitude-support-selector/receipt.txt). Its syntactic guard is
\[
            g(T)=T(T-30)(T-37)(T^2+7T+38)\bar D_5(2T)\bar L_F(T),
               \qquad L_F=[r^{36}]F .
\]
It is a constraint on the polynomial computation, independently of its validity at actual places. The [shared scope and earlier closures](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-common-affine-scope-and-quadratic-target/README.md) and the prior filled-marker exclusions pay it for actual tableaux, but only the syntactic guard is used to prove equality of residue sets here. In particular the receipt checked degree \(36\) for the full specialized \(\bar F\) in every tested component.

The observed projection has degree 7119 before and 6844 after guard saturation. Its 72 distinct irreducible factors account for 1934 distinct geometric scales, verified by full factor multiply-back and separability. For each such scale \(T=\alpha\), the program takes the gcd
\[
                  J_\alpha=\gcd(\bar F_\alpha,b_{1,\alpha},b_{2,\alpha},b_{3,\alpha},b_{4,\alpha})
\]
of the **original** specialized polynomials, where \(b_j\) are the four first-column entries of the common primitive matrix. It then removes the entire multiplicity of the \(a=0\) part by \(\gcd(J_\alpha,a_\alpha^{36})\), with \(a=M_{1,1}\) in the fixed coefficient bases, and takes the squarefree part. The exact histogram, by original joint degree and saturated squarefree degree, is:

| \(\deg J_\alpha\) | Saturated squarefree degree | Distinct geometric scales |
|---:|---:|---:|
| 0 | 0 | 253 |
| 1 | 0 | 1654 |
| 2 | 0 | 6 |
| 3 | 0 | 12 |
| 5 | 0 | 1 |
| 14 | 0 | 4 |
| 32 | 0 | 4 |

These counts weight each irreducible \(T\)-factor once by its degree, not by its multiplicity or by the number of \(r\)-roots. The receipt's full coefficient-ledger SHA256 is e6ff8eae166e01ab95407724c742b88603d31ce5f6f9964984eeaee609b59d07. In particular 1681 tested scales have positive pre-saturation joint degree. At each choose any geometric root of \(J_\alpha\). It meets \(a=0\), because otherwise its factor would survive the checked saturation; it meets all \(b_j=0\) by the genuine gcd. The [five-entry recombination](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-capsule-adjugate-support/README.md) then gives \(\bar M=0\) at that root. Consequently these 1681 **distinct** scales belong to the true guarded affine rank-zero residue projection. We do not presume that the selector's intermediate, amplitude-saturated projection originally had to contain all rank-zero scales; only this certified lower count matters.

## 2. Inclusion using literal primitive scalars and the original resultants

Let \(G_i\) (\(i=0,1\)) be the first two primitive determinant polynomials in the original resultant calculation. The [literal origin audit](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-t30-paid-fibre-complete/README.md) proves \(G_i=c_i\det M[J_i]\) for nonzero rational constants \(c_i\), with \(J_i=(1,2,3),(1,2,4)\). No further polynomial factor was removed after the common polynomial clearing of the matrix. Now \(c_i\) also have valuation **zero** at 47: each \(G_i\) is integer primitive, and the [flat-jet check](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-flat-jets/README.md) gives a unit coefficient in each corresponding determinant of the same common integer \(M\). Comparing minimum coefficient valuations in the exact rational-scalar identities gives \(v_{47}(c_i)=0\). This extra step is essential here, where the common zero is only a **residue** zero, not the reduction of a separately proved characteristic-zero centre.

The [stock resultant source](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/replay.py) constructs the modular polynomial \(F_0\) and the first two modular minors from those literal exact polynomials with their integer coefficient convention. At \(47\), their bidegrees are \((126,36)\) and \((393,99)\); any rational scalar normalization yielding these integral-coefficient polynomials with nonzero reduction is a unit relative to the respective primitive polynomial. It directly forms the two Sylvester resultants in \(r\), of displayed \(T\)-degree \(21357\), and takes their gcd \(C\). There is no nonunit post-resultant content division before this modular gcd. Ordinary monic gcd normalization does not change roots.

If \(\bar F(\alpha,\beta)=0=\bar M(\alpha,\beta)\) with \(g(\alpha)\ne0\), the minor scalar check gives \(\bar G_i(\alpha,\beta)=0\). The specialized \(\bar F_\alpha\) has full \(r\)-degree \(36\) because \(\bar L_F(\alpha)\ne0\). The same affine root \(\beta\) makes the **fixed degree** Sylvester determinant zero, even if the other polynomial loses leading degree or vanishes identically. Thus \(C(\alpha)=0\). The guard excludes \(0,30,37\) and both roots of \(T^2+7T+38\), the five removed scales for \(C_{\mathrm{still}}\). Hence \(C_{\mathrm{still}}(\alpha)=0\).

That proves inclusion of the entire guarded affine rank-zero projection in the 1681-element root set of \(C_{\mathrm{still}}\). Section 1 gives **1681 distinct contained scales**. Equal finite cardinalities now establish equality, not just a matching count from two unrelated tests.

## 3. Consequences and limits

* The guard on all 1681 witnessed scales implies \(\gcd(C_{\mathrm{still}},\bar D_5(2T))=1\), **as polynomials**, not only at actual places. In particular the [two filled quadratics](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-filled-marker-quadratic-pair-support-selector/README.md) \(T^2+4T+32,\ T^2-5T-1\) also do not divide this projector. This inference uses the guard in the finite computation and the inclusion proof, not an assumption that the previous full filled chart exclusion had removed those factors from the projection. No further degree decrement is made.
* For the 1654 scales with \(\deg J_\alpha=1\), precisely one rank-zero \(r\) occurs, already in \(\mathbb F_{47}(\alpha)\). That is because every \(\bar F=\bar M=0\) coordinate in the same fibre satisfies all four \(b_j=0\), and the unique simple joint root is already known to have \(a=0\). At this root at least one of \(\bar F,b_1,\ldots,b_4\) has nonzero \(r\)-derivative, by the minimum of their root multiplicities. It need not be \(\bar F\). The other 27 scales have degrees as listed; those degrees count with multiplicity, not known numbers of distinct \(r\)-roots.
* Adding more homogeneous-in-\(M\) equations that vanish at \(M=0\) cannot decrease this projected \(T\)-support: every scale already has a rank-zero residue witness. They can still reduce other \(r\)-values, or test a branch with nonzero common residue amplitude. To cut the projector further requires genuine valuation information at rank zero or an independent equation not vanishing at that base locus. Nothing here chooses an exact lift of an \(r\)-root, supplies an exact common centre, or identifies a residue clock with a literal stage clock.

The selector's amplitude-empty conclusion therefore applies to the original both-pole branch only **when \(\bar M\ne0\)**; rank zero at an actual place is not an exclusion. The bounds for other pole, finite, singular or unguarded cases are unchanged. Verify the original input and observed-receipt bytes without rerunning:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
