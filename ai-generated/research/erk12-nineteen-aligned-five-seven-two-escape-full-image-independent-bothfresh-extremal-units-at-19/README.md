# All four supported-pair parameters are valuation units at 19

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart with two genuine fresh inlets and both extremal middle pairs. For any possible solution, and any extension of the 19-adic valuation to its coefficient field, the actual supported-pair parameters \(t,u,a,b\) all have valuation zero. This earns a finite nonzero residue reduction of the original four-parameter system. It does **not** exclude the resulting residue system over an algebraic closure or assert that the coefficient field has finite residue degree. The unrestricted real ERK12 interval remains **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. Use homogeneous versions of the actual cross moments

Use the [supported curves and opposite-pair computation](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-bothfresh-extremal-equal-half-exit/README.md). Up to the common nonzero scalar 45, either supported row has the form
\[
 \eta(s,h)=\big(
 6(h-1)(h^2-2h-2),\
 4h(3h^2-10h+2)s,\
 12h^2(2h-7)s^2,\
 48h^2(h-4)s^3,\
 80h^2(h-5)s^4
 \big).
\]
Use \((s,h)=(t,a)\) or \((u,b)\), and let \(U(s,h)=0\) be the exact genuine hull curve. The three original cross equations are the vanishings of the bilinear expressions with matrices \(B_J^{-1},D_*B_J^{-1},B_J^{-1}D_*\), where \(D_*=\operatorname{diag}(2,3,4,5,6)\). They remain valid under independent nonzero rescalings of the two rows. We work in this form, not with partial derivatives whose homogeneous behavior differs at a boundary.

One can extend the valuation to the generated field before proving algebraicity of any individual parameter: use a Gauss extension on a transcendence basis and then extend to the algebraic part. The arguments below apply over **any** residue-field extension of \(\mathbb F_{19}\). In particular a contradiction from a residue univariate gcd one excludes even a putative transcendental residue.

## 2. Exclude both kinds of half-scale pole

Suppose \(s\) has negative valuation. Then \(h\) is integral: the coefficient of \(s^{10}h^{10}\) in \(U\) is a unit at 19, and if both valuations were negative that unique upper-corner monomial would strictly dominate every other term. Put \(r=-v(s)>0\).

If \(h\) reduces to zero, write \(q=v(h)>0\). The five supported-row valuations are
\[
 0,\ q-r,\ 2q-2r,\ 2q-3r,\ 2q-4r
\]
since the relevant first nonzero coefficients are units. The least valuation is at coordinate 1 or 5, or both at a tie. If \(h\) reduces to 5, the only least possibilities are coordinates 4 and 5: coordinate 4 has valuation \(-3r\), and coordinate 5 has valuation \(-4r+v(h-5)\). If \(h\) reduces to neither 0 nor 5, coordinate 5 is uniquely least. Thus after scaling the row by a least-valuation entry, its nonzero residue support is one of
\[
 \{1\},\quad\{4\},\quad\{5\},\quad\{1,5\},\quad\{4,5\}.
\]
All assertions concern the actual support after reduction and allow either member of a possible tied pair to be absent.

If both half scales had poles, both rows would be supported on these one- or two-element sets after scaling. The diagonal entries of \(D_*\) are distinct modulo 19, so the ordinary and marked cross equations split the contributions at any two-element support into its individual coordinate equations. With two such supports this forces a \(2\times2\) linear system with the corresponding minor of \(B_J^{-1}\). With a singleton support it forces a nonzero matrix entry to vanish. The replay checks that all the relevant \(1\times1\) and \(2\times2\) minors are units. Both half scales therefore cannot have poles.

Suppose only one half scale has a pole, and let \(\theta=\eta(u,b)\) denote the opposite row in the finite half-scale orientation. If \(b\) is finite in residue, no additional scaling is needed and the reduced row is nonzero: when \(\bar u\ne0\) the five coefficient polynomials have no simultaneous zero, and at \(\bar u=0\) the first coefficient cannot vanish by the checked gcd of \(U(0,b)\) with \((b-1)(b^2-2b-2)\). If \(b\) has a pole, use \(\theta/b^3\); its leading residue vector is \((6,12\bar u,24\bar u^2,48\bar u^3,80\bar u^4)\), nonzero, and \(\bar u\) is a root of the leading \(b\)-coefficient of \(U\).

For a singleton pole support \(i\), the three cross equations imply the two necessary scalar equations \((B_J^{-1}\theta)_i=(B_J^{-1}D_*\theta)_i=0\). For a two-element support \(\{i,j\}\), they imply \((B_J^{-1}\theta)_i=(B_J^{-1}\theta)_j=0\), by separating the two distinct diagonal entries. Each of the five choices gives two explicit polynomials in the finite opposite parameters, or their homogeneous \(b\)-leading coefficients if \(b\) has a pole. The replay checks all five finite cases by exact \(b\)-resultants with the original hull curve: their common possible finite-\(u\) residue gcd is one. The three leading-\(b\) coefficients in the pole case also have gcd one. All formal \(b\)-degrees three and ten are kept in these leading tests. This excludes a single half-scale pole too.

## 3. Exclude the remaining normalized clock poles and zero residues

Now both half scales are integral. If \(a\) has a pole, its scaled supported row has residue \((6,12\bar t,24\bar t^2,48\bar t^3,80\bar t^4)\), and \(\bar t\) is a root of the actual curve's leading \(a^{10}\) coefficient. This polynomial has degree ten and three irreducible residue orbits of degrees \(1,4,5\), all checked. For each such orbit, the three original cross equations against the other normalized row give three fixed bilinear equations at that known left residue. If \(b\) has a pole, the corresponding three leading-\(b\) equations and the original leading hull equation have univariate gcd one in \(\bar u\). If \(b\) is integral, the three full cross equations and the genuine opposite hull curve have pairwise \(b\)-resultants with common gcd one in \(\bar u\). These computations are over each exact residue field, not just its prime subfield. The replay computes the resultants over the larger finite fields by Sylvester degree bounds and verified interpolation evaluations, with the formal degree-drop factors retained. Thus there is no normalized clock pole in either orientation.

Finally \(U(s,0)\) is a nonzero constant modulo 19, so neither \(a\) nor \(b\) reduces to zero. If \(t\) reduces to zero with \(a\) integral, its residue row is supported on the first coordinate only, and it is nonzero by the previous \(U(0,a)\) gcd. This is the same singleton support case already excluded in §2. Reflection does the same for \(u\). Hence all four parameters are units.

The resulting finite-unit residue system still needs an algebraic-closure exclusion or some further actual-tableau gate. Testing only the rational residue points or the points over one fixed finite extension is not sufficient.

## Replay

The replay reuses the pinned supported curve, checks all relevant anchored inverse minors and the baseline zero guards, and eliminates each possible boundary support by exact small residue calculations. Combined exact cold replay 1.334 s, exit zero; Python and python-flint required.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
