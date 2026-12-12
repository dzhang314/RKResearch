# Three singular residue discs from one exact late-product factor

**Theorem.** In the [paid zero-affine regular real nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), no actual point can reduce at one place over 47 to \((2,22)\), \((10,7)\) or \((24,42)\). The same exact degree-nine centre polynomial works for all three discs. The degeneration of the old late product is used only to find auxiliary centres, not as an equation on actual points. No other old-label or singular cases are included. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the primitive \(F\) and common primitive integral matrix \(M\) of the parent, with the exact common entry factor removed. Its rank is exactly two on true paid points, by invertible quintic multiplication followed by projection and the actual zero-affine kernel. These three discs are integral and have the unit evaluated \(r\)-leader of the parent. They are singular for the reduction of \(F\), so no unit assumption on either partial derivative of \(F\) is used here.

## 1. One exact auxiliary relation and three simple centre lifts

Take the linear-in-\(r\) factor \(D(t)r-N(t)\) of the numerator of the original late product \(yz\) (denoted \(\pi\) in the parent construction). In this proof it supplies an auxiliary algebraic relation, even though the actual paid late product is nonzero. The replay substitutes the rational function \(r=N(t)/D(t)\) into \(F\) and all twelve entries of \(M\) with their full polynomial denominators cleared. The characteristic-zero gcd of these thirteen specialized numerators has degree 160. It contains an exact irreducible degree-nine polynomial \(H\), whose full coefficients are recorded by the replay.

For the indicated residues one has:

| \((\bar t,\bar r)\) | \(D(\bar t)\) | \(N(\bar t)\) | \(H'(\bar t)\) |
|---|---:|---:|---:|
| \((2,22)\) | 32 | 46 | 14 |
| \((10,7)\) | 23 | 20 | 2 |
| \((24,42)\) | 7 | 12 | 19 |

Each \(\bar t\) is a simple root of \(H\). Hensel gives an integral lift \(a\) at each place, and \(b=N(a)/D(a)\) is integral and reduces to the stated \(\bar r\). The exact common divisibilities, together with the unit \(D(a)\), give \(F(a,b)=0\) and \(M(a,b)=0\) exactly. This does not require the auxiliary centre to be an allowed tableau.

## 2. Every projective tangent direction has full rank

Place any actual pair in the disc and its chosen centre in a common valued algebraic closure of \(\mathbb Q_{47}\). If both coordinate differences vanish then \(M=0\), contrary to rank two. Otherwise choose a nonzero coordinate difference \(\delta\) of smallest valuation and divide the polynomial Taylor identity for \(M\) by \(\delta\). The terms of degree at least two in the differences reduce to zero, and the exact constant term vanishes. Thus \(M/\delta\) reduces to
\[
                       x\,\overline{M_t}+y\,\overline{M_r}
\]
for some \((x,y)\ne(0,0)\) in the common residue extension. This does not require a smooth residue of \(F\) or integral-valued coordinate difference valuations.

On the chart \(x\ne0\) use \(z=y/x\). For every one of the three residues the maximal minors of \(\overline{M_t}+z\,\overline{M_r}\) have polynomial gcd \(1\) in \(\mathbb F_{47}[z]\). By Bézout, they cannot vanish simultaneously at any root in any residue extension, not merely at rational slopes. The missing chart \(x=0\) is checked directly: the four maximal minors of \(\overline{M_r}\) are respectively \(26,10,35,5\), \(32,20,31,8\), and \(32,32,9,38\). Thus every noncentral point would have rank three. Neither that rank nor the rank zero at the centre is compatible with rank two. The argument is unchanged on ramified extensions.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
