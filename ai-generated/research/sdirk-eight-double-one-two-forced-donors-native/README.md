# The first two doubled heights force the opening scale to vanish

Let a lower triangular tableau with common nonzero diagonal \(g\) have at most ten stages and ordinary rooted-tree order eight over a characteristic-zero field. In the true \(\{1,2\}\) layout (no output-reaching eight-edge path, distinct clocks at the doubled first and second heights, all other levels singleton), the ordinary opening scale must vanish: \(g^2(c-g\mathbf1)\cdot\Delta=0\) on the physical stages, where \(\Delta=2Ac-c^2\). The two distinct first-height shifts \(h_i=c_i-g\) are exactly the two roots of \(h_i^2-2gh_i-g^2=0\). The source has \(\Delta=g^2\); both first-height donors have \(\Delta=0\).

This is a native proof from ordinary `HasOrder`. It does **not** by itself rule out the zero-scale alternative, all of \(\{1,2\}\), or other depths or placements. The individual weights may be zero or signed; the late clocks need not be assumed distinct from the two early ones.

## Why the scale cannot be nonzero

The [physical shallow cubic](../sdirk-eight-undetected-double-first-shallow-cubic-native/README.md) makes the source and both first-height weights zero if the opening scale is nonzero. The two normalized second-height shifts \(x,y=(c-g)/g\) are then distinct roots of
\[
C(X)=X^3-6X^2+3X+4 .
\]
Subtracting their two equations gives the omitted root \(z=6-x-y\), with \(C(z)=0\) and \(xy=z^2-6z+3\). Thus the two early clocks are zeros of \(t^2-(8-z)gt+(z^2-7z+10)g^2\). At the other five sites the [reflected singleton fit](../sdirk-eight-depth-seven-three-pairs-native/README.md) gives \(d_{42}(g)=0\) and exact clock numerators: the ordinary late clocks are \(1-p_i(g)/S\). The five individual outputs are not normalized or divided out.

Every individually nonzero weight is at one of these seven sites. Original degree-seven quadrature therefore forces the integral of the seven nodal factors to vanish, including repetitions. With \(I_j=840\int_0^1 t^j\prod_i[St-(S-p_i(g))]\,dt\), this says
\[
 (I_2-8gI_1+10g^2I_0)+(gI_1-7g^2I_0)z+g^2I_0z^2=0 .
\]
The three integral coefficients have degree 167 in the original \(g\). The native certificates reduce them modulo \(d_{42}\) to a common **nonzero integer** times three integer polynomials \(a,b,c\) of degree 41 each. In the full monic cubic algebra, the determinant of multiplication by \(a+bZ+cZ^2\) is computed without any hypothesis that \(C\) or \(d_{42}\) is irreducible. The determinant has degree 123 in \(g\) before reduction. Its product with a degree-41 integer polynomial differs from a nonzero 2,416-bit integer by an integer polynomial multiple of \(d_{42}\). Consequently the determinant cannot vanish at any characteristic-zero realization of \(g\), whereas a common physical root \(z\) would make it zero. This rules out all embeddings of the nonzero-scale branch. The source and height-one defect readings then give the donor quadratic directly at scale zero.

## Replay

From this directory, in the canonical repository layout:
```sh
sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B seven_norm_data.py ../../lean/RKCert/ReviewedNative | diff -u field-exact.txt -
mkdir -p "$SOURCE_OUT"
python3 -B generate.py ../../lean/RKCert/ReviewedNative "$SOURCE_OUT" | diff -u generator-exact.txt -
for f in "$SOURCE_OUT"/*.lean; do cmp "$f" "../../lean/RKCert/ReviewedNative/$(basename "$f")" || exit 1; done
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The field reconstruction and generator use python-flint 0.9.0. The independent direct control uses only the standard library. It reconstructs the integral by 32 subset expansions, computes the literal companion determinant, verifies all four exact polynomial divisions over the integers, and checks the two earlier residue examples. The residue examples are not used for the proof. The packed proof certifies the same four identities in Lean. All new sources and the independent importer are warning-free; only the exactly pinned legacy GradedProducts warning is admitted.
