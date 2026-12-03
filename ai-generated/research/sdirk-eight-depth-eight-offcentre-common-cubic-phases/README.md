# The simultaneous off-centre cubics leave 64 necessary real diagonals

Under the [off-centre rank theorem](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md), let \(g\ne0\) be the true common diagonal and \(x,y\) be the ratios at the short and long ends. In every characteristic-zero field,
\[
 G_{54}(g)\,G_{72}(g)\,G_{150}(g)=0 .
\]
These are the three distinct primitive irreducible integer polynomials in [the original coefficient archive](phases.json), subscripted by degree. Together they have **64** distinct real roots: one negative and 63 positive. These are candidate values, not constructions, and only refer to the attained off-centre middle placements 3 and 5. With the previously paid singleton-feed guard deliberately withheld, one additional original degree-42 factor covers its exceptional opening line.

The argument below uses three cubics at their **same** long ratio. The quartic that appears is an actual factor of a coefficient minor, not an assumed universally vanishing moment equation. Nothing here excludes a candidate merely because an equation happens to vanish at a finite-field point.

## Common-point coefficient rank

Use the ascending \(y\)-coefficients of \(M,J,L\) for a \(3\times4\) matrix. Its right kernel contains the actual vector \((1,y,y^2,y^3)\). Let \(C_i\) be its four alternately signed maximal minors, numbered from zero. Their original common primitive divisor in \(\mathbb Z[g,x]\) is, up to sign,
\[
 g^2(3x-2)\,H(g,x)\,\chi(g,x).
\]
Here \(H\) is the primitive degree-\((7,3)\) one-head five-hop read; \(\chi\), of bidegree \((4,4)\), is
\[
 (x-2)^2(x^2-4x+2)-20g(x-2)(x-1)(x^2-3x+1)
 +180g^2x(x-2)(x-1)^2-840g^3x^2(x-1)^2+1680g^4x^4 .
\]
Let \(h_i\) be the complete four minors divided by this one common primitive polynomial. Their integer contents are not independently changed.

**Common factor nonzero.** First test coefficient rank at most two, separately from a normalized kernel read. It would force all four \(h_i=0\). The original \(x\)-resultants of \(h_0\) with \(h_1,h_2,h_3\) have \(g\)-degrees 94, 88 and 88, and their primitive gcd is \(g^{22}\). Thus rank at most two is impossible on this branch. At rank three the signed-minor vector spans the kernel; \(h_0\ne0\) since the physical kernel vector starts with 1. In particular
\[
 h_0h_2-h_1^2=h_0h_3-h_1h_2=h_1h_3-h_2^2=0 .
\]
Only here use these Hankel equations. After removing the nonzero integer contents and the common power \(g\), the three bidegrees are \((17,12),(17,12),(16,12)\). Their pairwise padded \(x\)-resultants have \(g\)-degrees 328, 316 and 310, with complete primitive gcd \(g^{76}G_{54}^2G_{72}\). This yields the two regular-branch factors without asserting that their roots have rank three or lift to physical tuples.

**Common factor zero.** Retain all its components, and do not recover \(y\) by any quotient of the vanished minors. The preceding rank proof supplies two *simultaneously necessary* bivariate equations \(P(g,x)=S(g,x)=0\) of bidegrees \((42,18)\) and \((42,36)\).

* If \(H=0\), the \(x\)-resultants of \(P,S\) with \(H\) have \(g\)-degrees 222 and 324, with complete primitive gcd \(g^{24}G_{72}\). This is the **same** \(G_{72}\) as on the regular branch.
* If \(\chi=0\), the two analogous resultants have degrees 204 and 249, with primitive gcd \(g^{18}G_{150}\).
* If \(3x=2\), direct substitution into both complete curves first yields the separate primitive gcd \(G_{42}\). The [genuine second-singleton feed](../sdirk-eight-saturated-signed-reverse-heights/README.md), in both orientations, gives \(f[4x-(1+2x-x^2)(2-x)]=2x(3x-2)z_2\), with \(f\ne0\) on the physical path. At \(x=2/3\) the bracket is \(4/27\), which contradicts the equation even if the second signed entry is zero.

Every resultant above is formed before specialization; its nominal Sylvester array has a finite evaluation kernel whenever its operands have a common finite root. Thus none of the implications requires its leading coefficient to survive at the physical \(g\). The only powers of a physical scalar discarded in the common-factor branches are powers of the nonzero \(g\).

## Independent checks

From this directory with python-flint:
~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B sturm.py | cmp - real-exact.txt
~~~
The original route reads the three certified integer coefficient tables, checks the common cofactor explicitly, computes each full resultant gcd, and factors the four final primitive polynomials over \(\mathbb Q\). The direct route checks the original minors and Hankel products on a full coefficient grid and reconstructs all ten univariate resultants independently from padded integer Sylvester matrices at consecutive integer diagonals, using exact falling-factorial interpolation. Its degree bound for inputs of bidegrees \((a,m),(b,n)\) is \(an+bm\), regardless of degree loss at a grid point. Finally a rational Sturm chain, scaled only by positive numbers, counts the negative and positive roots separately. This is an arithmetic and written physical proof, not an additional end-to-end native Lean result.
