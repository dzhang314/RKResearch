# Two complete off-centre diagonal factors have zero two-hop read

For an order-eight lower triangular tableau of at most ten stages over a characteristic-zero field, with nonzero common diagonal \(g\), consider an attained off-centre placement 3 or 5 in the eight-edge cover and no nine-edge path into a nonzero individual weight. **Neither \(G_{54}(g)=0\) nor \(G_{72}(g)=0\) is possible.** The polynomials are the irreducible factors from the [simultaneous-cubic projection](../sdirk-eight-depth-eight-offcentre-common-cubic-phases/README.md). This leaves its degree-150 factor, with 42 real roots, as a necessary condition; no point of that factor is asserted feasible. The central and outer placements and the nine-edge case are outside this statement.

It suffices to show that the [actual two-hop scalar](../sdirk-eight-depth-eight-offcentre-original-noncancellation/README.md) \(D=W(N^2)\) vanishes over both full number fields: it is already known to be nonzero for either physical placement. The calculation below uses all short roots at once, and computes \(D\) in characteristic zero, not merely in the residue field.

## 1. Determine the entire short-ratio fibre

Fix \(d=54\) or \(72\), and put \(K=\mathbb Q[g]/G_d\). This field embeds by the actual value of the diagonal, regardless of its conjugate. The two original short-ratio equations [\(P(g,x)=S(g,x)=0\)](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md) have nominal degrees 18 and 36 in \(x\). The [archived monic polynomial](short-coordinates.json) \(h\in K[X]\) has degree 2 for \(d=54\) or 1 for \(d=72\). Each coefficient is in the power basis of \(g\), with rational numerator–denominator pairs, starting with the constant coefficient of \(h\); the final monic coefficient is implicit. Direct original-field polynomial division gives zero remainders in both \(P,S\).

To see that this exhausts the fibre, specialize the **original integer** operands at the following \((p,\bar g)\). The leading coefficient of \(G_d\) is a unit and its displayed root is simple. Both \(P,S\) keep degrees 18,36. Their full residue gcds are respectively

| \(d\) | \((p,\bar g)\) | monic gcd in \(X\) |
|---:|:---|:---|
|54 | (37,20); (71,64) | \(X^2+18X+33;\ X^2+37X+56\) |
|72 | (41,2); (43,40) | \(X+35;\ X+31\) |

A nonzero minor of the original Sylvester matrix after this specialization is nonzero in \(K\): if its integer-polynomial determinant vanished in \(K\), the primitive \(G_d\) would divide it over the integers by Gauss's lemma. Consequently the original Sylvester rank is at least this residue rank. The original polynomials also have the stated degrees, so their gcd over \(K\) has degree at most \(\deg h\). It equals \(h\) up to a unit. This proof does not reduce the rational coefficients of the archived \(h\) at the rank-control primes, nor require the unknown tableau coefficients to be integral.

## 2. Determine the actual long ratio and evaluate its slope

Work in \(T=K[X]/h\); no irreducibility of the quadratic \(h\) is required. The original equations \(M,J,L\) are still cubics in the long ratio \(Y\) of degree **at most** three. Stack the ascending coefficient rows of \(M,YM,J,YJ\) in a \(4\times5\) array. Take its alternating three-row minors in columns 2,3,4, numbering from zero. Their linear combination of the four rows has entries \((E,F,0,0,0)\). Thus any actual common root satisfies \(E+FY=0\), including when an individual cubic drops degree. In \(T\) the exact identity \(FF^{-1}=1\) holds. Hence **every** actual long ratio equals the image of the [single archived element](long-coordinates.json) \(y=-EF^{-1}\). Substitution gives \(M=J=L=0\) in \(T\).

Write \(j\) for integration from zero and \(h_t(s)=2g^2t^2(t-1)-2gt(2t-1)(t-2)s+(t-1)^2(t-2)s^2\) for the accelerated normalized head. In that same original algebra the exact remainder is
\[
8!\int_0^1 h_y(1-s)(j-g)^2 h_X(s)\,ds=0 .
\]
This is a nonzero rational multiple of the physical \(D\) under the already established common normalizations. The identity holds after mapping \(T\) to the actual coefficient field, without choosing an individual root, a lifting branch or a prime at which \(D\) is a unit. This contradicts physical noncancellation and proves the claim.

## Replays

With python-flint from this directory:
~~~
python3 -B certify.py | cmp - exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B recover.py | cmp - recovery-exact.txt
~~~
The first replay derives the entire long coordinate and uses divided-power integration. The second uses explicit quadratic-pair multiplication and an independent factorial beta integral in ordinary power coordinates. It also checks the \(Y\)-gcd at every short-root embedding at two split places per field, allowing the actual degree-two \(M\) on the degree-72 factor. Its secondary degree-54 places are \(37,79\), chosen so the archived short coordinates have unit denominators. The last replay reproduces how the short coordinates were found, by rational reconstruction at 64 or 96 CRT primes followed by a new checking prime. The proof does not depend on a reconstruction height assumption: it uses the exact divisions and rank bounds above. This packet contains original arithmetic and a written physical corollary, not a new end-to-end Lean order theorem.
