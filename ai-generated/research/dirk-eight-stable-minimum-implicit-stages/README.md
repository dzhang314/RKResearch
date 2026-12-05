# The implicit-stage minimum for stable order-eight DIRK

A real diagonally implicit Runge–Kutta method of ordinary order eight needs at least **eight implicit stages** if it is A-stable. A rational L-stable tableau attains the bound; hence the minimum is eight for either requirement, even if there is no limit on explicit stages. If one asks only for stability on some positive-angle sector about the negative real axis, the minimum is seven. The sector angle may depend on the method.

The tableau below has 207 stages: eight isolated implicit stages and 199 explicit stages. The eight implicit solves can be performed in parallel. The longest strict dependency path has seven vertices. These are properties of the witness, not minimum total-stage or total-depth claims.

## Lower bounds

Write the scalar stability function in reduced form \(R=P/Q\). If the tableau has \(k\) nonzero diagonal entries, the determinant formula for \(I-zA\) gives \(\deg Q\le k\) and only real poles, counting multiplicities. Ordinary order \(p\) implies \(R(z)=e^z+O(z^{p+1})\). The [real-pole approximation barrier](https://web.stanford.edu/class/cme324/classics/wanner-hairer-norsett.pdf#page=7) gives \(p\le\deg P+1\).

Boundedness on the negative real axis requires \(\deg P\le\deg Q\); a zero stiff limit requires the strict inequality. At order eight this gives \(k\ge7\) and, for L-stability, \(k\ge8\). To exclude \(k=7\) under A-stability, the inequalities force \(\deg P=\deg Q=7\) and exact linear order eight. The [maximal-order A-stability barrier](https://imsc.uni-graz.at/keeling/manuskripten/parms.pdf#page=8) permits such a real-pole rational function of equal numerator and denominator degree \(m\) only for \(m=1,2,3,5\). In applying Theorem 2.1, Section 2 uses order of approximation to the exponential, not ordinary order of a realization; see the footnote to (2.5). Its hypersurface is the full positive pole locus, with no distinctness restriction.

## A rational witness with eight implicit stages

Use the eight diagonals
\[
 \frac{269}{1000},\quad \frac{232}{1000},\quad \frac{222}{1000},
 \quad \frac{264}{1000},\quad \frac{205}{1000},\quad \frac{198}{1000},
 \quad \frac{236}{1000},\quad \frac{621504804881619}{2330586728076094}.
\]
The last diagonal is chosen as \([z^8](Q_0e^z)/[z^7](Q_0e^z)\), where \(Q_0\) is the product of the first seven factors \(1-a_i z\). Put \(Q=Q_0(1-a_8z)\), and \(P\) equal to the degree-seven truncation of \(Qe^z\). The eighth coefficient vanishes by construction. The replay verifies a strictly positive ninth-order scalar defect. It also verifies that \(|Q(iy)|^2-|P(iy)|^2\) has positive coefficients at degrees 10, 12, 14 and 16, with all lower coefficients zero. The poles are positive and the stiff limit is zero. The maximum modulus principle on left semicircles then gives L-stability.

The eight simple fractions of \(R-1\) supply the output weights on eight isolated diagonal stages. They contribute the same weight to every rooted tree of a given size. To impose ordinary order, append the [explicit tree-indexed stock](../strict-sdirk-depth-over-rings/README.md#construction) for every rooted tree of size at most eight except the eight-vertex chain. The stock has 199 rows; each row's entries count its immediate branches, grouped by isomorphism type. Solve for the output weights of this explicit block to correct the nonlinear conditions. The omitted chain is already exact, and the explicit block has zero chain weights from size eight onward. The replay checks all 200 elementary weights through order eight and the nonzero defect on the order-nine chain.

## Attaining a positive sector at every order

The same degree lower bound gives \(k\ge p-1\) at ordinary order \(p\ge2\) whenever the method is stable on the negative real axis. [Keeling's strongly negative-real-stable construction](https://imsc.uni-graz.at/keeling/manuskripten/parms.pdf#page=9) gives a rational function of linear order \(p\) with \(p-1\) simple positive real poles, strictly contractive along the open negative real axis and with stiff-limit magnitude less than one. It is stable on a sector of some positive half-angle: near zero use \(R(z)=1+z+O(z^2)\) on any sector bounded away from the imaginary axis; near infinity use the strictly contractive limit; on the remaining compact negative real segment use continuity. The [nonlinear DIRK realization](../dirk-stable-order-six-minimum-implicit-stages/README.md) preserves the pole count and supplies ordinary order \(p\). At order one the minimum is one, attained by implicit Euler. This proves sharpness for a method-dependent sector, not for any prescribed angle.

## Replay

Run with Node.js:
~~~sh
sha256sum -c SHA256SUMS
node replay.js | diff -u expected.json -
node replay.js --tableau > tableau.json
~~~

The final command exports a sparse tableau with one-based column indices and weights as numerator/denominator pairs. The certificate is written mathematics and exact rational arithmetic, not a Lean formalization.
