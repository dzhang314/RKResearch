# The last eighteen-seed rank-seven case is excluded

In the original real strictly explicit width-26 ordinary order-16 chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=7\), at least fifteen numerical quadratic seed clocks, and seed-supported \(P=E_8^\perp\), there are **at most seventeen physical quadratic seed sites**. The only remaining eighteen-site case from the [preceding pure-rank exclusion](../erk16-real-rank-seven-seed-only-eighteen-three-live-excluded/README.md) has four distinct individually living offseed clocks and zero uniform fifth trace. We close it; no unrestricted width-26 exclusion or Lean theorem follows.

## 1. A three-dimensional scalar moment space

Use \(C=\operatorname{diag}(\mathbf c)\), \(N=A^{\mathsf T}\), and the original \(F_j,E_j,L_j\), with forward grades equal to rooted size minus one. The last physical stage is living, offseed, and at clock one. Denote the four distinct living offseed clocks by \(x_i\) and their nonzero original weights by \(b_i\). By the preceding exclusion the actual uniform seventh seed trace of degree at most seven has dimension three. Let \(\mathcal U\) be this space of ordinary polynomials (evaluation is injective on the at least fifteen seed clocks).

For each \(p\in\mathcal U\), and every \(\deg R\le8\),
\[
                             \int_0^1 pR=\sum_i b_i p(x_i)R(x_i).
\tag{1}
\]
To verify the degree at the signed sites, lift \(p\) to a true \(F_7\) column. Its ordinary weighted row belongs to the actual \(P\), is zero offseed, and equals \(b_i p(c_i)\) on each seed site. In the polynomial and divided bands it is \(\mathbf d Q(\mathbf c)\) or \(\mathbf g Q(\mathbf c)\) with \(\deg Q\le6\), and the signed moments go through fourteen. In the localized band it is \(\mathbf d Q(\mathbf c)+a\mathbf h\), \(\deg Q\le5\), with signed moments through thirteen and a clock-local zero-total extra. These are exactly the paid products \(6+8\), \(5+8\), and a single zero total respectively. The ordinary product has degree at most fifteen. No assumption on signs of the seed weights is made.

Let \(\ell_j(X)=P_j(2X-1)\) be the shifted Legendre polynomial, \(r_i=\ell_8(x_i)\), and \(k\) the reproducing kernel of ordinary polynomials through degree seven. Then
\[
 k(X,Y)=\sum_{j=0}^7(2j+1)\ell_j(X)\ell_j(Y)
       =4\frac{\ell_8(X)\ell_7(Y)-\ell_7(X)\ell_8(Y)}{X-Y}\quad(X\ne Y).
\tag{2}
\]
The normalization follows from \(\int_0^1 \ell_j^2=1/(2j+1)\); the Christoffel–Darboux coefficient is \(15\binom{14}{7}/\binom{16}{8}=4\). Equivalently, (2) follows by multiplying the sum by \(X-Y\) and telescoping the three-term Legendre recurrence.

The vectors \(z=(b_i p(x_i))\) for \(p\in\mathcal U\) form exactly the hyperplane \(r^\perp\subset\mathbb R^4\). Orthogonality to \(r\) follows by testing (1) on \(\ell_8\), the terminal has \(r_t=1\), and the map is injective by testing (1) on \(p\) if \(z=0\). Equation (1) on degrees at most seven also gives \(p(X)=\sum_i z_i k(X,x_i)\). Evaluating at the four clocks shows that the symmetric matrix
\[
                  \operatorname{diag}(b_i^{-1})-(k(x_i,x_j))_{i,j}
\]
kills \(r^\perp\), and therefore equals a scalar multiple of \(rr^{\mathsf T}\). No \(r_i\) can be zero. If one were, its off-diagonal entry with the terminal would have to be zero; by (2) that entry is nonzero because \(\ell_7,\ell_8\) have no common root, as follows recursively from the three-term recurrence and \(\ell_0=1\).

## 2. Force the fixed Lobatto clocks and its missing factor

For distinct live clocks (2) now shows that \(\ell_7(x_i)/\ell_8(x_i)\) is affine in \(x_i\) with a common slope, by division of the off-diagonal entries by \(r_i r_j\). The actual origin cannot be silent offseed, because all four silent offseed coordinate axes lie in \(F_5\) and \(F_5\) is anchored. There are two possible origins.

* If the literal origin is living offseed, its clock zero and the true terminal one give the affine line \(2X-1\), by the endpoint values of \(\ell_7,\ell_8\).
* If the literal origin is onseed, each \(p\in\mathcal U\) has \(p(0)=0\) by its actual anchored lift. Hence \((k(0,x_i))_i\) is proportional to \(r\), with coefficient \(k(0,1)=-8\). No living offseed clock is zero in this case, because \(k(0,0)=64\) and \(\ell_8(0)=1\). For all the living clocks, (2) now gives
  \(k(0,x_i)/r_i=-4\bigl(\ell_7(x_i)/\ell_8(x_i)+1\bigr)/x_i=-8\), the same line.

The shifted Legendre derivative identity gives
\[
                  (2X-1)\ell_8(X)-\ell_7(X)=\tfrac14X(X-1)\ell_8'(X).
\tag{3}
\]
Thus all four live clocks are on the fixed nine-point Lobatto grid: the endpoints and the seven simple interior roots of \(\ell_8'\). The orthogonality of the interior hull follows by integration by parts against \(X(1-X)\); positivity of that weight gives simple interior roots. Put \(J\) equal to the monic product over the **other five fixed nodes**.

For completeness, the full nine-node Lobatto quadrature is exact through degree fifteen: divide any such polynomial by the degree-nine grid hull \(X(X-1)\ell_8'\), whose product with any polynomial of degree at most six integrates to zero, and integrate the interpolation remainder of degree at most eight. All nine interpolatory weights are nonzero. For an interior node \(a\), test the nonnegative polynomial \(X(1-X)(\ell_8'(X)/(X-a))^2\) of degree fourteen, zero at the other eight nodes. For endpoints, the respective tests \((1-X)(\ell_8')^2\) and \(X(\ell_8')^2\) have degree fifteen. Comparison of this full quadrature with (1) using degree-eight cardinal tests \(R\) at each missing node forces every \(p\in\mathcal U\) to vanish at those five nodes. Since \(\dim\mathcal U=3\), this proves \(\mathcal U=J\mathbb R[X]_{\le2}\).

## 3. A true backward primitive at the penultimate living offseed site

The three ordinary weighted fits of \(J,XJ,X^2J\) just earned are the three actual clock marks of their common ordinary fit, since they agree as such on every seed and all are weighted zero offseed. Comparing fits in \(P\) proves that the base fit for \(J\) has polynomial coefficient of degree at most four in the polynomial or divided bands, or at most three plus the single local direction in the localized band. Indeed comparison after two marks is on at least fifteen seed clocks, or at least fourteen away from the single local clock; the maximum comparison degree is eight. Consequently the seed portion of the actual ordinary weighted \((1-X)J\) input belongs to the actual **reverse flag at grade five**. This uses the three original fifth reverse bands displayed in the [seed-only reduction](../erk16-real-rank-seven-seed-only-eighteen-empty-uniform-only/README.md): their degree caps are respectively five, five, and four plus the local direction. Hence its \(N\)-image is zero offseed, through the true inclusion of that advance in \(L_6=P\).

Let \(\beta\) denote the clock of the penultimate *physical living offseed site*, not the penultimate numerical clock. It is proper: the terminal is the only living offseed clock one; clock zero, if living offseed at all, belongs to the literal origin. When applying \(N\) at that site, every later living offseed input is the true terminal and is killed by \(1-X\); silent offseed inputs have zero ordinary weight. The seed portion already disappears. The true reverse primitive error for \((1-X)J\) is in \(L_6=P\), since in the reflected clock it is a degree-at-most-six input vanishing at reflected zero. This follows by linear combination of the [paid reverse monomial rows](../erk16-paid-physical-weak-ingress/README.md#1-what-transfers-without-a-numerical-exceptional-prime). Thus at this individually nonzero ordinary weight the genuine backward identity requires
\[
                                   \int_\beta^1 (1-X)J(X)\,dX=0 .
\tag{4}
\]

The attached replay rules out (4) in exact arithmetic. At each of the primes 1033 and 100483 the monic derivative of the explicit shifted \(\ell_8\) splits into seven distinct roots avoiding zero and one. The calculation tests every five-subset among the eight nodes other than one and every remaining proper node \(\beta\): 42 tests with zero absent from the subset and 105 with zero present, per prime. None vanish. For transfer, the nine nodes are integral over the localization of \(\mathbb Z\) at either prime, since the derivative is monic there and has unit denominators. At a prime of the respective splitting field above the prime, their residues are distinct, including the endpoints; the integral is a polynomial in the nodes with denominators at most seven and reduces to the replayed value. Thus no characteristic-zero node choice can give zero. This completes the residual eighteen-site case.
