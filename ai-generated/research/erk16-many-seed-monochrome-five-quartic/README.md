# Five effective contrast labels are impossible in the monochromatic ERK16 remainder

**Theorem.** The real 25-stage order-sixteen [monochromatic high-label remainder](../erk16-many-seed-monochrome-exact-quartic/README.md) cannot have five distinct effective numerical contrast labels. Thus a tableau in that original chart would have six distinct effective labels. This is not an unconditional stage bound.

The proof uses only four stopped moments and six global moments. In particular, it does not need a live literal origin, a choice of position for the spare physical stage, or any additional right stop.

## 1. Scalar conditions earned at original stages

Write \(Q\) for the nonzero effective fit and \(Z_5\) for the monic polynomial whose roots are its five true numerical contrast labels. By the cited exact-quartic and actual mask proof, normalize \(Q\) to be monic of degree four. Let \(a\) be the latest true contrast clock, and let \(u\) be the first true contrast clock different from \(1\). Both are nonzero and are roots of \(Z_5\). The same proof earned \(a\ne u\), including when a numerical label repeats. Set \(d=1-u\ne0\). The original order conditions and actual stops give
\[
\begin{aligned}
 I_{0,a}(YQ)&=I_{0,a}(Y^2Q)=0,\\
 I_{u,1}((1-Y)Q)&=I_{u,1}(Y(1-Y)Q)=0,\\
 I_{0,1}(Y Z_5 Q\,Y^j)&=0\quad(0\le j\le5).
\end{aligned}
\tag{1}
\]
The first two left masks vanish on all earlier physical contrast sites, which must have clock \(1\); this is true whether or not that clock occurs at the literal origin. The last line uses multiplier degree at most \(5+5=10\). Replacing \(Y\) by \(1-Y\) in the left conditions, and replacing the second by a linear combination with the first, yields the two moments of \(Q(1-X)\) against \(X,X^2\) on \([0,d]\).

The rest of the proof is a scalar obstruction in characteristic zero. Write
\[
 Q\coloneqq M+\alpha U+\beta V,\quad
 \begin{cases}
 M=Y^4-\dfrac{8a^3}{7}Y+\dfrac{3a^4}{7},\\[2pt]
 U=Y^3-\dfrac{6a^2}{5}Y+\dfrac{2a^3}{5},\\[2pt]
 V=Y^2-\dfrac{6a}{5}Y+\dfrac{3a^2}{10}.
 \end{cases}
\tag{2}
\]
Indeed the right two linear equations uniquely determine the linear and constant coefficients once \(\alpha,\beta\) are fixed, since their determinant is a nonzero rational multiple of a power of \(a\ne0\). Each of \(M,U,V\) satisfies the two right equations directly.

Write the two left linear equations as \(L_j\alpha+B_j\beta+M_j=0\) for \(j=0,1\), with each coefficient obtained by dividing the corresponding left integral by \(d^{j+2}\). Define
\[
 k\coloneqq L_0B_1-L_1B_0,\quad
 \alpha^*\coloneqq B_0M_1-B_1M_0,\quad
 \beta^*\coloneqq L_1M_0-L_0M_1 .
\tag{3}
\]
The argument separates \(k\ne0\) (Cramer's rule) from \(k=0\) (all compatibility equations).

## 2. Four Jacobi columns constrain the two clocks

The global moments in (1) make \(Z_5 Q\) a nonzero member of the span of the monic polynomials \(J_6,\ldots,J_9\) orthogonal for the weight \(Y\) on \([0,1]\). The Rodrigues construction in the replay gives these polynomials. The low moment equations have rank six: on degrees zero through five the rational Gram matrix is positive definite over \(\mathbb R\), hence its determinant is nonzero over every characteristic-zero field.

If \(k\ne0\), put \(Q^*\coloneqq kM+\alpha^*U+\beta^*V\). Its specialization is \(kQ\), so \(Z_5Q\) is divisible by \(H=(Y-a)(Y-u)Q^*\), of degree six and leading coefficient \(k\). Form the six-by-four matrix of pseudo-remainders of those four \(J_j\) modulo \(H\), retaining powers zero through five. An actual solution gives a nonzero kernel vector, since pseudo-division only multiplies each true remainder by powers of the nonzero \(k\). Thus its fifteen four-by-four minors vanish. Their common factor divides \(k^{10}\), checked by exact division. After dividing by this common factor, neither the vanishing at the original candidate nor any guard is lost.

Number the fifteen stripped minors from \(0\) in lexicographic order of the four row indices. The two exact \(d\)-resultants of the pairs \((8,14)\) and \((13,14)\) have degrees \(936\) and \(888\) in \(a\). Their monic greatest common divisor is the monic normalization of
\[
 (a-1)^{64}(8a-5)^{16}S_6(a)^{16},\quad
 S_6(a)=432a^6-1440a^5-160a^4+4840a^3-6300a^2+3250a-625.
\tag{4}
\]
The input minors have bidegree \((28,28)\). The fixed-degree resultants vanish at every finite common root whether or not leading coefficients become zero on specialization.

To recover \(d\), use the three exact coefficient fields for \(a\), where \(S_6\) is irreducible over the rationals. The first two stripped minors are both exactly divisible by the indicated factor:
\[
\begin{array}{c|c|c|c}
 \text{equation for }a &\text{factor in }d&
 \text{remaining degrees}& \text{image of }a\bmod103\\ \hline
 a=1 &(d-1)^8&20,20&1\\
 a=5/8 &(d-5/8)^4&24,24&65\\
 S_6(a)=0 &(d-\Delta(a))^4&24,24&19
\end{array}
\]
Here
\[
 \Delta(a)=\frac{998352a^5}{110125}-\frac{474408a^4}{22025}
           -\frac{533492a^3}{22025}+\frac{1731098a^2}{22025}
           -\frac{250017a}{4405}+\frac{12824}{881}.
\]
The replay uses monic division in \(d\) with coefficients reduced in the indicated field, not a multivariate division with the wrong leading coordinate. For each reduced pair, the modular image has exactly the two displayed degrees and the two images are coprime. All denominators used in that specialization are units at \(103\); each substitution satisfies the defining equation for \(a\). The Sylvester determinant is therefore nonzero already in the characteristic-zero coefficient field. This finite-field computation proves exact characteristic-zero coprimality; it does not presume the existence of a good reduction of any candidate tableau. The original \(d\) must consequently be \(1\), \(5/8\), or \(\Delta(a)\), respectively. All three force \(k=0\) by exact substitution, contrary to this case.

## 3. The singular affine coefficient lines

If \(k=0\), compatibility of the two original linear equations requires \(\alpha^*=\beta^*=0\). The three pairwise projected resultants of \(k/d,\alpha^*/d,\beta^*/d\) have gcd proportional to
\[
 (a-1)^4(8a-5)S_6(a).
\]
The divisions are exact and \(d\ne0\). For \(a=1\) the exact common polynomial in \(d\) is \(d(d-1)^2\). Both possibilities are forbidden: \(d=0\) means \(u=1\), and \(d=1\) means \(u=0\).

The corresponding common polynomials at \(a=5/8\) and \(S_6(a)=0\) are \(d(d-5/8)\) and \(d(d-\Delta(a))\) over the exact fields. Substitution leaves a genuinely affine one-parameter line of possible \((\alpha,\beta)\). Solve the first left equation on that line, using a verified nonzero coefficient; the second holds identically after the substitution. For its monic divisor \((Y-a)(Y-u)Q\), the first two four-by-four remainder minors have greatest common divisor one in the free coefficient over the same field. This final computation is direct rational and number-field arithmetic. Therefore neither singular fibre has a solution.

Run `python -B replay.py` with python-flint 0.9.0. The two large resultants can take a few minutes. This packet is an exact standalone replay of a scoped exclusion, not a Lean theorem.
