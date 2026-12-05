# Complete non-C(2) exclusion in the nonterminal (13,15,19) rank window

**Scoped theorem.** A real ordinary order-fourteen, 20-stage lower triangular RK tableau with original terminal data \(b_s\ne0,c_s\ne1\) and original ordinary numerical rooted ranks

\[
                           (e_6,e_7,e_{11})=(13,15,19)
\]

must satisfy \(C(2)\), i.e. \(A\mathbf c=\mathbf c^{\odot2}/2\). Grades throughout are rooted-tree order minus one. No restriction on signs, locations or repetitions of the other abscissae is added. This is an exclusion of the complete non-\(C(2)\) branch of this particular rank window, not an exclusion of all width-20 tableaux.

The genuine quadratic adjoint defect \(d\) in the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) is nonzero; the actual first adjoint defect is zero. If all numerical \(d\)-pools are zero, their support count is seven or eight; they are excluded respectively by the [seven-pool completion](../dirk14-width-twenty-nonterminal-zero-seven-nonc2-complete/README.md) and the [extreme four-ghost result](../dirk14-width-twenty-nonterminal-extreme-four-ghost-closure/README.md). Otherwise the numerical support count is between thirteen and sixteen. Count sixteen is excluded by that same extreme four-ghost result, fifteen by the [ghost-rank restrictions](../dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md), and fourteen by those restrictions and the [four-clean completion](../dirk14-width-twenty-nonterminal-live-four-clean-complete/README.md), [three-clean exclusion](../dirk14-width-twenty-nonterminal-live-three-clean-exclusion/README.md), and [six-ghost closure](../dirk14-width-twenty-nonterminal-live-six-ghost-closure/README.md).

The [four/five-ghost completions](../dirk14-width-twenty-nonterminal-live-four-five-ghost-clean-complete/README.md), [thirteen-label reductions](../dirk14-width-twenty-nonterminal-live-thirteen-four-clean-reductions/README.md) and [five-clean proof](../dirk14-width-twenty-nonterminal-live-thirteen-five-clean-exclusion/README.md) reduce the entire thirteen-label case to precisely three literal joint-zero ghosts, thirteen singleton dirty rows, four weighted clean rows at distinct clocks, and the visible rank-four extra-seventh geometry treated in the [clean-matrix result](../dirk14-width-twenty-nonterminal-live-thirteen-final-clean-matrix/README.md). We close this last chart by using endpoint primitive equations, then an exact finite projective intersection certificate.

## 1. The two physical endpoint primitive equations

Write \(P=P_4\) for the nonzero scalar polynomial of degree at most four furnished by the actual fourth head \(w\). If \(K\) is the literal three-axis space, the original pure flag satisfies
\[
 F_4=K+\mathbb Rw,\quad F_5=K+w\mathcal P_1(C),\quad
 F_6=K+w\mathcal P_2(C).
\]
Here \(C=\operatorname{diag}(\mathbf c)\), and \(\mathcal P_j\) denotes the degree-at-most-\(j\) polynomials. The head is cleared on \(K\), equals \(P(c_i)\) on every actual dirty row, and is zero on every weighted clean row. Each clean row has \(P(c_i)\ne0\) and \(b_i\ne0\). There is a genuine clean-supported vector \(v=P(\mathbf c)-w-k\), for a literal mask correction \(k\in K\); it has scalar profile \(P\) and grade at most four. Its clock multiple \(Cv\) has scalar profile \(XP\) and grade at most five. Their numerical values are identically zero off the four physical clean rows.

The clean-matrix result supplies the following three properties:

1. All four clean clocks are non-Gaussian, i.e. \(L_7(c_i)\ne0\), where \(L_j(X)\) is the usual shifted Legendre polynomial normalized by \(L_j(1)=1\).
2. With \(S_4\) the monic hull of the four distinct clean clocks, the actual polynomial \(S=P S_4\) is orthogonal to \(\mathcal P_5\) for the scalar integral on \([0,1]\). Up to nonzero scale,
   \[
                  S=L_6-(\alpha+\beta X)L_7 .
   \tag{1}
   \]
   There is also a common real affine polynomial taking the four values \(1/L_7(c_i)^2\) on the four clean clocks.
3. The actual principal clean submatrix is strictly lower triangular. In particular its four **original physical diagonals** are zero.

Let \(a\) be the first clean clock in actual forward physical order and \(u\) the last; put \(s=1-u\). These entries need not be the numerical minimum and maximum, and \(a\ne u\). At the first actual forward clean, both \(Av\) and \(ACv\) have zero value: every earlier input value is zero and this physical diagonal is zero. The ordinary grade-five and grade-six primitive errors respectively lie in \(F_5,F_6\), both zero on the cleans. Therefore
\[
                      \int_0^a P(x)\,dx=0,
             \qquad   \int_0^a xP(x)\,dx=0.
\tag{2}
\]

For the reverse equations, the actual signed contrast is \(\theta=b\odot P(\mathbf c)-d\odot Q_2(\mathbf c)\), with \(\deg Q_2\le2\) and \(b\odot w=d\odot Q_2(\mathbf c)\). It too is supported on precisely the four clean rows, with values \(b_iP(c_i)\). In true reversed physical order, use the reversed transpose \(N\) and reflected clock \(Y=I-C\) (with the same reversal). The actual signed primitive discrepancies of \(\theta\) and \(Y\theta\) lie in the original \(M_5=d\mathcal P_3(Y)\), \(M_6=d\mathcal P_4(Y)\): their scalar components are the reversed ordinary weight column times \(P(1-Y)\) and \(YP(1-Y)\), and the subtracted cyclic mark components have grades four and five. Both discrepancy spaces vanish at the first reflected clean. The two inputs vanish through its whole preceding physical prefix, and its actual diagonal is zero. As \(b_i\ne0\) on this row, division by that individual weight gives
\[
                      \int_0^s P(1-y)\,dy=0,
             \qquad   \int_0^s yP(1-y)\,dy=0 .
\tag{3}
\]
No seventh-rank correction or projected row is needed in either (2) or (3).

## 2. Endpoint anchors: no division by a zero length

First the clean label set cannot contain both zero and one. At these two clocks the affine reciprocal-square polynomial supplied above has value one, hence is identically one. It would follow that \(|L_7(c_i)|=1\) at all four distinct clean clocks. The standard (unshifted) Legendre polynomial has
\[
            16P_7(t)=429t^7-693t^5+315t^3-35t .
\]
The polynomial \((256P_7(t)^2-256)/(t^2-1)\) has degree twelve. The exact rational Sturm test in the replay has six sign variations at each of minus and plus infinity, so it has no real root. Substituting \(t=2x-1\) shows that \(|L_7(x)|=1\) only at \(x=0,1\). Four distinct such clocks cannot exist.

If \(a=0\), the orthogonal mesh \(S\) has anchor zero. Its reflection \(S(1-y)\) thus has anchor one and has degree seven or eight: if its degree were at most six, pairing with the polynomial obtained by removing its anchor would give a strictly nonzero integral of a square against the positive weight \(1-y\), contradicting its orthogonality. On removing the anchor, it is either a multiple of the monic degree-six orthogonal polynomial for \((1-y)dy\) or a multiple of a linear combination of the monic degree-seven and degree-six ones with nonzero degree-seven coefficient. This follows from the same positive Gram and orthogonality through degree five. Its cubic or quartic factor \(P(1-y)\) omits the actual reflected first clean root \(s\). Since \(u\ne a=0\) by distinctness and \(u\ne1\) by the preceding two-anchor exclusion, \(s\notin\{0,1\}\).

For degree seven, the all-140 fixed reflected Radau primitive norm in [the fixed mesh replay](../dirk14-width-nineteen-nonfull-closure/README.md#2-the-physical-reverse-pivots) excludes the first equality in (3). For degree eight, the [standalone moving anchored Jacobi gate](../dirk14-width-nineteen-nonfull-moving-mesh-norm/README.md) excludes the two equalities in (3) simultaneously. Both gates include arbitrary real permitted omitted roots and arbitrary complementary root choices; the moving gate does not require simplicity at the unused anchor or signs or positions of the other roots.

If \(u=1\), the same two anchor-one mesh gates apply directly in the forward variable to (2), with \(a\notin\{0,1\}\) by distinctness and the two-anchor exclusion. Hence the necessary lengths \(a,s\) are both nonzero. We have not discarded the possibility \(a=1\) or \(s=1\) individually.

## 3. Eliminate the scalar profile while retaining every rank drop

For nonzero \(a,s\), the four endpoint moment equations (2), (3) can be divided by \(a,a^2,s,s^2\). Express the actual scalar polynomial in powers of \(X\). Their coefficient matrix \(R(a,s)\) is the following integer polynomial \(4\times5\) matrix (columns \(j=0,\ldots,4\), rows indexed by \(k=0,1\)):
\[
 \begin{split}
     R_{k,j}&=\frac{60a^j}{j+k+1},\\
     R_{2+k,j}&=\sum_{i=0}^{j}
                 \frac{60\binom ji(-s)^i}{i+k+1}.
 \end{split}
\tag{4}
\]
The factor 60 clears all the denominators. Define exact polynomial cofactors
\[
                 p_j(a,s)\coloneqq
                 \frac{(-1)^j\det R_{\widehat j}}{300as}.
\tag{5}
\]
The replay verifies term by term that division by \(300as\) is exact in the integer polynomial ring, all five cofactors have degree at most eight, and \(Rp=0\). At a real specialization of rank four, \(\sum_jp_j X^j\) is proportional to the true \(P\). At a specialization of rank at most three, every \(p_j\) is zero. We keep that latter case instead of assuming a nonzero minor or an invertible chart.

Now put \(d_*=1-s\) (the last forward clock; this scalar is not the adjoint defect \(d\)). The scaled cofactor moments
\[
 \begin{split}
 m_k(a,s)&\coloneqq D\sum_{j=0}^4p_j(a,s)
     \left(\frac1{j+k+3}-\frac{a+d_*}{j+k+2}
                           +\frac{ad_*}{j+k+1}\right),\\
 D&=360360=\operatorname{lcm}(1,\ldots,14),
                    \qquad k=0,\ldots,7
 \end{split}
\tag{6}
\]
are integer polynomials of degree at most ten. These are precisely the \(D\)-scaled integrals of \(X^k(X-a)(X-d_*)\sum_j p_j X^j\) on \([0,1]\).

At rank four, the two other actual clean roots give a monic quadratic whose coefficient vector annihilates the 6-by-3 Hankel matrix \((m_{i+j})_{i=0,\ldots,5;\,j=0,1,2}\), by the orthogonality of the actual \(P S_4\) to \(\mathcal P_5\). At rank at most three the whole matrix vanishes. Therefore in **every** case all its twenty 3-by-3 minors vanish. The replay builds each from integer polynomial arithmetic, divides only its nonzero integer content, and checks all twenty resulting polynomials have degree exactly thirty. Denote their degree-thirty homogenizations in coordinates \([a:s:z]\) by \(H_1,\ldots,H_{20}\).

## 4. An exact homogeneous intersection certificate

We establish the full projective common-zero set of the twenty polynomials using a single graded linear algebra calculation, without isolating approximate solutions or specializing an arbitrary real parameter modulo a prime.

Use the algebraic closure of \(\mathbb Q\) for the following dimension argument. Consider the eight distinct projective points:
\[
 \begin{array}{ll}
 [a:-a:1],&a^2=5\
 [a:a:1],&4a^2-10a+5=0\
 [1:1:1],\
 [0:1:0],\
 [1:0:0],\
 [1:-1:0].
 \end{array}
\tag{7}
\]
The two first lines each specify two points. In local affine coordinates centered at these points, we claim the following exact ideal containments for all the \(H_i\), where \(\mathfrak m=(x,y)\) denotes the local maximal ideal:
\[
\begin{array}{c|c|r|r}
  \text{point or pair}&\text{ideal containing each }H_i&
   \text{colength of that ideal}&
   r\text{ such that }\mathfrak m^r\text{ is contained}\ \hline
 [a:-a:1],a^2=5 & \mathfrak m^3 & 6\text{ each}&3\text{ each}\\
 [a:a:1],4a^2-10a+5=0 & \mathfrak m^3 & 6\text{ each}&3\text{ each}\\
 [1:1:1] &(xy,x^4,y^4)^3 &45&12\\
 [0:1:0] &\mathfrak m^9&45&9\\
 [1:0:0] &\mathfrak m^9&45&9\\
 [1:-1:0] &(xy^2,x^4,y^6)^3&78&18
\end{array}
\tag{8}
\]
These containments do not require proving that the displayed ideals equal the full local ideals. They are all verified by exact elementary coefficient tests as follows.

* At the four finite quadratic points, substituting \(s=-a\) or \(s=a\) in each cofactor gives a univariate polynomial divisible by the corresponding quadratic in (7). All cofactor moments are therefore in \(\mathfrak m\), and all minors in \(\mathfrak m^3\).
* At \([1:1:1]\), substitute \(a=1+x,s=1+y,z=1\). The replay checks that each cofactor belongs to \((xy,x^4,y^4)\) by checking every residual monomial. Each moment then belongs to the same ideal, and its 3-row determinant is in its cube.
* Homogenize \(p_j\) to degree eight and \(m_k\) to degree ten. The coefficient of the homogeneous \(p_j\) in the latter is the degree-two homogenization of the bracket in (6). In charts \([a:s:z]=[x:1:y]\) and \([1:x:y]\), all cofactors vanish to order at least two, and the homogeneous moment coefficients vanish to order at least one (use \(d_* = z-s\) in those coefficients). The replay also checks the resulting order at least three on every homogeneous moment directly. This yields the two ninth powers of the maximal ideals.
* At the opposite point at infinity use \([a:s:z]=[1:-1+x+y:y]\), so \(x=a+s-z\). Each homogeneous cofactor has all its residual monomials in \((xy^2,x^4,y^6)\) by exact substitution. The homogeneous moments therefore lie in that same ideal and all their determinants in its cube.

Taking primitive integer content only rescales these homogeneous determinants by nonzero rational constants, so none of the containments changes. The two unusual colengths and power inclusions in (8) are checked by enumerating the monomials of degree below their respective protective powers and the degree-exactly-\(r\) boundary. The other colengths are the usual triangular counts. Altogether the eight local quotient dimensions sum to
\[
                  4\cdot6+45+45+45+78=237,
\]
and the eight protective powers sum to
\[
                  4\cdot3+12+9+9+18=60.
\]

Let \(V\) be the space of homogeneous polynomials of degree sixty in the three projective variables, of dimension \(\binom{62}{2}=1891\). The map from \(V\) to the direct sum of these eight local quotients (dehomogenizing in each chosen chart) is surjective. To see this, fix any one target point \(i\). For every other point \(j\), choose a homogeneous linear form vanishing at \(j\) but nonvanishing at \(i\), and raise it to the power \(r_j\). Their product vanishes in every other local quotient while being a unit in the target quotient. Its remaining degree budget is \(r_i\). Since \(\mathfrak m^{r_i}\) is contained in the target ideal, an arbitrary target value multiplied by the local inverse of that unit has a polynomial representative of total degree less than \(r_i\). Homogenize it to the remaining degree using the nonvanishing chart coordinate. Multiplication by the product gives the chosen target value and zero in all other quotients. Doing this for each point proves surjectivity.

Thus the joint kernel in degree sixty has dimension exactly \(1891-237=1654\). Every degree-sixty monomial multiple of every \(H_i\) belongs to it by (8). Form their integer coefficient Macaulay matrix in degree sixty. It has \(20\binom{32}{2}=9920\) rows and 1891 columns. The checked modular row elimination over the prime field \(\mathbb F_{101}\) has rank **1654**. The coefficients being integers, that rank lifts to a rational lower bound on rank. Consequently the degree-sixty homogeneous row span equals the joint jet kernel over the algebraic closure of \(\mathbb Q\), and the equality remains true after extending to the algebraic closure of \(\mathbb R\).

Now let \(q\) be any projective point different from all eight points (7). For each of the eight points choose a homogeneous linear form vanishing there but not at \(q\). The product of their protective powers has degree sixty, is in the joint kernel, and does not vanish at \(q\). Since it is a linear combination of homogeneous multiples of the twenty minors, they cannot all vanish at \(q\). This proves that every common projective zero is in (7). In particular, with \(z=1\), the only possible actual real endpoint pairs \((a,s)\) are
\[
                 (1,1),\qquad
                 s=-a,\ a^2=5,\qquad
                 s=a,\ 4a^2-10a+5=0 .
\tag{9}
\]
The rank-drop case from §3 was included automatically: its zero cofactor moments also give the same twenty vanishing minors.

## 5. The five finite endpoint pairs are impossible

The pair \((1,1)\) gives first forward clean clock one and last forward clean clock zero. This is precisely the already excluded two-anchor case of §2.

In either quadratic family, the two distinct actual endpoint clean clocks \(a,d_*=1-s\) are non-Gaussian. Equation (1) therefore fixes its affine coefficient uniquely:
\[
   \beta=\frac{L_6(d_*)/L_7(d_*)-L_6(a)/L_7(a)}{d_*-a},
   \qquad
   \alpha=\frac{L_6(a)}{L_7(a)}-\beta a .
\tag{10}
\]
All these quantities are algebraic. We now use exact residue reductions only on these finitely many algebraic specializations, not on any arbitrary real unknown. The replay constructs the shifted Legendre polynomials by their integer coefficient formula
\[
             L_n(X)=\sum_{i=0}^n(-1)^{n-i}
                       \binom ni\binom{n+i}{i}X^i .
\]

For the first quadratic family take the prime 21839 and for the second take 5519. In both cases the quadratic splits into two distinct nonzero roots modulo the prime. At both residue values the denominators in (10), the leading coefficient of (1), and \(\beta\) are checked nonzero. Hence the actual algebraic mesh has degree eight, and its normalized monic version can be divided by the two clean endpoint factors to get a monic sextic \(T(X)\). This is exact polynomial division. The actual complementary \(P\), normalized to be monic, is a quartic divisor of this sextic, since the other two clean roots and \(P\) account for all six remaining factors.

At each of the four checked residue values the sextic splits into six distinct roots in the prime field. For every one of the \(\binom64=15\) choices of quartic factor (with no restriction on the two unused roots), the replay evaluates \(\int_0^a P(x)\,dx\) by its polynomial formula. Their entire products are as follows:
\[
\begin{array}{c|r|r|r}
 \text{family}&\text{prime}&a\text{ modulo the prime}&
           \text{product of the 15 primitive values}\\ \hline
 s=-a,\ a^2=5 &21839&2627&14918\\
              &21839&19212&1912\\
 s=a,\ 4a^2-10a+5=0 &5519&3872&4139\\
                    &5519&4409&895
\end{array}
\]
Each product and each of its factors is nonzero.

For completeness, the transfer to the actual characteristic-zero algebraic factor is legitimate as follows. The actual endpoint is integral over the integers localized at the chosen prime (the quadratic leading coefficient is a unit). Take a prime over it; its residue of \(a\) is one of the two tested roots. All quotients in (10) and the monic normalization are integral in the corresponding localization, because all their denominators are nonzero in that residue. The roots of the monic sextic are integral over this local ring; extend the prime to a ring containing these roots by lying over. The six reduced roots are exactly the six distinct tested roots, since their monic polynomial is the tested sextic. The actual monic complementary quartic therefore reduces to one of the fifteen enumerated monic quartics. Its primitive at \(a\) has denominator dividing \(\operatorname{lcm}(1,\ldots,5)\), a unit. Thus (2) would reduce to a zero primitive value, contradicting the verified nonzero product. This transfer includes both embeddings of each quadratic family.

All five finite possibilities (9), and both zero-length boundary cases, are impossible. This closes the last thirteen-live-label chart and, by the complete count join stated at the start, the entire non-\(C(2)\) branch of the original nonterminal rank tuple \((13,15,19)\).

## Replay and scope

The local coefficient tests, homogeneous rank certificate, Sturm computation and finite residue products require only Python 3 standard-library exact integer/rational arithmetic and a C++17 compiler. The matrix is generated from its short polynomial recipe and not stored in the repository. The two replay modes use permutation vs. recursive determinant expansion, reversed generator processing in the modular elimination, and independent formulae for quartic factor coefficients/evaluation. The shared input verifier pins the prior necessary-condition and norm proofs.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The mathematical argument above and the finite exact replay are not a new end-to-end native Lean certificate. The remaining \(C(2)\) branches and other original rank or terminal configurations are separate; no unrestricted 20-stage lower exclusion or 21-stage minimum is claimed.
