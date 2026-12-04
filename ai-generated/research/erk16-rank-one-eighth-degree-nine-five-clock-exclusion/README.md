# Five nonzero live offseed clocks are impossible in the degree-nine kernel hull

Continue the [actual seed-only rank-one chronology](../erk16-rank-one-eighth-exact-complement-chronology/README.md), with \(f_6,f_7,f_8=7,8,10\), \(\dim(P+CP)=8\), and the distinct generic rank-one offseed sites. If the hull \(G\) has degree nine, then the number of nonzero individually live offseed stages is at most four. Together with the degree seven/eight exclusions this is a complete five-site exclusion **only in this generic kernel branch**, not in the fixed-grid alternative and not at other pure ranks.

## 1. Three genuine moments and the remaining monic product

Suppose there are five nonzero individually live offseed sites; the previous chronology excludes any more. Let \(a,b\) be the first and second such physical stages, and let \(M\) be the monic degree-four complement of their five-site hull in \(G\). The real physical clocks \(a,b,1\) are distinct, with \(a,b\ne0\) and physical unit terminal last. The pure chronological tests give
\[
          \int_0^a XM=0,\qquad \int_0^a X^2M=0,\qquad
          \int_0^b XM(X-a)=0 .
\]
Write \(r=b/a\), \(z=1/a\), and \(\widehat M(Y)=M(aY)/a^4\). Thus \(r\notin\{0,1\}\) and \(z\notin\{0,1,r\}\). The first two integrals give
\[
                        \widehat M=p_4+u p_3+v p_2 ,
\]
where \(p_j\) is monic orthogonal for weight \(Y\) on \([0,1]\). The third integral, after dividing by the nonzero scale and by \(r^2(r-1)^2/3780\), gives
\[
 A_4(r)+uA_3(r)+vA_2(r)=0,
 \qquad
 \begin{cases}
 A_2(r)=189(4r-3),\\
 A_3(r)=18(5r-2)(7r-6),\\
 A_4(r)=5(108r^3-190r^2+100r-15).
 \end{cases}
\tag{1}
\]
The replay verifies these integrations by exact polynomial multiplication. No sign of either clock is assumed in the change of scale.

For \(r\ne3/4\), multiply \(\widehat M\) by nonzero \(A_2(r)\) and write it as \(U+uV\), with \(U=A_2p_4-A_4p_2,\ V=A_2p_3-A_3p_2\). At \(r=3/4\), \(A_3=-189/8\ne0\), and the alternative is \(U=A_3p_4-A_4p_3,\ V=A_3p_2\) with free coefficient \(v\) instead of \(u\). Because the live proper roots \(a,b\) and unit are actual distinct simple roots of \(G\), the degree-nine hull, scaled to \(Y=X/a\) and up to a nonzero scalar, has the exact form
\[
        (U+uV)(Y-1)(Y-r)(Y-z)(Y^2+\lambda Y+\mu)
\tag{2}
\]
(in the exceptional branch rename the free coefficient). The remaining quadratic represents two other actual live roots, but the argument permits all coefficients and does not need those two extra root guards. The complementary quartic roots may be repeated or nonreal.

## 2. Six moments and rank-one cofactor necessities

The six paid \(\int_0^1 X^{j+1}G(X)\,dX=0\), \(j=0,\ldots,5\), become the oriented moments of (2) over \([0,z]\). Dividing by the nonzero factor \(-z^{j+3}\), a monomial \(f_iY^i\) in \(U(Y)(Y-1)(Y-r)\) or the corresponding \(V\)-product contributes
\[
                            \frac{f_i z^{i+e}}{(i+e+j+2)(i+e+j+3)}
\]
in block \(e=2,1,0\). Moving the nonzero factor \(z^e\) to the unknown produces the \(6\times6\) rational polynomial matrix \(K(z,r)\) in the replay. Its kernel at any actual pair contains the nonzero vector
\[
             (z^2,uz^2,\lambda z,u\lambda z,\mu,u\mu).
\]
Hence its determinant vanishes. Delete row 5 or 0, numbering from zero, and take the alternating maximal minors of the resulting \(5\times6\) matrix. If its rank is five, this cofactor vector is proportional to the actual vector; its three pairs have the same two-dimensional direction, so all pair determinants vanish. If its rank is less, all those cofactors are zero and the same necessities hold. Thus there is no division by a rank pivot evaluated at a candidate.

The replay constructs the determinant and four of these cofactor pair determinants over the integers. All only remove nonzero constants or factors from \(z,r,r-1,4r-3,z-1,z-r\); these removals are safe in the generic branch by the stated guards. The exceptional branch removes only \(z,z-1,4z-3\).

## 3. Exact projected-degree certification

In the generic branch the determinant has bidegree \((18,15)\) in \(z,r\), and each selected cofactor equation has bidegree \((40,25)\). An actual common zero forces all four Sylvester resultants eliminating \(z\) to vanish even if specialized leading coefficients in \(z\) drop. To certify transfer over characteristic zero, the replay bounds each resultant degree from above and its order at \(r=0\) from below. It does so directly on the integer Sylvester coefficient matrix: the sum of coefficient degrees in any determinant term is at most a maximum assignment of these degrees, and the coefficient orders give the same bound with negative orders. The explicit row and column assignment potentials are checked against every matrix entry. The bounds are
\[
\begin{array}{c|c|c}
\text{omitted row; pair starts}&\text{degree upper bound}&
                                      \text{order at }r=0\text{ lower bound}\\ \hline
5;\ 0,2&914&124\\
5;\ 0,4&920&130\\
5;\ 2,4&926&136\\
0;\ 0,2&914&124 .
\end{array}
\]
The residue resultants at the prime 65521 preserve these full degrees and have degree 790 after dividing the respective known powers of \(r\). Such divisions preserve the actual generic branch since \(r\ne0\), and they are exact integer divisions by the proven lower orders. All four degree-790 residue polynomials have joint gcd constant. Leading-degree preservation ensures that a common primitive characteristic-zero factor of positive degree would reduce to a positive-degree common factor, which is impossible. There is no reliance on an unproved degree heuristic or on an absence of points modulo a prime.

At \(r=3/4\) the separate exact univariate determinants have degrees 18 and 36 after the permitted clearing; their characteristic-zero gcd is constant. This excludes the exceptional branch as well. The computation certifies only the stated generic five-clock case, without deciding the whole width or furnishing an independent Lean theorem.