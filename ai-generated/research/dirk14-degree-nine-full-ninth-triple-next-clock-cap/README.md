# The full-ninth twelve-row inlet cannot append a fourth distinct proper measured site

The [twelve-row construction](../dirk14-degree-nine-twelve-real-rows-all-ninth-traces/README.md) attains every required size-nine Jacobi trace on its five measured rows. It **cannot** be followed by a fourth distinct proper measured row in the same disjoint 14+6 construction with those properties. This excludes any abscissa, even one at a Jacobi zero or outside \([0,1]\). The chronological geometry alone also excludes **eight other separately certified triples** under the full polynomial-residual requirement below. We neither assert that these are all real triples nor that each of the eight has a physical Cauchy prefix.

## Eliminate every new coefficient except the diagonal

Use physical abscissae. Write \(s\) for the initial measured Jacobi root, and \(u,v,w\) for the three new distinct measured abscissae. By [seed transfer and the quartic criterion](../dirk14-degree-nine-endpoint-seed-transfer/README.md), in its nonsingular case ordinary measured purity through seven and the full eighth and ninth Jacobi conditions imply the following: for every \(p\in X(X-s)\mathbb R[X]_{\le5}\), the vector
\[
       \int_0^{y_i}p(x)\,dx-\sum_{j\le i}T_{ij}p(y_j)
\]
on the newly measured sites \(y_i\), together with its original values 0 and \(\int_0^s p\), must belong to \(V=\operatorname{span}\{yJ_5(1-y),j(y),yj(y)\}\). Here \(j(y)=yJ_6(1-y)\), and \(T\) is the block of row taps between the new sites. Common rescaling from the normalized convention changes only nonzero scalar factors. The nonsingularity determinant for the actually attained twelve rows is between \(-0.0288\) and \(-0.0287\), so this condition is necessary for every full-ninth continuation of that donor.

Define the degree-five nodal polynomial and three primitives by
\[
 B(X)\coloneqq X(X-s)(X-u)(X-v)(X-w),\qquad
 P_k(Y)\coloneqq\int_0^Y X^k B(X)\,dX\quad(0\le k\le2).                                  \tag{1}
\]
All old sites annihilate the three integrands. The first three new sites plus the old unit anchor already fix the \(V\)-interpolant \(M_k\) of the values of \(P_k\). It is unique because evaluations at \(s,u,v\) on \(V\) are independent; the cubic geometry ensures agreement also at \(w\). Both polynomials vanish at zero. Therefore the following are polynomials:
\[
 E_k(Y)\coloneqq\frac{P_k(Y)-M_k(Y)}{B(Y)}\qquad(0\le k\le2).                            \tag{2}
\]
At a new abscissa \(z\) not previously used, every tap onto an earlier new site multiplies zero. Equation (2) then forces \(E_k(z)=\sigma z^k\) for the new diagonal \(\sigma\), including when \(j(z)=0\). Hence \(z\) would be a common root of
\[
                  E_1-YE_0,\qquad E_2-Y^2E_0.                                             \tag{3}
\]
These have exact degrees four and five. For the positive twelve-row donor, their nine-by-nine Sylvester determinant lies strictly between \(4.47\cdot10^{-8}\) and \(4.48\cdot10^{-8}\), by outward arithmetic. No common complex root exists. This exclusion does not depend on the order of the first three abscissae or the values of any earlier new-to-new taps once the full polynomial requirement is in force.

## Other cubics checked

At the same scale \(s\), the intrinsic three-equation geometry (4) in the [positive construction](../dirk14-degree-nine-twelve-real-rows-all-ninth-traces/README.md) has eight further real triples with the following approximate sorted abscissae:
| first | second | third |
|---:|---:|---:|
| .050590 | .155705 | .530357 |
| .114836 | .344817 | .813041 |
| .068382 | .215097 | .408470 |
| .216923 | .339198 | .510509 |
| .701918 | .846804 | .939835 |
| .058595 | .186830 | .364208 |
| .181105 | .795039 | .935785 |
| .107465 | .330434 | .852506 |

For each the replay certifies a separate real solution by a three-variable contraction on a box of radius \(10^{-53}\), with Lipschitz bound below \(10^{-15}\). The triple is distinct from the other eight including the attained donor; original and proper clocks are separated and no proper value of \(j\) vanishes. In every case the quartic and quintic in (3) have resultant of absolute value above \(3\cdot10^{-15}\). This is a fourth-clock exclusion for those geometries, not an exclusion of every chart, all possible cubics, repeated proper sites, or unrestricted twenty-stage DIRK methods. None of these statements is claimed as a Lean theorem.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
