# No four clean rows on the marked width-20 DIRK14 moving mesh

**Scope.** Use the exact [terminal-marked, non-full, extra-seventh-direction zero-pool mesh](../dirk14-width-twenty-marked-delta-one-zero-pool-mesh/README.md): real order 14 with width 20, \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19,\delta=1\), all numerical \(q\)-pools zero. In its exact pair census, the cases with four or five weighted clean physical rows are impossible. With three such rows, their latest actual clock belongs to an explicit set of 18 real algebraic values, and the terminal weight is determined by that clock. The case with zero clean rows is not treated. This is not an unrestricted width-20 exclusion.

## 1. Actual earlier clean rows must give the same primitive ratio

Write \(L=L_7\) for the shifted Legendre polynomial with \(L(1)=1\), \(K(x)=K^{(1)}_6(x,1)\) for the ordinary degree-six endpoint reproducing kernel, and
\[
       S=K+\kappa L,\qquad \kappa=1/b_s-49\ne0 .
\]
The preceding mesh proof gives exactly seven distinct real nonterminal \(b\)-live numerical roots of \(S\). The scalar quadrature with measure \((1-x)\,dx\) on those seven nodes is exact through degree twelve and has positive weights, by cardinal-square tests. A *clean* row here is one of the actual retained rows with \(q_i=0,\ b_i\ne0\); the mesh census gives \(m\) such rows at distinct contributing labels, carrying the entire weight at each such label (any masked dirty pair there has ordinary weights zero).

For a clean row \(j\), \(\bar e_j\) belongs to \(\bar E_6\) since it kills the corresponding \(q\)-band. Write \(\mathbf e_j=H_j(c)+f_j+\lambda_j\mathbf e_s\) with \(f_j\in F_6\). The true weighted scalar tests through degree six identify \(H_j(x)=b_j(1-c_j)K^{(1-x)}_6(c_j,x)\). This is the degree-six cardinal on the seven-node mesh, by exact weighted quadrature and the fact that the clean row carries its whole node weight. The actual last column is zero in the chosen representative, so
\[
                 A\mathbf e_j-(JH_j)(c)\in F_7,\qquad
                     JH_j(x)=\int_0^x H_j(t)\,dt .
\]
The part \(F_7^0=F_6+CF_6\) vanishes at every clean row, since \(bF_6\subset M_6=q\mathcal P_4(Y)\). The rest of \(F_7\) is exactly its \(L(c)\) line. Therefore at any earlier actual clean row \(i<j\), triangularity gives
\[
                      \frac{(JH_j)(c_i)}{L(c_i)}=-a_j
\]
for a single coefficient \(a_j\) depending only on the later column. The denominator does not vanish: \(K=\tfrac72(L_7-L_6)/(x-1)\) by Christoffel–Darboux (with the continuous value at one), and \(K,L\) are coprime by the Legendre recurrence. Thus \(L\) is nonzero at every mesh root.

For the latest clean clock \(u=c_j\) define the bivariate polynomial
\[
       B_u(x)\coloneqq\frac{K(x)L(u)-K(u)L(x)}{x-u},
                 \qquad H_u(x)\coloneqq J[B_u](x).
\]
Since \(u\) is an actual root of \(S\), \(\kappa=-K(u)/L(u)\), and \(B_u\) is the nonzero multiple \(L(u)S(x)/(x-u)\). Hence the ratio \(H_u(x)/L(x)\) takes the same value at every earlier clean clock, the scalar conversion from the cardinal being independent of that earlier clock. The other six roots of \(S\) are precisely the distinct roots of \(B_u\). At this actual \(u\), \(K(u),L(u)\) are both nonzero, \(u\ne1\), and \(K(u)-49L(u)\ne0\) since \(b_s\) is finite and nonzero.

## 2. An exact norm that records those equalities

In the six-dimensional polynomial quotient by \(B_u(x)\), form the determinant \(T(u)\) of the six columns
\[
                    L(x)^{5-j}H_u(x)^j\bmod B_u(x),
                               \qquad j=0,\ldots,5 ,
\]
in the power basis. Let \(D(u)=-3432K(u)\), the leading coefficient of \(B_u\) in \(x\). The remainder construction is rational in \(u\), with no possible finite poles except at \(D=0\). Over distinct roots \(r_1,\ldots,r_6\) of \(B_u\), the Vandermonde change of basis gives
\[
 T(u)=\left(\prod_i L(r_i)^5\right)
  \prod_{1\le i<j\le6}
     \frac{H_u(r_j)/L(r_j)-H_u(r_i)/L(r_i)}{r_j-r_i}.
\]
This is an identity of rational functions, not an assumption that intermediate modular polynomials must split.

The following arguments prove the degree and the exact discarded factors before any reconstruction.

* At a root of \(K(u)\), that root is simple (\(K\) is orthogonal to \(\mathcal P_5\) under \((1-x)\,dx\)). Coprimality makes \(L(u)\ne0\). The specialization \(B_u=L(u)K(x)/(x-u)\) has degree five with five simple finite roots. One remaining root has a simple pole, by the reciprocal polynomial's simple root at zero. At that escaping root \(H_u(r)=O(r^6)\) since the leading coefficient \(D\) has a simple zero. The ratio \(H_u(r)/L(r)\) is bounded. Thus the displayed product has pole at most \(35-5=30\). It follows \(P(u)\coloneqq D(u)^{30}T(u)\) is a polynomial; no other finite pole is possible from the remainder construction.
* As \(u\) tends to infinity, \(B_u(x)=-3432u^6 K(x)+O(u^5)\) coefficientwise. Its six roots approach the simple \(K\)-roots with error \(O(1/u)\). The exact identity \(JK=(L_7+L_6)/2\) gives \(JK/L=1\) at those limiting roots; coprimality makes the denominators nonzero. Each of the fifteen ratio differences is therefore \(O(u^5)\), rather than \(O(u^6)\). So \(\deg P\le 180+15\cdot5=255\).
* At a root of \(L(u)\), the six roots of \(B_u\) tend to the other six simple \(L\)-roots. The defining equality \(K(r_i)L(u)=K(u)L(r_i)\) shows each \(L(r_i)\) has a simple zero (the \(K\)-values do not vanish). In the product the thirty such zero factors offset any at most fifteen poles from ratio differences. Consequently \(L(u)^{15}\) divides \(P(u)\).
* At \(u=1\), write \(B_0=B_1\) for the specialization at \(u=1\) and \(B_1'\) for the derivative with respect to \(u\) evaluated there. The exact polynomial identities are
\[
       JB_0+56L=(1-x)B_0,\qquad
       JB_1'-(1-x)B_1'-28L=(28x-55/2)B_0 .
\]
They are checked coefficientwise in both modes. The six \(B_0\)-roots are simple: \(K-49L=(x-1)B_0\) is orthogonal to \(\mathcal P_5\) under \(1-x\), so \(B_0\) is orthogonal there under \((1-x)^2\). They do not meet \(L\) by coprimality of \(K,L\). Perturbing each simple root, the displayed identities imply that its ratio is \(-56+28(u-1)+O((u-1)^2)\); equivalently they say \(H_u-(-56+28(u-1))L\) is a multiple of \(B_u\) to first order in \(u-1\). Each of the fifteen differences thus vanishes to order at least two, proving \((u-1)^{30}\mid P\).

Hence the exact residual \(Q(u)=P(u)/[L(u)^{15}(u-1)^{30}]\) has degree at most **120**. The discarded factors are outside any actual pivot because \(L(u)\ne0,\ u\ne1\). The rational data in the packet reconstruct \(Q\) by 121 exact evaluations, each using the polynomial remainder determinant itself. The residual has degree 120. It is squarefree (both modes check good prime reductions preserve that degree and are squarefree), and the 18 real simple roots are isolated by exact rational intervals. The only excluded denominators \(K,L,K-49L\) and \(u-1\) are coprime with it; the fixed-prime checks establish this over the rationals. These reductions are of a rational polynomial, never of a freely chosen real tableau clock.

## 3. Consequence for the actual clean chronology

If \(m\ge4\), at least three distinct clean rows precede the latest actual clean \(u\). The equal ratios at those three distinct simple roots of \(B_u\) make three different factors in the displayed product vanish. Near this allowed \(u\) those six roots admit analytic continuation without collision and all denominators remain nonzero. Thus \(Q\) has a zero of multiplicity at least three at \(u\), impossible since it is squarefree. This rules out \(m=4,5\).

If \(m=3\), the earlier two clean rows still force \(Q(u)=0\). There are only 18 exact real isolated possibilities for the latest clean \(u\), and any such possibility fixes \(b_s=(49-K(u)/L(u))^{-1}\). This is a necessary condition; it does not assert any of those 18 passes the remaining original physical chronology. The zero-clean \(m=0\) case is untouched.

## Replay

Fast uses FLINT rational polynomial arithmetic and matrix determinants. Direct uses standard-library fractions for the independent coefficientwise Euclidean division and Gaussian determinant. Both also check exact rational isolating intervals using SymPy and the squarefree and guard reductions. This is a written mathematical certificate plus exact replay, not a native Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
