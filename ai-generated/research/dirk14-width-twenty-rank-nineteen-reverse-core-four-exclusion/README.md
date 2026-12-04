# Rank nineteen cannot have a four-dimensional invariant adjoint core

**Theorem (real, scoped).** In an original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen with actual ranks \((e_6,e_7,e_{11})=(13,14,19)\), the maximal clock-invariant subspace \(U_r\) of \(M_6=\operatorname{Ann}E_7\) has dimension at most three. This covers the entire rank-four case, without specifying the terminal clock or the signs or multiplicities of ordinary weights. Moreover, if the invariant core has dimension three and \(M_4\) is invariant, then the forward invariant core has dimension three and its weighted moving coupling is nonzero. The real overall DIRK14 interval remains 20–21.

Here grade is rooted tree size minus one and \(M_j=\operatorname{Ann}E_{13-j}\). Work in reversed physical order with \(Y=I-C\), \(N=A^{\mathsf T}\) with indices reversed, and \(v=b\) reversed.

## 1. A rank-one projected scalar error cannot pass two physical pivots

Let \(U\) be an actual clock-invariant adjoint subspace annihilating summation. Eliminate its earliest pivots separately in each numerical clock block. With \(\pi,E\) denoting reduction and zero reinsertion, \(Q=I-E\pi\) is the clock-commuting projection onto \(U\). This is a causal linear test; it is not a claim to obtain a smaller order-fourteen tableau. Use \(N'=\pi NE\), \(Y'\pi=\pi Y\), and \(v'=\pi v\). For every retained scalar moment the sum is unchanged: \(Q\) acts locally and its image has zero sum on each clock.

Suppose the actual primitive errors \(N(vP)-vJP\) are in \(U\) for \(\deg P\le m\), where \(J\) is integration from zero. Suppose also \(\operatorname{rank}(\pi N|_U)\le1\). Then
\[
              N'(v'P)-v'JP=-\pi NQ(vP).                          \tag{1}
\]
In particular the projected primitive is exact for every \(P\) in a single linear subspace of \(\mathcal P_m\) of codimension at most one. This follows from the rank of the entire error map in (1), not the degree of an individual error.

The first two distinct nonzero retained live clocks \(a,b\) exist if the scalar moments through degree four are exact. Otherwise the nonzero polynomial \(X^2(X-c)^2\), for the only possible nonzero live clock \(c\), would have zero quadrature and strictly positive integral. A live clock is a label where some actual \(v_i'\ne0\). Let the witnesses be their *first* live physical rows. Before the witness of \(b\) every live input has label \(0,a\), or \(b\) itself at that witness; no sorting by numerical value is assumed.

Take \(e=1\) if \(m=4\); if no weighted origin precedes or occurs at either witness, one may instead take \(e=0,m=3\). In either case the two-dimensional space
\[
                     X^e(X-a)(X-b)\mathcal P_1(X)
\]
contains a nonzero \(P\) in the exact kernel of (1). At both physical witnesses every preceding or diagonal input of \(v'P\) vanishes, including clocks zero in the anchored case. Causality and exactness therefore force \(JP(a)=JP(b)=0\). But the determinant of these two integral functionals on the basis \(X^e(X-a)(X-b)\), \(X^{e+1}(X-a)(X-b)\) is
\[
 \det\begin{pmatrix}
 \displaystyle\int_0^a X^e(X-a)(X-b)\,dX&
 \displaystyle\int_0^a X^{e+1}(X-a)(X-b)\,dX\\
 \displaystyle\int_0^b X^e(X-a)(X-b)\,dX&
 \displaystyle\int_0^b X^{e+1}(X-a)(X-b)\,dX
 \end{pmatrix}
 =
 \begin{cases}
 a^2b^2(a-b)^3/24,&e=0,\\
 a^3b^3(a-b)^3/120,&e=1 .
 \end{cases}                                                     \tag{2}
\]
These formulas are ordinary integrations of monomials; the determinant is nonzero for distinct nonzero \(a,b\), of either sign. This is the rank-one obstruction. Its anchored version does not require Gaussian pools or a restriction on raw origin weights.

## 2. Apply the true incoming rank at the Gaussian reverse edge

Suppose \(k=\dim U_r=4\) in the stated original ranks. The [paid forward and reverse core theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#3-the-k4-e1119-edge-has-its-double-gain-at-the-first-forward-step) proves that the double adjoint gain is \(M_5\to M_6\), and that \(M_5=U_r\), \(\dim M_4=3\). Crucially, the genuine advance satisfies \(N M_4\subset M_5=U_r\). Thus the projection of \(N|_{U_r}\) kills the actual three-dimensional subspace \(M_4\), so it has rank at most one. This uses the incoming \(M_4\) rank even though the outgoing step from \(M_5\) is double.

For \(P\) of degree at most four, its original scalar primitive discrepancy is a linear combination of \(D_1,\ldots,D_5\) in \(M_5=U_r\). The hypotheses of §1 with \(m=4\) are therefore satisfied. Apply the anchored determinant in (2). It is impossible. Together with the old rank bound \(k\le4\), this proves \(k\le3\) and eliminates the entire former four-dimensional Gaussian edge, including both of its clock counts.

## 3. A smaller consequence when \(M_4\) is invariant

Suppose \(k=3\) and \(M_4\) is invariant. Its true dimension is at least three, so \(M_4=U_r\) and \(\dim M_3=2\) by strict earlier gains. Now \(NM_3\subset M_4=U_r\), making the projected \(N|_{U_r}\) rank at most one again. The original scalar primitive discrepancies for inputs of degree at most three belong to \(M_4=U_r\).

If the weighted moving coupling is zero, the [original coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) says all non-Gaussian raw weights lie in their local invariant core. After projection they vanish. Thus all weighted projected clocks are proper Gaussian clocks, with no weighted origin. Use the unanchored \(m=3\) version of §1 to exclude this case. The same coupling theorem forces zero coupling whenever \(k\) exceeds the forward invariant dimension \(z_f\); its bound \(z_f\le3\) therefore leaves only \(z_f=3\) with nonzero coupling if \(M_4\) is invariant.

## Replay

The two modes check the exact monomial determinants and independent signed controls of the causal weight projection. The written argument supplies the rank-one error map from the genuine grade and incoming rank. No end-to-end Lean theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
