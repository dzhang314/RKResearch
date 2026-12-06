# Sharp bounded-off-diagonal sparsity for a common RK diagonal

Status: general mathematical proof with independent audit §§1–5 and both exact standalone replays passed. No Lean compilation. This extends the [all-ring ERK row-sparsity theorem](../erk-sparse-row-sharp-all-orders) rather than replacing it. The same weighted moment argument has one more useful feature at its first forbidden weight: it identifies the entire boundary kernel, which permits exactly one additional order for a suitable common nonzero diagonal.

Let \(k\ge0\) bound the number of nonzero **strictly lower triangular** entries in each row, let \(D=(k+1)^2\), and let \(R\) be a nonzero commutative unital ring. A fixed-diagonal tableau is lower triangular with every diagonal entry equal to \(\gamma\in R\); \(\gamma=0\) is the explicit case, while \(\gamma\ne0\) is the strict SDIRK case.

**Theorem.**
1. Any such tableau of ordinary order at least \(D+1\) must have \(\gamma=(D+1)^{-1}\), and none has order at least \(D+2\).
2. For every fixed \(\gamma\) and paid order \(p\le D\), there is such a tableau of order at least \(p\), over every ring with \(p!\) a unit. Order \(D+1\) is attainable exactly when \((D+1)!\) is a unit and \(\gamma=(D+1)^{-1}\).
3. Allowing the nonzero common diagonal to be chosen, an ordinary strict SDIRK of **exact** order \(p\) with at most \(k\) earlier nonzeros exists iff
\[
                           p\le(k+1)^2+1,\qquad p!\in R^\times .
\tag{1}
\]
The witnesses can all have coefficients in \(\mathbb Z[1/p!]\). Thus the sharp ceiling is \((k+1)^2+1\), rather than the explicit \((k+1)^2\), in the absence of a characteristic restriction. If support is counted including the nonzero diagonal, replace \(k\) by total support minus one; the strict SDIRK ceiling for total row support \(q\ge1\) is \(q^2+1\).

These are unrestricted-stage existence statements within the respective row support classes, not optimal stage-count results.

## 1. The determinant obstruction is an affine polynomial in the common diagonal

Write \(\mathbf c=A\mathbf1\), and let
\[
  H=\left(\frac1{r+s+1}\right)_{0\le r,s\le k}.
\tag{2}
\]
All rational expressions in this section use only integers through \(D\) (or through the assumed order, when reading the output). The Cauchy formula makes \(\det H\) a unit once \(D!\) is a unit.

At each stage \(i\), the matrix
\[
 \left((A\mathbf c^{\odot(r+s)})_i-\gamma c_i^{\,r+s}\right)_{0\le r,s\le k}
\tag{3}
\]
is a sum of at most \(k\) rank-one terms, one for each strict predecessor with nonzero coefficient. Its determinant vanishes over every ring by the padded factorization in the previous sparse-row proof. Every term of this determinant is a scalar multiple of a rooted sum of bushes and extended bushes; its grade is at most \(D\). Under the exact polynomial stage profile, replacing \(A\mathbf c^{\odot j}\) by \(x^{j+1}/(j+1)\) and \(\mathbf c^{\odot j}\) by \(x^j\), (3) becomes
\[
 \left(x^{r+s}\left(\frac{x}{r+s+1}-\gamma\right)\right)_{0\le r,s\le k}.
\tag{4}
\]

We need one elementary identity for (2):
\[
                       \mathbf1^T H^{-1}\mathbf1=D.
\tag{5}
\]
Here is a denominator-paid polynomial proof, avoiding a positive definite inner product. Let \(n=k+1\), \(v=H^{-1}\mathbf1\),
\[
 P(Z)\coloneqq\prod_{j=0}^{k}(Z+j+1),\qquad
 Q(Z)\coloneqq\sum_{j=0}^{k}v_j\prod_{\ell\ne j}(Z+\ell+1).
\]
The equation \(Hv=\mathbf1\) gives \(Q(i)=P(i)\) at \(i=0,\ldots,k\), since the factors \(i+j+1\) are units. The monic polynomial \(P-Q\) has degree \(n\) and these zeros. Subtract \(\prod_{i=0}^{k}(Z-i)\) and use the unit Vandermonde determinant on \(0,\ldots,k\): the resulting polynomial of degree \(<n\) is zero. Comparing the coefficient of \(Z^{n-1}\) proves \(\sum_j v_j=\sum_{j=0}^{k}(j+1)+\sum_{i=0}^{k}i=(k+1)^2\), as claimed.

Taking the determinant of (4) factors out \(x^{k(k+1)}\) from the row and column factors. Multilinearity in the columns gives
\[
 \det(xH-\gamma\mathbf1\mathbf1^T)
  =x^{k+1}\det H-\gamma x^k\det H\,\mathbf1^T H^{-1}\mathbf1.
\]
Terms with two or more rank-one columns vanish, and the one-column terms are the adjugate readout; this identity is polynomial and involves no division by \(x\). Hence the exact reference polynomial for the determinant (3) is
\[
                     \det H\left(x^D-D\gamma x^{D-1}\right).
\tag{6}
\]
For an order-\(p\) tableau with \(p\ge D+1\), all determinant terms are paid. Their elementary weights are their exact reference integrals. Since (3) vanishes pointwise, (6) yields
\[
                    0=\det H\left(\frac1{D+1}-\gamma\right),
\tag{7}
\]
so \(\gamma=1/(D+1)\). If \(p\ge D+2\), multiply the determinant column by \(\mathbf c\); the extra rooted leaf extension is paid. The same evaluation gives
\[
 0=\det H\left(\frac1{D+2}-\frac{D\gamma}{D+1}\right)
   =\frac{\det H}{(D+2)(D+1)^2},
\tag{8}
\]
a unit, contradiction. This proves the full upper statement over arbitrary nonzero rings. It includes \(k=0\), where (3) is \(c_i-\gamma=0\).

## 2. The moment kernel at the boundary grade is exactly one generator

We strengthen §2 of the explicit sparse-row theorem. Let \(S\) be any commutative ring with \(D!\) a unit and \(M\) any \(S\)-module. For the independent moment indeterminates \(U_j\) of weight \(j+1\), the kernel of substitution
\[
                 U_j\mapsto\sum_{\alpha=1}^k a_\alpha x_\alpha^j
\tag{9}
\]
on \(M\)-coefficient polynomials of weight at most \(D\) consists precisely of
\[
                 m\,\det(U_{r+s})_{0\le r,s\le k},
                                  \qquad m\in M.
\tag{10}
\]
Here multiplication by an \(M\)-coefficient means multiplying the scalar polynomial coefficientwise. The prior theorem proved that below weight \(D\) this kernel is zero.

For completeness, in its coefficient-extraction proof, separate each ordinary homogeneous moment degree \(r\) and use
\[
 f(Y_1,\ldots,Y_r)=[a_1\cdots a_r]\,
       G_r\left(U_j=\sum_{i=1}^r a_iY_i^j\right).
\tag{11}
\]
This is an injective encoding of that degree: a moment monomial with multiplicities \(e_j\) has coefficient \(\prod e_j!\) on its distinct permutation orbit, all units. It gives a symmetric polynomial of degree at most \(D-r\). A \(k\)-atom identity makes this polynomial vanish on every grouping of the \(r\) variables into at most \(k\) groups, by substituting amplitude sums into (9). If \(r\le k\), the singleton grouping makes it zero. If \(r\ge k+2\), its degree is less than \(k(k+1)\) and the symmetric diagonal lemma of the explicit proof again makes it zero.

Only \(r=k+1\) can remain. In these \(r\) variables every pair-identification makes it and all its first partials vanish. By the same sequential monic pair-square divisibility argument,
\[
                        f=\prod_{i<j}(Y_i-Y_j)^2\,h .
\]
The scalar product is homogeneous of degree \(k(k+1)=D-r\); since \(f\) has at most this degree, \(h\) is constant in \(M\). Indeed multiplication by the product is injective (each factor is monic up to sign in a variable), and every positive homogeneous part of \(h\) would give a nonzero term of larger degree. For \(k=0,r=1\) the product is empty and this conclusion is immediate from the degree-zero budget.

Now the determinant polynomial in (10), substituted with \(r=k+1\) atoms, is the determinant of the square Vandermonde factorization \(V\operatorname{diag}(a_i)V^T\), hence equals \(\prod_i a_i\prod_{i<j}(Y_i-Y_j)^2\). Its coefficient (11) is exactly the scalar squared Vandermonde. Thus subtracting \(h\) times this determinant makes (11) vanish, and the coefficient encoding's injectivity proves (10). Conversely the rank-\(k\) factorization proves (10) is in the kernel. All steps apply to arbitrary modules, not just scalar fields or torsion-free coefficients.

## 3. The profile identity induction with a self diagonal

Fix \(\gamma\in S\) (zero allowed), and consider feasible stage profiles from finite lower triangular tableaux with common diagonal \(\gamma\) and at most \(k\) nonzero coefficients from strict predecessors per row. A collection of feasible predecessor profiles can again be used in disjoint blocks followed by one new row, now with its own coefficient \(\gamma\) on the diagonal. For the leaf the new stage value is 1. Recursively, each root child \(u\) of a tree contributes the factor
\[
              \gamma\,w_u+\sum_{\alpha=1}^k a_\alpha w_u^{(\alpha)},
\tag{12}
\]
where \(w_u\) is the weight at the new stage itself and \(w_u^{(\alpha)}\) that at the chosen predecessor. There is no circular definition: \(u\) has strictly lower grade than its parent.

For scalar coefficients and fixed predecessor values this recursion is just the actual Butcher weight. Fully expanding the self-stage factors in (12), the grade in the tree weights of any one predecessor slot is at most the original grade minus one, for a nonleaf original tree. To see this by induction, the factor from a child of grade \(h\) is either its predecessor weight (grade \(h\)) or its recursively expanded self weight (whose predecessor grade is no larger than \(h\)). The sum over root children is the original grade minus the number of those children. Rooted sums combine products in a given predecessor slot, as before. Constant factors do not cause a problem.

Let an \(M\)-coefficient linear combination of trees vanish on every feasible profile. For grade budget \(g<D\), we can prove by induction, exactly as in the explicit theorem, that it vanishes on the entire reference curve \(\phi_t(x)=x^{|t|-1}/F_t\). At grade zero use any one-stage seed of diagonal \(\gamma\) and leaf weight one. For the induction step, use the appended row (12), expand, and replace each predecessor slot by the reference curve using the previously established lower grade identity. This is legal with all other slots arbitrary because of the predecessor grade bound. The resulting scalar child recursion on independent moments is
\[
 S_\bullet(U)=1,\qquad
 S_t(U)\coloneqq\prod_{u\text{ at root of }t}
       \left(\gamma S_u(U)+F_u^{-1}U_{|u|-1}\right).
\tag{13}
\]
Its weighted degree is at most \(|t|-1\), since the self term of each child uses at most its grade and the moment factor uses its order. Under (9), these are exactly the recursively expanded stage values with the reference predecessor profiles. Therefore the module-valued linear combination of the \(S_t\) vanishes under (9), first at scalar points, then as a polynomial by the unit integer-grid interpolation lemma. For \(g<D\) its moment polynomial is zero by the prior weighted-injectivity result.

To evaluate on the desired reference curve, substitute in (13)
\[
                    U_j=x^{j+1}/(j+1)-\gamma x^j.
\tag{14}
\]
An induction on the tree gives \(S_t(U)=\phi_t(x)\), because each child factor simplifies to \(x^{|u|}/u!\). This proves the identity lemma below \(D\) for every \(\gamma\), with units only through the grade budget.

At grade budget **\(D\)**, the same induction uses only the already proved identity lemma through \(D-1\) for the predecessor slots. The moment polynomial is now a kernel element of the form (10), by §2. Substitution (14) sends its determinant to (6), by the same matrix calculation. Thus we obtain the precise boundary version:

> Under units through \(D\), every module-valued tree identity through grade \(D\) valid on all the feasible fixed-diagonal sparse profiles has, on the exact reference curve, the polynomial
> \[
>                       m\,(x^D-D\gamma x^{D-1})
> \tag{15}
> \]
> for some coefficient \(m\in M\).

Conversely (3) is an actual such identity with scalar coefficient \(\det H\), a unit. Multiplying it by any module coefficient shows that every multiple in (15) arises. In particular it is unnecessary to assert that there are no other tree identities; any additional ones have zero reference polynomial. This is the precise condition needed for ordinary RK order.

## 4. Realizable reference moment lists, and strict SDIRK attainment

Let \(S\) be any commutative ring with the relevant factorial units, \(\mathcal T_g\) the finite tree set through grade \(g\), and \(V\) the submodule of the free tree-coordinate module spanned by the feasible profiles with common diagonal \(\gamma\). Use as coefficients in §3 the standard basis images in the quotient \(M=S^{\mathcal T_g}/V\). The resulting tree combination vanishes on every feasible profile by definition.

For \(g<D\), its reference polynomial is zero. Applying a scalar linear moment assignment \(x^j\mapsto v_j\) proves that every reference-shaped list
\((v_{|t|-1}/F_t)_{t\in\mathcal T_g}\) belongs to \(V\). For \(g=D\), the reference polynomial is of the form (15). Therefore the same conclusion holds whenever
\[
                           v_D=D\gamma v_{D-1}.
\tag{16}
\]
Conversely any such list in \(V\) must satisfy (16), by applying the actual determinant identity (3) to its elementary weights and using (6) and the unit \(\det H\). This proves an exact necessary-and-sufficient boundary statement about reference moment lists, with no field assumption and no appeal to reduction modulo maximal ideals.

As before, membership in \(V\) gives a finite linear combination of actual stage profiles in finite disjoint blocks, with the coefficients as output weights at the designated stages. The blocks all have diagonal \(\gamma\), so the combined tableau does too; its row sparsity and chronological structure are preserved. This is an algebraic finite tableau, not convergence of an implicit equation iteration.

For order at least \(p\le D\), take \(g=p-1<D\) and \(v_j=1/(j+1)\). The construction works for every specified \(\gamma\) and uses units through \(p\). For order \(D+1\), take \(g=D\), all the same moment targets through \(D\), and \(\gamma=1/(D+1)\). Equation (16) holds, because \(D v_{D-1}=1\). All ordinary order equations are inherited exactly, and (8) excludes the next order.

For exact orders with a freely chosen nonzero common diagonal, choose the universal coefficients over \(\mathbb Z[1/p!]\):
- If \(p<D\), set \(\gamma=1\), \(g=p\), the correct moments through \(p-1\), and \(v_p=0\). The next bush residual is \(-1\).
- If \(p=D\), again set \(\gamma=1\), \(g=D\). Use the correct moments through \(D-1\) and \(v_D=1\), so (16) holds. The next bush residual is \((D+1)v_D-1=D\), a unit. Thus it fails even if \((D+1)!\) is not a unit.
- If \(p=D+1\), choose \(\gamma=1/(D+1)\), as above; exactness follows from the upper ceiling.

These cases include \(k=0,D=1\): the single-stage implicit Euler and midpoint realize exact orders one and two. All nonzero rings admitting the paid factorial receive the respective universal tableaux by specialization, and their displayed diagonal is a unit, in particular nonzero. This proves every claimed exact-order existence.

The fixed-\(\gamma\) statement only claims order at least \(p\) for \(p\le D\); exact order \(D\) with the special prescribed \(\gamma=1/(D+1)\) is not needed for (1). For other prescribed \(\gamma\), the moment choice \(v_D=\gamma\) gives exact order \(D\) whenever \((D+1)\gamma-1\ne0\). Uniform lower-order constructions can also be made over the polynomial ring \(\mathbb Z[1/p!][\gamma]\) before specializing the chosen diagonal.

## 5. Structural interpretation and scope

The finite-stage construction of the explicit proof carries over verbatim to the dependency tree with the added common diagonal at every vertex. Depth truncation is still exact through its grade: a strict predecessor extension decreases the child grade, and same-vertex extensions are handled by recursion on that smaller child. The profile polynomials in the strict edge coefficients have degree at most the grade, so the same finite integer grid generates the module span over the paid ring. This gives loose explicit finite search bounds, not small efficient methods.

For a common nonzero diagonal, the sole boundary reference obstruction is not zero as a polynomial. The diagonal shifts its degree-\(D\) obstruction by exactly the degree-\((D-1)\) term needed to make one more integrated order condition possible, at the uniquely forced diagonal. The next clock multiplication destroys that cancellation, giving the sharp ceiling. This explains the difference of one order without any real positivity or case-by-case tableau chart.

Ordinary DIRK with at most \(k\) **total** nonzero entries per row has the explicit ceiling \((k+1)^2\), since the upper determinant applies to any tableau and the attaining explicit tableaux belong to DIRK. The present higher ceiling is for a **common** diagonal with a bound on the strict predecessor count. No sharp result is asserted here for DIRK with varying diagonals and a bound only on strict predecessors. Nor do these constructions impose stability regions, positivity, or a low-storage implementation.
