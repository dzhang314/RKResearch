# Sharp order twelve for variable-diagonal DIRK of lower bandwidth two

Status: general mathematical proof with a finite integer coefficient certificate, independent proof/replay audit passed. No Lean compilation. This closes the remaining narrow-band entry left open by the [previous bandwidth packet](../rk-narrow-band-sharp-ceilings), using the independently proved [variable-diagonal row ceiling](../dirk-sparse-row-sharp-all-orders).

**Theorem.** Let \(R\) be a nonzero commutative unital ring. There is a lower triangular ordinary DIRK tableau of exact order \(p\), with \(a_{ij}=0\) whenever \(i-j>2\), if and only if
\[
                          1\le p\le12,\qquad p!\in R^\times .
\tag{1}
\]
There are universal coefficients in \(\mathbb Z[1/p!]\). Thus the sharp bandwidth-two DIRK ceiling is twelve, compared with nine for ERK and ten for a common nonzero diagonal. These are unrestricted-stage order ceilings within the structural class, not minimal stage numbers.

The upper bound follows from the general variable-diagonal row theorem with two strict predecessors: \((2+1)(2+2)=12\). The lower bound is chronological and needs extra work, since an arbitrary two-predecessor directed graph is not necessarily a band of width two.

## 1. Universal stage polynomials with a variable diagonal

As in the earlier bandwidth proof, for tree grade at most \(g\) consider one chronological block of \(2g+1\) stages and its last stage. Let \(X_{d,h}\), \(h=0,1,2\), denote the three allowed scalar variables at backward distance \(d\) from the last stage: \(h=0\) is its own diagonal, while \(h=1,2\) are the strict backward steps. The shift \(\mathcal S_h\) adds \(h\) to all backward distances, with \(\mathcal S_0=I\). The last-stage tree polynomials are
\[
 P_\bullet=1,\qquad
 P_t=\prod_{u\text{ at root of }t}
      \left(\sum_{h=0}^2 X_{0,h}\mathcal S_h P_u\right).
\tag{2}
\]
This is exactly the ordinary \(\Phi\) recursion: choosing \(h=0\) uses the smaller child tree's weight at the same stage, so there is no circularity. Choosing a strict step reduces chronological index. No strict path through the grade budget extends beyond distance \(2g\).

Every \(P_t\) is homogeneous of total degree equal to its tree grade in **all** its independent stage coefficient variables, including the diagonal variables. Let \(P_t^{(j)}\) be its homogeneous part of total degree \(j\) in the diagonal variables alone. We only need \(j=0,1\). For a child \(u\), the corresponding extension factors of these two degrees are
\[
 \begin{split}
 E_u^{(0)}&=\sum_{h=1}^2 X_{0,h}\mathcal S_h P_u^{(0)},\\
 E_u^{(1)}&=X_{0,0}P_u^{(0)}
                 +\sum_{h=1}^2 X_{0,h}\mathcal S_h P_u^{(1)} .
 \end{split}
\tag{3}
\]
Thus \(P_t^{(0)}\) is their all-zero-degree product, and \(P_t^{(1)}\) is the sum of products with exactly one factor of degree one. Root children are counted by occurrence, including repeated children. The first part \(P_t^{(0)}\) is precisely the earlier explicit band-two polynomial.

Encode a monomial by
\[
          \sum_{d\ge0,\ 0\le h\le2}\alpha_{d,h} B^{3d+h},
                       \qquad B=g+1.
\tag{4}
\]
Since each exponent is at most the total grade \(g\), adding monomial keys for products has no carries in base \(B\). Shifting by \(h\) multiplies the key by \(B^{3h}\); multiplying by \(X_{0,h}\) adds \(B^h\). The diagonal degree is tracked separately as in (3). The exact standalone verifier constructs these polynomials as finite maps from monomial keys to integer multiplicities; the recursion involves only additions and products of integer counts. It enumerates each unordered rooted tree by its nondecreasing list of already enumerated child indices. These are sufficient for all reviewed literal rooted trees because \(\Phi\) and the factorial are unchanged by permuting children.

The polynomial identity interpretation over arbitrary modules is the same as earlier. With coefficients in a module over a ring having \(g!\) a unit, vanishing on all evaluated banded blocks implies a polynomial identity, by the integer grid \(\{0,\ldots,g\}\) and its unit Vandermonde inverse in each variable. Conversely each polynomial coefficient vector is a scalar combination of actual stage profiles by that interpolation. Homogeneous tree grades may be separated because every monomial from a tree has its total grade.

## 2. An exact module coefficient certificate through grade eleven

We need only the following reference-profile property: for every \(0\le g\le11\), a module linear combination of grade-\(g\) trees whose polynomial (2) vanishes has
\[
                          \sum_{|t|-1=g} v_t/F_t=0 ,
\tag{5}
\]
where \(F_t=t!/|t|\) is the forest factorial and \(v_t\) are its module coefficients. The factorial \(F_t\) is an integer divisor of \(g!\). For \(g\le10\) we prove the stronger conclusion that all \(v_t\) themselves vanish. For grade eleven we do not need full injectivity.

### 2.1. Fully recoverable grades

The exact earlier bandwidth-two certificate showed coefficientwise injectivity of \(P_t^{(0)}\) through every grade at most eight, with integer pivots \(1,2\). Therefore the larger variable-diagonal polynomials are injective there as well, by restricting the diagonal variables to zero.

For grades nine and ten, first use the pure strict monomial rows. At each elimination pass, inspect the monomial coefficient rows restricted to the not-yet-recovered tree columns. A row with just one nonzero, whose integer coefficient is a paid unit, forces that one module coefficient to vanish. Remove all such columns simultaneously and repeat; the rows need not be changed by any field operations. Next include both the diagonal-degree-zero and diagonal-degree-one monomial rows and continue the same procedure. The accompanying exact recurrence replay gives:

| Grade | Trees | Recovered from degree 0 | Further recovered from degrees 0 and 1 | Unresolved |
|---:|---:|---:|---:|---:|
| 9 | 719 | 703 | 16 | 0 |
| 10 | 1842 | 1754 | 88 | 0 |
| 11 | 4766 | 4406 | 306 | 54 |

All selected integer pivots have only prime factors at most the current grade (the verifier checks this directly). Thus they are units in every paid coefficient ring. This gives full module injectivity also in grades nine and ten. In grade eleven, any actual tree identity can now have coefficients supported only on the remaining 54 columns.

The verifier implements a streamed version of singleton recovery, storing for each monomial its unique owner and coefficient if it occurs in exactly one remaining tree, and a collision flag otherwise. Its decisions use exact polynomial coefficients from (3), not a rank computation over a field. Each recovered coefficient has a literal monomial equation with no other still-unresolved terms. The same argument is valid for any module, even if it contains torsion.

### 2.2. Integer reference row certificate on the remaining 54 columns

For grade eleven and these 54 remaining trees, form the row vector
\[
           \mathbf w=(L/F_t)_{t\text{ remaining}},\qquad L=51840\mid 11!.
\tag{6}
\]
Each entry is an integer, checked in the certificate. The finite coefficient certificate consists of **53 selected monomial rows**, encoded by (4) at \(B=12\), and an integer multiplier for each. The file reference-certificate.json records the monomial keys and those signed multipliers. The verified identity is
\[
 \boxed{\quad
    \mathbf w=\sum_{(a,\lambda)\ {\rm in\ certificate}}
                  \lambda\,\bigl([X^a]P_t\bigr)_{t\text{ remaining}}.
       \quad}
\tag{7}
\]
Here \(X^a\) indicates the monomial encoded by the integer key \(a\), not a univariate power. Every selected coefficient is from diagonal degree zero or one. The verifier recomputes it directly by (3), and checks all **54 integer coordinate equalities** in (7); no division, numerical rank, or external algebra solver is involved in validating the certificate. The search that discovered (7) used integer column normal-form elimination, but the proof only needs the displayed exact combination. Its multipliers are integers, so not even additional localization denominators occur.

If \(v_t\) are the remaining module coefficients of a tree identity, then each monomial row in (7) pairs to zero with them. Hence the integer linear combination gives \(\sum_t (L/F_t)v_t=0\). The paid unit \(L\mid11!\) cancels, yielding (5). This finishes the needed reference-profile property at grade eleven. It is not necessary to classify every remaining shape identity or prove full coefficient rank.

## 3. Attainment and exactness

Let \(S=\mathbb Z[1/p!]\). Choose grade budget \(g=p-1\) for \(p=12\), or \(g=p\) for \(p<12\), so \(g\le11\) and all the needed integer units exist. Let \(V\) denote the submodule of the finite tree-coordinate module \(S^{\mathcal T_g}\) generated by all actual last-stage profiles of the banded blocks in §1.

In the quotient module \(M=S^{\mathcal T_g}/V\), use the images of the coordinate basis as the coefficients \(v_t\) of a tree identity. By definition it vanishes on every such profile. Integer-grid interpolation makes it a polynomial identity; by the homogeneous degree separation and §2, for each grade \(j\le g\) its reference polynomial coefficient \(\sum_{|t|-1=j}v_t/F_t\) is zero. Thus for any scalars \(\mu_0,\ldots,\mu_g\in S\),
\[
                        (\mu_{|t|-1}/F_t)_{t\in\mathcal T_g}\in V.
\tag{8}
\]
This is actual module membership over the paid ring, not a conclusion inferred from rank modulo primes. One can also read the finite certificate constructively: for each grade recover the selected unit-triangular coordinates, and at grade eleven use (7) for the residual reference part; then coefficient extraction on the finite integer grid expresses the resulting functional by scalar combinations of concrete banded blocks.

Take disjoint copies of a finite set of blocks realizing (8), with their combination coefficients on the output stages. Their variable diagonal entries are allowed in DIRK, and no cross-block entries occur. Concatenating them preserves global lower bandwidth two. For order twelve use \(\mu_j=1/(j+1)\) through grade eleven; all ordinary order conditions hold and the general two-predecessor DIRK ceiling excludes order thirteen. For every lower \(p\) use the same moments through \(p-1\) and \(\mu_p=0\). Then the next bush has elementary weight zero and denominator-cleared residual \(-1\), even if \((p+1)!\) is not a unit. Specializing the universal paid ring preserves the band, order conditions and exactness. This proves (1).

Together with the earlier narrow-band and row-sparsity theorems, the width-one order ceilings are \(4,6,5\) (ERK, DIRK, strict SDIRK) and the width-two ceilings are \(9,12,10\), respectively, over any ring paying the needed factorial. These statements do not extrapolate to wider bands, nor assert minimum stage counts or favorable numerical conditioning.
