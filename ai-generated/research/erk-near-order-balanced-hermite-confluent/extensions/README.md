# Addendum: the general constructive exponent improves to 2/(p−4)

Retain the coefficient cap \(M\) and maximum factorial-normalized residual \(\delta\) from the [balanced Hermite construction](../README.md).

**Theorem.** For every \(p\ge5\), real explicit \(p\)-stage tableaux with rational coefficients can attain
\[
                          \boxed{\delta=O_p(R^{-2/(p-4)})}
                              \qquad(M\le R, R\to\infty).     \tag{1}
\]
More precisely the families below satisfy the following parameter scales:

- For even \(p=2r+2\), \(\delta=\Theta_p(h)\), \(M=\Theta_p(h^{-(r-1)})\).
- For odd \(p=2r+1\), \(\delta=\Theta_p(h^2)\), \(M=\Theta_p(h^{-(2r-3)})\).

This strengthens the previous general construction at every \(p\ge8\). It obtains the known sharp exponent at five and six and the established two-thirds construction rate at seven by a common argument. No ordinary stage minimum changes. For \(p\ge9\), the previously proved parity-mask upper exponent \(1/\lfloor(p-5)/2\rfloor\) differs from (1) by only one half (odd \(p\)) or one (even \(p\)) in reciprocal exponents.

The even-order construction separates a second singleton from the final Hermite block. The odd-order construction uses two first-order deformations of the same exact balanced limit, one obtained by a reflected weighted adjoint. Their simultaneous lift allows the last head clock and first tail clock to move on scale \(h\), while all other coalescing clocks move on scale \(h^2\).

## 1. A one-node deformation of the final block

Use integers \(r,s\) with \(p=r+s+1\), \(2\le s\le r+1\), as in the base construction. Keep the origin block of length \(r\), a scalar middle clock \(a\), and replace the final block by
\[
              \mathbb Q[Z]/\bigl(Z^{s-1}(Z-d+1)\bigr),
                 \qquad\text{clock }1+Z .
]
Its ordered Newton basis is \(1\) followed by \((Z-d+1)Z^{j-1}\) for \(1\le j<s\). The associated node list is \(d,1,\ldots,1\). At \(d=1\) this recovers the monomial basis of the base construction. We take \(a\notin\{0,1,d\}\) and \(d\ne0\).

The clock multiplication matrix \(C\) in the final block has diagonal \((d,1,\ldots,1)\) and unit subdiagonal. Define \(\mathbf b\) by integrating the unique Hermite interpolating polynomial of degree less than \(p\), exactly as before. Thus \(B(p)\) holds.

We will construct a strictly lower triangular \(A\) satisfying
\[
         C(r),\qquad D(s-1),\qquad
         \left(\mathbf b^TC^{s-1}A-\frac1s\mathbf b^T(I-C^s)\right)
                          \mathbf c^r=0.                        \tag{2}
\]
The additional scalar condition is weaker than \(D(s)\), and is exactly what will be needed for order \(p\).

We first give the linear construction when the two coefficient matrices below are invertible; both parameter choices actually used will be justified immediately. Let \(\rho_j(k)\) be the final-block entry \(j\) of \(\mathbf b^TC^{k-1}\), indexed locally from \(0\) to \(s-1\). For \(j\ge1\), the suffix multiplication matrix is the unit shift plus identity, so these entries are the same polynomials
\[
                   \rho_j(k)=\sum_{i=j}^{s-1}b_i^{\rm tail}
                                               \binom{k-1}{i-j}
]
as in the base proof. If the highest tail coefficient is nonzero, the entries with \(j\ge1\) span degrees zero through \(s-2\).

* Solve all \(D(k)\) equations in final-block columns \(j\ge1\), using the polynomial basis exactly as in the base construction. These equations are valid for every \(k\ge1\).
* In final-block column zero, solve only \(D(k)\) for \(k=1,\ldots,s-1\). There are \(s-1\) unknown lower entries and their polynomial basis is invertible on these integers. Denote the remaining \(D(s)\) defect in this column by \(\ell_0\).
* In the middle column there are \(s\) allowed lower entries. Solve the \(s\) equations using rows \(\rho_j(k)\), \(0\le j<s\), \(1\le k\le s\). For \(k<s\), impose \(D(k)\) exactly. For \(k=s\), instead prescribe the defect in the middle column to be \(\ell_{\rm mid}=-\ell_0 d^r/a^r\).

Now use \(C(r)\) to determine the head columns as in equation (8) of the base proof. They are strictly lower triangular and automatic compatibility establishes the missing \(D(s-1)\) equations on the head. For the last pairing in (2), the head restriction of \(\mathbf c^r\) is zero, its middle coordinate equals \(a^r\), and the zeroth coordinate in the final block equals \(d^r\). All higher final-block \(D(s)\) defects vanish. Thus their evaluated sum is
\(\ell_{\rm mid}a^r+\ell_0d^r=0\), as required.

There are two useful choices.

**Separated singleton, \(a=-1,d=2\).** The final algebra is isomorphic to a singleton at \(d\) followed by a block of length \(s-1\) at one. The change from its combined Newton basis to this direct-product basis is lower triangular: the singleton row evaluates the constant coefficient, and the local coefficient rows at one use
\((Z-d+1)Z^{j-1}=Z^j-(d-1)Z^{j-1}\).
Their consecutive diagonal entries are \(-(d-1)\ne0\). Consequently the transformed matrix remains strictly lower triangular.

The singleton quadrature weight at \(d\) and the highest final coefficient in the separate block are the integrals of
\[
 \frac{t^r(t-a)(t-1)^{s-1}}{d^r(d-a)(d-1)^{s-1}},
       \qquad
 \frac{t^r(t-a)(t-d)(t-1)^{s-2}}{(1-a)(1-d)} ,
]
respectively. Both integrands have fixed, nonzero sign in the open interval \((0,1)\) for \(a=-1,d=2\). Thus both weights are nonzero, and the highest coefficient in the combined Newton basis is also nonzero (it is \(-(d-1)\) times the separate highest final coefficient). This justifies the first two linear solves. For the middle-column square system, in the separated basis the row functions are one nonzero multiple of \(d^{k-1}\) and a polynomial basis of degrees zero through \(s-2\). Their values at \(k=1,\ldots,s\) are independent: the \((s-1)\)-st finite difference of \(d^{k-1}\) is \((d-1)^{s-1}\ne0\), whereas it kills every polynomial of degree \(s-2\). This justifies the remaining solve.

**Infinitesimal singleton, \(d=1+h\).** Choose \(a=1/4\) or \(3/4\), and in this case use \(r=s\). All matrices in the construction are rational functions of \(h\) regular at zero. For the quadrature and both square solves this follows from invertibility at zero, already proved in the base construction: at \(h=0\) the full final-block row functions (5) span degrees zero through \(s-1\), since the highest tail weight is nonzero. (Neither chosen \(a\) equals \((r+1)/(2r+1)\).) At zero the remaining \(\ell_0\) defect vanishes by the polynomial identity in (6) of that proof; hence the constructed matrix at zero is precisely the unique base matrix satisfying \(C(r),D(s)\). The rational functions are thus well defined for small \(h\), with their first-order derivatives obtainable from ordinary rational linear systems.

### Order under the modified simplifying conditions

The proof in Section 3 of the base construction still applies. The only additional point is when the unique large root child has order \(m>r\) and the other children have total order \(q=s-1\), so that \(D(s)\) would be used. Since the total order is at most \(p=r+s+1\), necessarily \(m=r+1\). Assumption \(C(r)\) gives this child's exact weight vector \(\boldsymbol\Phi_u=(m/u!)\mathbf c^r\). The last scalar pairing in (2) is precisely \(D(s)\) evaluated on that vector. All other cases use \(D(s-1)\) or the exact low-order stage weights. The same induction on order and largest root-child order therefore proves exact order \(p\) in the deformed algebra.

## 2. Even orders: two equally sized endpoint groups

Let \(p=2r+2\), \(s=r+1\), and choose the separated singleton construction from Section 1. The algebra is now a product with endpoint multiplicities \(r,r\), and two distinct singleton clocks \(-1,2\). Its rational strictly lower matrix has every order weight through \(p\) exact.

Split both endpoint groups into uniformly spaced nodes, at
\[
            (0,h,\ldots,(r-1)h,\ -1,\ 2,                                      1,1+h,\ldots,1+(r-1)h).
\]
Use the blockwise ordinary Newton evaluation matrix and the similarity/output transfer of equation (11) in the base construction. Its inverse has pole order at most \(r-1\), and the transported multiplication constants tend coefficientwise to those of the exact limiting algebra with error \(O(h)\). This gives rational ordinary explicit tableaux with \(M=O(h^{-(r-1)})\), \(\delta=O(h)\). The highest tail quadrature coefficient is nonzero by the fixed-sign integral above, so the final physical weight has pole exactly \(r-1\). And the tall-clock identity applied to clock \(2\) and its second successor \(1+h\) gives \(\delta=\Omega(h)\). This proves the asserted even-order scale.

## 3. Odd orders: a reflected adjoint gives the other first-order deformation

Let \(p=2r+1\), with \(r\ge2\). Take the infinitesimal-singleton family of Section 1 with middle clock \(a=1/4\); it is an exact-order-\(p\) algebra family and has only the first tail node moving: \(d=1+h\). We need a second family in which only the last head node moves. For this, start with the same construction with middle clock \(1-a=3/4\).

Use the symmetric bilinear pairing on its algebra
\[
                           \langle x,y\rangle=\mathbf b^T(xy).
\tag{3}
\]
It is nondegenerate near \(h=0\). At zero it is block diagonal; in either local monomial block it has entries \(G_{ij}=b_{i+j}\) if \(i+j<r\), and zero otherwise, with nonzero antidiagonal coefficient of highest degree. The head highest coefficient is nonzero because its defining integral, up to nonzero scalar, is \(\int t^{r-1}(t-a')(1-t)^r dt\) with \(a'=3/4\ne r/p\). The final highest coefficient is nonzero since \(a'\ne(r+1)/p\). The middle coefficient is the nonzero fixed-sign integral of its cardinal polynomial. Thus all blocks are nondegenerate at zero. The Gram matrix depends analytically on \(h\), so its inverse does too. Define
\[
                           A^*=G^{-1}A^T G .
\]

**Explicitness after reversing the Newton ordering.** This is essential: an arbitrary coordinate similarity of an ordinary tableau would not preserve explicitness. In the original ordering, let \(F_j\) be the span of coordinates from position \(j\) onward, using zero-based indices. Strict lower triangularity is equivalent to \(A F_j\subseteq F_{j+1}\). Within a local Newton block, the suffix subspace beginning at position \(l\) consists of polynomial classes divisible by the prefix product of the first \(l\) node factors. Multiplying by a class divisible by the complementary suffix product gives zero modulo the full defining polynomial. These two subspaces have complementary dimensions, so nondegeneracy of (3) identifies the latter subspace with the orthogonal complement of the former. Across complete blocks the statement holds by the block diagonal pairing. Consequently \(F_j^\perp\) is exactly the suffix flag of dimension \(j\) in the **reversed block order and reversed node order within each block**. This argument also covers repeated nodes, with factors counted according to multiplicity.

Adjointness gives \(A^* F_{j+1}^\perp\subseteq F_j^\perp\), hence \(A^*\) is strictly lower triangular in that reversed Newton basis. Reflecting the variable by \(t\mapsto1-t\) sends these reversed nodes to the desired reflected nodes. The basis change is analytic and invertible even at zero, since it consists of monic Newton polynomials (up to the unit signs \((-1)^j\)) and a block permutation. We regard \(A^*\) and \(\mathbf b\) henceforth in this reflected basis.

Write \(\widetilde{\mathbf c}=1-\mathbf c\). The original \(D(1)\) is exact by (2), so \(A^*\mathbf1=1-\mathbf c\) by nondegeneracy of the pairing. Thus \(\widetilde{\mathbf c}\) really is the new clock. The original \(B(p)\) also gives the same exact moments of the reflected clock.

For any polynomial of degree below the indicated bounds, the original \(C(r)\) integrates from zero to \(\mathbf c\), and \(D(r-1)\), by adjointness, means \(A^*\) integrates from \(\mathbf c\) to one. Applying these statements to powers of \(1-\mathbf c\) proves that the reflected tableau has \(C(r-1),D(r)\). Define its only missing next stage-order defect by
\[
                     \mathbf Q=A^*\widetilde{\mathbf c}^{r-1}
                                  -\widetilde{\mathbf c}^r/r .
\]
It is \(O(h)\), because at zero the base method satisfies the full symmetric assumptions. The original last pairing in (2) gives
\(\mathbf b^T\mathbf c^r\mathbf Q=0\): indeed expansion of
\((1-\mathbf c)^{r-1}\) shows that \(\mathbf Q\) equals \((-1)^{r-1}\) times the vector representing the original \(D(r)\) defect under (3). In addition, the reflected \(D(r)\) and \(B(p)\) give
\[
              \mathbf b^T\widetilde{\mathbf c}^{j}\mathbf Q=0
                                         \qquad(0\le j\le r-1),
]
directly from \(D(j+1)\) evaluated on \(\widetilde{\mathbf c}^{r-1}\). Expanding \(\mathbf c^r=(1-\widetilde{\mathbf c})^r\) in the original extra pairing gives the remaining equality at \(j=r\). Hence
\[
                \mathbf b^T\widetilde{\mathbf c}^{j}\mathbf Q=0
                                         \qquad(0\le j\le r).
\tag{4}
\]

**First-order order proof for the reflected family.** We claim all its elementary-weight residuals through \(p=2r+1\) are \(O(h^2)\). Assumption \(C(r-1)\) makes the stage weight exact for every tree of order at most \(r\). If all children of a root have order at most \(r\), their extensions are exact polynomial powers except those children of order exactly \(r\), whose extended weight has the additional term proportional to \(\mathbf Q\). In the product at the root, all linear terms in \(\mathbf Q\) are annihilated on output by (4): the other children have total order at most \(p-1-r=r\). Terms containing two or more such factors are \(O(h^2)\) since \(\mathbf Q=O(h)\) and the algebra structure constants are bounded. The polynomial contribution is exact by \(B(p)\). Otherwise there is a unique child of order at least \(r+1\), and its other children have total order at most \(r-1\). They have exact extended weights. Transfer its contribution by \(D(q+1)\) with \(q+1\le r\) as in the base proof, and use the same induction on order and largest root-child order, now modulo \(h^2\). This proves the claim.

The reflected family therefore has middle clock \(a=1/4\), head node list \(0,\ldots,0,-h\), and unchanged final block at one. Its first-order effect is localized in the head multiplication algebra.

## 4. Combine the two odd-order deformations

At zero the direct tail-moving family and the reflected head-moving family have the same limiting rational matrix and row, denoted \(A_0,\mathbf b_0\): both satisfy \(C(r),D(r),B(p)\), and these determine the unique strictly lower matrix by the base linear construction.

Let \(A_1,\mathbf b_1\) be the sums of their respective first derivatives at zero. Define
\[
                   \widehat A(h)=A_0+h A_1,
                     \qquad\widehat{\mathbf b}(h)=\mathbf b_0+h\mathbf b_1.
\]
Use the algebra with **both** head and tail deformations: head node list \(0,\ldots,0,-h\), middle clock \(a\), final node list \(1+h,1,\ldots,1\). To first order its multiplication structure constants are the sum of the two separate variations, because the head and final blocks are independent factors. Each rooted-tree weight is a polynomial expression in the matrix, row and multiplication structure constants. Its first derivative at the common base is linear in these variations. The tail-moving family is exact by Section 1, and the reflected head-moving family has residuals \(O(h^2)\) by Section 3. Thus for the simultaneous deformation every first-order residual also vanishes.

Finally separate the repeated nodes at scale \(h^2\). The physical clock list is
\[
  \bigl(0,h^2,\ldots,(r-2)h^2,-h,\ a,                         1+h,1,1+h^2,\ldots,1+(r-2)h^2\bigr).
\tag{5}
\]
Use the blockwise Newton evaluation matrix \(T(h)\) at these nodes and the ordinary explicit tableau
\[
                  A(h)=T(h)\widehat A(h)T(h)^{-1},\qquad
        \mathbf b(h)^T=\widehat{\mathbf b}(h)^T T(h)^{-1}.
\]
For the clock in a Newton block the only nonzero coefficients are its first node (constant coordinate) and one (linear coordinate), so the row sums are exactly (5): these coordinate vectors depend linearly on \(h\) and agree with those of \(\widehat A(h)\mathbf1\). The basis transfer is lower triangular and all nodes are distinct for sufficiently small positive rational \(h\). The multiplication constants are polynomial in the local nodes; changing repeated nodes by \(O(h^2)\) does not affect their constant or first-order terms. Therefore the ordinary residual is \(O_p(h^2)\).

For the coefficient scale, the inverse of a block evaluation matrix can be bounded by the coefficients of its Lagrange cardinal polynomials in the Newton basis. A fast node has \(r-2\) separations of order \(h^2\) within its fast group, and one of order \(h\) to the slow node. The corresponding denominator has order \(h^{2r-3}\). At the slow node the denominator has order \(h^{r-1}\), which is no worse. The polynomial numerator coefficients and the monic change of basis into Newton coefficients are bounded. Consequently \(T^{-1}=O_p(h^{-(2r-3)})\). The final physical output weight achieves this scale: its numerator is the final transformed coefficient, tending to the nonzero highest weight of the base method, and its denominator is the product of the fast final node's differences to all earlier nodes in that block. Thus \(M=\Theta_p(h^{-(2r-3)})\).

The tall-clock identity evaluated at the last head clock \(-h\) and its second successor \(1+h\) gives \(\delta=\Omega_p(h^2)\). This proves the asserted odd-order scale and completes the universal constructive bound (1).

## Exact replay and scope

Run `python -B verify.py` in this addendum, with the base verification script in the parent directory. The even-order construction checks all simplifying equations, the extra pairing and cardinal weights exactly for \(p=6,8,\ldots,20\), and all limiting tree weights for \(p\le10\). The odd-order replay computes the rational first-order tail solve, the reflected Gram and basis derivatives, their common base and explicit clock constraints for \(p=5,7,\ldots,19\). It checks every constant and linear elementary weight for \(p\le11\). Ordinary rational tableaux at nonzero parameters are replayed through orders eight–eleven. The proof treats all orders, not just the finite replay range. It is not a Lean-native formalization, a practical numerical-stability recommendation, or a claim that the general rates are sharp.

Independent review: the benchmark research lane checked the proof, including both parity constructions, reflected adjoint and first-order odd lift. Root independently replayed the exact arithmetic.
