# A strict dimension bound for low-degree RK defects

Let \(K\) be a field of characteristic zero, and let \((A,\mathbf b)\) be an \(s\)-stage Runge–Kutta tableau of ordinary order at least \(2r\), with \(r\ge3\), \(A\) lower triangular, and every physical output weight nonzero. Write \(\mathbf c=A\mathbf1\) and \(C=\operatorname{diag}(\mathbf c)\). The degree of a rooted tree here is its number of vertices minus one. The degree-through-\(k\) defect space is the span of the Butcher weight vectors of homogeneous formal tree combinations of degree at most \(k\) whose exact monomial profile vanishes. Denote this space by \(K_k\); the subscript distinguishes it from the coefficient field.

**Result.** If \(t=\dim K_{r-1}\), then \(s\ge r+2t+1\). For an order-eight strictly singly diagonally implicit tableau with at most ten stages, this forces two exact identities on its physical rows. The proofs below do not use positivity or a bound on dependency depth.

## Exclude equality in the isotropic dimension bound

The intermediate goal is to rule out \(s=r+2t\). At equality, the order conditions force the defect space to be invariant, so that the quotient must have two incompatible stage order identities.

Define a symmetric bilinear form on stage vectors by
\[
  \langle\mathbf v,\mathbf w\rangle
      \coloneqq \mathbf b^{\mathsf T}(\mathbf v\odot\mathbf w).
  \tag{1}
\]
The form is nondegenerate because no physical \(b_i\) vanishes. On the span of \(\mathbf1,\mathbf c,\ldots,\mathbf c^{\odot(r-1)}\) the Gram matrix has entries \(1/(i+j+1)\), for \(0\le i,j<r\). Its Cauchy determinant is nonzero: the two Vandermonde numerators contain only nonzero differences of indices, and the denominators are nonzero. Thus this span is nondegenerate of dimension \(r\). Rooted sums give all its pairings with \(K_{r-1}\) as zero, and give all pairings inside \(K_{r-1}\) as zero. Indeed, the degrees add and the exact profile of a rooted sum is the product of the two exact profiles. It follows that \(K_{r-1}\) is totally isotropic in a nondegenerate space of dimension \(s-r\), so \(2t\le s-r\).

Suppose equality holds. Pairing \(K_r\) with \(K_{r-1}\) or with the \(r\) polynomial vectors still costs at most \(2r-1\) in degree. These pairings therefore also vanish. The orthogonal complement of the sum of the polynomial span and \(K_{r-1}\) has dimension \(s-r-t=t\) and contains \(K_{r-1}\). Thus \(K_r=K_{r-1}\). Extension and rooted sum with \([\bullet]\) multiply a weight vector by \(A\) and \(C\), respectively. Both send a zero profile of degree at most \(r-1\) to a zero profile of degree at most \(r\). Therefore \(A\) and \(C\) preserve \(K_{r-1}\).

Take the quotient by this invariant defect space. The images of the trailing coordinate subspaces form a common invariant flag; consecutive dimensions fall by at most one, so deleting repetitions gives a complete flag. The induced \(C\) is diagonalizable: it is annihilated by the product of the distinct linear factors from the diagonal entries of \(C\). Each flag subspace is a direct sum of its intersections with the eigenspaces, so one can choose a flag-adapted eigenbasis. In the order corresponding to trailing subspaces, the induced \(A\) is lower triangular and the induced \(C\) is diagonal.

The images of \(A\mathbf c-\mathbf c^{\odot2}/2\) and \(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) vanish, because they are defects of degree two and three. The image of \(\mathbf c\) is nonzero since \(\mathbf b^{\mathsf T}\) kills \(K_{r-1}\) but \(\mathbf b^{\mathsf T}\mathbf c=1/2\). At its first nonzero coordinate in the quotient basis, let \(\mu\) be the eigenvalue of \(C\). Since \(\mathbf c=C\mathbf1\), we have \(\mu\ne0\). The two zero-defect identities force the corresponding diagonal entry of the induced \(A\) to be both \(\mu/2\) and \(\mu/3\), which is impossible. This proves strictness. The same proof applies in characteristic greater than \(2r\), where the relevant factorials and the Cauchy determinant are units. Over ordered fields, the Hilbert form on the polynomial span is positive, so the argument also gives at least \(r+t\) positive and \(t\) negative \(b_i\).

## Order eight: two pivot coordinates force two row identities

Assume now order at least eight, \(s\le10\), and a common nonzero diagonal \(\gamma\). Define
\[
 \begin{split}
 N&\coloneqq A-\gamma I,\\
 \mathbf d&\coloneqq A\mathbf c-\mathbf c^{\odot2}/2,\qquad
 \mathbf e\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3 .
 \end{split}
 \tag{2}
\]
The dimension bound gives \(\dim K_3\le2\). We use two coordinates to show that \(\mathbf d,N\mathbf d\) form a basis and thus that vanishing on those two coordinates suffices for any degree-through-three defect to vanish.

The first stage has \(d_1=\gamma^2/2\) and \((N\mathbf d)_1=0\). There is a first stage \(j\) with \(c_j\ne\gamma\): otherwise the first three moment identities would give \(\gamma=1/2\) and \(\gamma^2=1/3\). For \(i<j\), all of row \(i\)'s possible input clocks equal \(\gamma\), so \(d_i=\gamma^2/2\). The row sum of \(N\) at \(j\) gives
\[
 (N\mathbf d)_j=\gamma^2(c_j-\gamma)/2,\qquad
 d_j=2\gamma c_j-\gamma^2-c_j^2/2.
\]
Thus the two defects \(\mathbf d,N\mathbf d\) are independent, and \(K_3=\operatorname{span}(\mathbf d,N\mathbf d)\).

The defect \((C-\gamma I)\mathbf d\) has zero first coordinate, so it is a multiple of \(N\mathbf d\). Its \(j\)-th coordinate determines the multiplier:
\[
 (C-\gamma I)\mathbf d=(4u-2-u^2)N\mathbf d,\qquad u=c_j/\gamma.
\]
For the parameter-free identity consider the degree-through-three defect \(3\mathbf e-2(A+C)\mathbf d\). Its first coordinate vanishes. At \(j\), the equality follows from \(e_j=\gamma c_j^2+\gamma^2(c_j-\gamma)-c_j^3/3\) and \((A\mathbf d)_j=\gamma d_j+(N\mathbf d)_j\). Both pivot coordinates thus vanish. Expanding the resulting vector equality yields
\[
                  2A\mathbf c^{\odot2}=A^2\mathbf c+CA\mathbf c.
\]
At any vertex of height one in the strict dependency graph, all strict predecessors have clock \(\gamma\) and defect value \(\gamma^2/2\). The same computation applies whenever this vertex's clock differs from \(\gamma\). Thus two such vertices with distinct non-\(\gamma\) clocks must have their clocks sum to \(4\gamma\), by subtracting their two quadratic formulas for the common multiplier.


Put \(\mathbf h\coloneqq\mathbf c-\gamma\mathbf1=N\mathbf1\). Expanding the same parameter-free identity gives
\[
  2N(\mathbf h^{\odot2})=N^2\mathbf h+\mathbf h\odot(N\mathbf h).
  \tag{3}
\]
For example, suppose graph heights zero and one each have one stage. The height-one stage \(j\) then has \(h_j\ne0\). Every height-two stage \(i\) has a nonzero strict entry \(N_{ij}\) from this unique height-one stage. Other strict predecessors have height zero and \(h=0\); also \((N^2\mathbf h)_i=(N^3\mathbf1)_i=0\). Equation (3) gives \(2N_{ij}h_j^2=h_iN_{ij}h_j\), hence \(c_i=2c_j-\gamma\). At depth seven and width ten, the separate [two-distinct-doubleton result](../sdirk-eight-depth-seven-two-distinct-interior-doubletons/README.md) requires different clocks in each doubleton. Under full output support, a singleton at height one therefore forces a singleton at height two as well.

## Scope and replay

This uses **nonzero individual output weights at all physical stages**. It does not follow merely from every stage being an ancestor of a nonzero output. With silent output weights the projected degree-three defect rank is still at most two when \(s\le10\), by the non-strict dimension bound on the weighted coordinates. That statement does not imply the two literal identities.

The argument above establishes the rank and row statements in ordinary mathematics. [FirstDeparture.lean](FirstDeparture.lean) checks the integer polynomial identities used at the first departure and in the height-one test; the quotient and tableau transport are not claimed as native Lean theorems. Check the arithmetic with `lean FirstDeparture.lean`.
