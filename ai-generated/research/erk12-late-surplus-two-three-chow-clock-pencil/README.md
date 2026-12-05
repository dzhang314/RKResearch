# A twisted-cubic test independent of the tenth clock

**Theorem.** For the real nineteen-stage ERK12 full-spread one-adjoint-escape chart with head lengths \((2,3)\), the first three inlet coordinates \((z,r,t)=(c_6/c_3,c_8/c_3,c_3)\) satisfy a primitive, irreducible integer polynomial of multidegree **\((21,15,18)\)** with 5,044 terms. Neither the tenth clock \(x=c_{10}/c_3\) nor its possibly poorly conditioned scalar correction appears. At the prime 65,537 the equation cuts the [269 possible projective reductions of \(z\)](../erk12-late-surplus-two-three-projective-inlet-reduction/README.md) to **24**. Over a finite reduction of \(z\), both \(r\) and \(x\) are integral. All remaining finite \(z\)-values lie in \(\mathbb F_{65537^2}\). This is not a proof that any such class lifts to a characteristic-zero inlet.

## An arbitrary correction moves the moments along a projective line

The [true scalar model](../erk12-late-surplus-two-three-scale-free-charge-shape/README.md) has the form \(S=J(P_*+5\tau B_r)-\lambda JE\), where \(J\) denotes integration from zero, and only \(\lambda\) depends on \(x\). Instead of substituting its formula and multiplying by its denominator, **allow every projective value of the correction**. Put \(Q=\mathcal Q(r)\), which is nonzero on the actual characteristic-zero chart, and define integer coefficient vectors by
\[
  a_i\coloneqq300Q^2[Y^i]J(P_*+5\tau B_r),\qquad
  b_i\coloneqq60[Y^i]JE\qquad(2\leq i\leq6).                         \tag{1}
\]
For the same fixed normalization as in the [original four reflected moments](../erk12-late-surplus-two-three-sparse-inlet-census/README.md), apply the four linear forms
\[
 m_j(w)\coloneqq L\sum_{i=2}^6\frac{i!j!}{(i+j+1)!w_j^*}\,w_i t^{6-i}
 \quad(j=2,3,4,5),\qquad(w_2^*,w_3^*,w_4^*,w_5^*)=(1,3,8,20),       \tag{2}
\]
where \(L\) clears the rational denominators. Write \(u=(m_j(a))_{j=2}^5\) and \(v=(m_j(b))_{j=2}^5\). The genuine nonzero moment vector of \(S\) is in their span. It is a geometric progression, so its projective point is on the twisted cubic \([s^3:s^2d:sd^2:d^3]\). Consequently the projective line spanned by \(u,v\) must meet this cubic whenever the vectors are independent. If they are dependent, the determinant below still vanishes.

Put \(p_{ij}=u_i v_j-u_jv_i\) with indices now numbered from 0 to 3. The required condition is
\[
 \det\begin{pmatrix}
 p_{23}&-p_{13}&p_{12}\\
 -p_{13}&p_{12}+p_{03}&-p_{02}\\
 p_{12}&-p_{02}&p_{01}
 \end{pmatrix}=0.                                                     \tag{3}
\]
Indeed, two independent equations for the line restrict to two homogeneous cubics on the parameter line \([s:d]\). They must share a projective root. Their resultant is the determinant of their \(3\times3\) Bézout matrix; their alternating coefficient minors are proportional to the complementary minors of \(u,v\), with the displayed signs. This gives (3) without imposing an affine chart on \(\lambda\) or \(d\). If \(u,v\) are dependent, every minor already vanishes. The replay independently verifies the Bézout determinant identity for two generic cubics.

The integer polynomial gcd of the six minors is \(18000t\). Divide (3) by its cube and the remaining nonzero integer content. The only variable removed from the equation is a factor of \(t\), nonzero on the original tableau. The primitive polynomial so obtained has the claimed degrees, is irreducible over \(\mathbb Q\), and is nonzero at the [generic inlet probe](../erk12-late-surplus-two-three-finite-inlet/README.md#2-a-one-place-check-of-the-generic-point-of-m_135): the residue is 442 at \((6,187,1004)\) modulo 1009. At an exceptional integral reduction one specializes **this polynomial**, not an evaluation of the possibly singular ratio \(\lambda\).

## Twenty-four possible projective reductions

For an integral \((z,r,t)\), specialize the new polynomial together with the three-coordinate consequences \(M_{135}(z,r),N(z,t),f_r(z,r,t),R_3(z,r,t)\). For each of the 251 base values of the previous integral-image test, work over its **full** residue extension. In the finite \(r\)-algebra intersect all \(t\)-equations by gcd, splitting any nonunit pivot and retaining both pieces. No condition such as \(r\ne z, t\ne0\), or survival of a denominator is imposed. Just 14 distinct geometric base points survive; the entire degree-218 and degree-8 orbits and all three degree-3 orbits are excluded. A survivor of this deliberately necessary test is not an actual residue tableau.

It remains to check the poles over finite \(z\). The preceding projective theorem already excludes an \(x\)-pole and proves that \(r,t\) cannot both have poles there. At a pole in one variable homogenize each polynomial in that variable alone, test its characteristic-zero leading coefficient at the residue, and take the gcd of all equations in the remaining finite clock. Both possible \(r\)-pole values fail. Exactly 10 of the previous 18 possible \(t\)-pole values survive this necessary test. Their only overlap with the 14 finite affine values is \(z=0\). This gives 23 finite values, each of residue degree at most two, plus the unresolved point at infinity.

Run `python3 check.py` with SymPy and python-flint. The proof uses the full-image and projective-cover certificates by reference. It changes neither the unrestricted ERK12 stage interval nor the verification status of the Lean theorem.
