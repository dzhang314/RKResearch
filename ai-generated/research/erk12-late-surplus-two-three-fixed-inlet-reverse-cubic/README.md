# A cubic from the first ten stages determines at most three reverse half/double pairs

**Theorem.** Fix the initial four parameters \((t,z,r,x)=(c_3,c_6/t,c_8/t,c_{10}/t)\) of a real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 tableau with head lengths \((2,3)\). From these four numbers alone one can construct a **nonzero polynomial of degree at most three** over \(K=\mathbb Q(t,z,r,x)\) whose root is \(d=1-c_{17}\). Thus there are at most three possible pairs \((c_{17},c_{15})=(1-d,1-2d)\), and \(c_{16}=c_{15}\). No position or measurement at stages 11 or 12 is needed. The result is independent of whether the marker is shared, whether early cleans repeat, and the values of free tableau coefficients.

The underlying idea is to interpolate only the **five clean positions one already knows**. The primary polynomial is not determined, but its relevant four moments are constrained to a subspace of dimension at most three. Their prescribed values on the half/double pair trace the elementary polynomial curve \((1,3d,8d^2,20d^3)\); a linear equation for the subspace becomes a cubic equation for the clock.

## The five known readings define the moment matrix

The distinct early clean abscissae \(s\) are \(0,2t,zt,rt,xt\). The corresponding genuine forward head readings in the normalization \(Q(X)=X-\xi\) all belong to \(K\), not merely to some extension of \(K\). In the [regular original-stage formulas](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md), the normalized readings at \(s/t=0,2,z,r,x\) are
\[
       0,\quad -4/3,\quad -z^3(3z^2-15z+20)/12,\quad
       -JE(r)/D(r),\quad -JE(x)/D(x).                         \tag{1}
\]
Here \(E(Y)=(Y-r)(Y-1)Y(Y-2)(Y-z)\), \(J\) is the primitive from zero, and
\[
 D(Y)=-\frac{Y(z-2)^2+z^2-7z+12}{3z^2-15z+20}+\frac{3+z+r}{5}.
\]
Both \(D(r),D(x)\) are nonzero. The conversion to the physical monic marker is multiplication of all five actual readings by \(-3\Lambda'/2\), where
\[
 \Lambda'=\frac{8D_5(zt)/(z^2(3z^2-15z+20))-D_5(2t)}{z-2},\qquad
 D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1.
\]
The affine slope is nonzero. This conversion follows from \(3\Lambda(Y)W_Y=-2Y D_5(tY)\) and \(\Lambda(Y)=\Lambda'(Y-\xi/t)\). In particular (1) is not an evaluation of the quotient \(F/(X-\xi)\) at its pole.

Let \(P_0\) be the interpolating polynomial of degree at most four taking these five **physical** values at the five abscissae, and put
\[
 B(X)\coloneqq X(X-2t)(X-zt)(X-rt)(X-xt),\qquad
 \mathcal V\coloneqq\operatorname{span}_K\{P_0,B,XB\}.        \tag{2}
\]
For an actual tableau allow real coefficients in this span. In the [seven-distinct-clean case](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) its primary polynomial \(P\) has degree at most six and agrees with \(P_0\) at all five listed points. Hence \(P=P_0+B(\alpha+\beta X)\). In the six-distinct-clean case the primary polynomial is the monic hull of the six labels: \(P=B(X)(X-k)\) for the sole additional distinct label \(k\). Thus \(P\) is in the same three-dimensional real span in every case. Neither \(k\) nor the unknown interpolation coefficients need belong to \(K\).

For \(j=2,3,4,5\) put \(m_j(f)=\int_0^1(1-X)^jf(X)\,dX\), and construct over \(K\) the four-row matrix
\[
 M\coloneqq
 \big[\,m_j(P_0)\ \ \ m_j(B)\ \ \ m_j(XB)\,\big]_{j=2,3,4,5}. \tag{3}
\]
Every entry is obtained by linearity from \(m_j(X^i)=i!j!/(i+j+1)!\). The [Hermite identity](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) and the [nonzero-moment theorem for the primary](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) give
\[
   (m_2(P),m_3(P),m_4(P),m_5(P))
           =m_2(P)\,(1,3d,8d^2,20d^3),\qquad m_2(P)\ne0.     \tag{4}
\]
Consequently the column space of \(M\), after extending scalars to the reals, contains the vector on the right without its scalar multiplier.

## Construct a nonzero cubic, including when the rank drops

Let \(k=\operatorname{rank}_K M\le3\), and take the first \(k+1\) rows. The transpose of this submatrix has \(k+1\) columns and rank at most \(k\). Reduce it to row echelon form over \(K\), choose one free coordinate to be 1, the other free coordinates to be zero, and solve for the pivot coordinates. Append zeros to obtain \(\boldsymbol\lambda=(\lambda_0,\ldots,\lambda_3)^\top\) with \(\boldsymbol\lambda^\top M=0\) and \(\boldsymbol\lambda\ne0\). This construction covers ranks zero, one and two as well as three; a fixed vector of maximal minors would wrongly return zero at the smaller ranks.

The required polynomial is
\[
       h(D)\coloneqq\lambda_0+3\lambda_1D+8\lambda_2D^2+
                                      20\lambda_3D^3.           \tag{5}
\]
The four monomials have different degrees and their coefficients \(1,3,8,20\) are nonzero in \(K\); hence \(h\) is not the zero polynomial. Its degree is at most \(k\) by construction, and (4) implies \(h(d)=0\). In particular an actual tableau cannot have \(k=0\). At full rank the four signed maximal minors give an equivalent choice up to a nonzero scalar.

The [finite-inlet theorem](../erk12-late-surplus-two-three-finite-inlet/README.md) already gives only finitely many possible \((t,z,r,x)\), all real algebraic. Applying (5) to each proves the same finiteness for the measured half/double pairs. A cubic root is only a candidate, not a method. This theorem asserts no finiteness of all tableau coefficients and no improvement of the unrestricted stage bound.
