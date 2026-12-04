# A rank-one eighth defect gives a small real hull for living offseed clocks

Let a real strictly explicit order-sixteen tableau have an actual live offseed unit terminal, and suppose \(P=E_8^\perp\) is entirely seed-supported. If the projection of \(F_8\) onto the original individually living offseed coordinates has rank at most one, all their nonzero numerical clocks satisfy one of the following necessary alternatives:

* they belong to the fixed nonzero nine-point Lobatto grid;
* they are distinct and all obey
  \[
       (c+dX)p_8(X)-(a+bX)p_7(X)=0,
  \tag{1}
  \]
  where \(p_j\) is monic orthogonal for weight \(X\) on \([0,1]\), and \((a,c),(b,d)\) are independent pairs of real numbers. The unit factor is present in (1); dividing by it gives a nonzero polynomial of degree at most eight orthogonal through degree five for \(X(1-X)\). All but at most one of the physical nonzero live offseed sites have \(b_i c_i>0\) in this alternative.

The letter \(b\) in the coefficient pair of (1) is a scalar, not the stage weight vector. Repeated nonzero living offseed clocks, if present, are necessarily in the first alternative. This is a necessary interpolation restriction, not a stage-count exclusion.

## 1. Every individual offseed axis supplies a reproducing-kernel column

For a living offseed physical row \(i\) with \(c_i\ne0\), \(\mathbf e_i\in E_8\) because \(P\) is seed-supported. Decompose it by the [actual polynomial-plus-defect separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean):
\[
                  \mathbf e_i=\mathbf u_i+Q_i(\mathbf c),
                  \quad\mathbf u_i\in F_8,\quad\deg Q_i\le8 .
\]
Its literal origin entry gives \(Q_i(0)=0\), since \(i\) is not the literal zero origin and pure columns vanish there. Pairing with the actual \(\mathbf b\odot\mathbf c^{\odot j}\), \(0\le j\le7\), annihilates \(\mathbf u_i\) by the genuine budgets and gives
\[
                              \int_0^1 X^j Q_i(X)\,dX=b_i c_i^j .
\]
This is the same anchored argument as the [terminal cardinal calculation](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-ninth-closed/README.md#1-a-genuine-terminal-cardinal-forces-a-fixed-lobatto-support), now applied to every nonzero-clock living offseed axis. Writing \(\mathcal K_7(X,Y)\) for the reproducing kernel of \(\mathbb R[X]_{\le7}\) with inner product \(\int_0^1 Xuv\), uniqueness in this positive pairing gives
\[
                             Q_i(X)=b_i X\mathcal K_7(X,c_i).
\tag{2}
\]

Use \(x_i=c_i\) for the list of those physical nonzero-clock living offseed sites (with any repetitions left in the list). On them, the matrix of the pure columns \(\mathbf u_i\) is the identity minus the scalar columns (2), and has rank at most one by hypothesis. Divide row \(j\) by \(c_j\) and column \(i\) by \(b_i\) to conclude that the symmetric matrix
\[
       R=\operatorname{diag}\bigl(1/(b_i c_i)\bigr)
                       -\bigl[\mathcal K_7(x_i,x_j)\bigr]_{i,j}
\tag{3}
\]
has rank at most one. All scaling factors are actual nonzero values by the chosen physical sites.

If a living offseed site of numeric clock zero is not the literal origin, its own axis decomposition has scalar part zero at zero and its pure part equals one at that site. But for every \(i\) in (2), the corresponding pure part is zero there. Since the all-living projection has rank at most one, all these pure columns (2) must vanish on the living offseed sites, so \(R=0\) in that case. This observation is not needed for (1), but provides a simple fixed-grid guard for extra numerical zeros.

## 2. The symmetric rank-one constraint gives fixed or affine-scaled spectral columns

For distinct numerical \(x,y\) the elementary Christoffel–Darboux identity for monic polynomials is
\[
       \mathcal K_7(x,y)=
       \frac{p_8(x)p_7(y)-p_7(x)p_8(y)}{h_7(x-y)},
                 \qquad h_7=\int_0^1 Xp_7(X)^2\,dX>0 .
\tag{4}
\]
It follows by multiplying the orthogonal reproducing sum by \(x-y\) and canceling the neighboring terms of the three-term recurrence. Consecutive orthogonal polynomials have no common root by that recurrence and its nonzero subdiagonal coefficients.

If \(R=0\), all distinct physical rows are orthogonal under the kernel. There cannot be a repeated nonzero clock since \(\mathcal K_7(x,x)>0\). By (4), the spectral pairs \((p_8(x_i),p_7(x_i))\) are all proportional to the one at the unit terminal. In particular all these clocks lie in the monic pencil \(p_8-\eta p_7\) with \(\eta=p_8(1)/p_7(1)\). Here \(p_7(1)\ne0\), by positive orthogonality and its simple internal roots. Dividing that pencil by \(X-1\) gives the monic degree-seven polynomial orthogonal through degree six for weight \(X(1-X)\), so the nonzero clocks are fixed Lobatto nodes.

If \(R\) has rank one, write \(R=\sigma\mathbf z\mathbf z^\mathsf T\), \(\sigma\ne0\). If any \(z_i=0\), that row of \(R\) is zero. It cannot have a repeated physical clock, since any other row at the same clock would give a nonzero off-diagonal \(-\mathcal K_7(x_i,x_i)\). Thus all other numerical clocks have spectral pair proportional to the one at \(x_i\), again by (4), including the terminal pair; the same fixed pencil applies, even if some other clock is repeated.

Now suppose all \(z_i\ne0\). A repeated physical nonzero clock \(x_i=x_j\) makes the difference of their two rows of (3) equal to
\[
                   \frac{\mathbf e_i^\mathsf T}{b_i c_i}
                         -\frac{\mathbf e_j^\mathsf T}{b_j c_j}.
\]
That difference is nonzero and supported on just those two columns. In a rank-one matrix the whole row space is then supported on those columns, impossible with all \(z_i\ne0\) and a third row. If there are just those two physical rows, their shared clock is the terminal unit and belongs to the fixed grid. Likewise a lone row is just unit. Otherwise there are at least two distinct numerical clocks, and all these rows are distinct. The scaled spectral pairs
\[
                          \mathbf q_i=
                  \bigl(p_8(x_i)/z_i,\ p_7(x_i)/z_i\bigr)
\]
have
\[
                       \det(\mathbf q_i,\mathbf q_j)
                              =-\sigma h_7(x_i-x_j)
\]
for every pair by (3),(4). The first two are independent. The unique affine pair \(\mathbf A+\mathbf B X\) matching the first two must match every later \(\mathbf q_i\): its determinants against each of the first two equal the specified linear differences, and those two determinant tests separate vectors. Thus \(\mathbf A=(a,c),\mathbf B=(b,d)\) are independent, and eliminating \(z_i\) gives (1). The polynomial in (1) is nonzero by coprimality and the degree of \(p_7,p_8\). Its root at one is the original terminal. Writing that polynomial as \((X-1)R_*(X)\), any \(S\) of degree at most five has
\[
                 \int_0^1 X(1-X) R_*(X)S(X)\,dX
                     =-\int_0^1 X\bigl((c+dX)p_8-(a+bX)p_7\bigr)S\,dX=0 .
\]
In particular \(R_*\) has degree at least six (positive self-test), and its degree is at most eight.

Finally \([\mathcal K_7(x_i,x_j)]\) is positive semidefinite. If two diagonal entries \(1/(b_i c_i)\) were negative, a nonzero vector supported on those two coordinates and orthogonal to \(\mathbf z\) would have negative diagonal value in (3), while its value in the kernel matrix is nonnegative. This is impossible, proving the stated sign restriction.

## 3. One paid case of the rank-one hypothesis

In the original runge–Kutta setting with \((f_6,f_7,f_8)=(7,8,10)\) and seed-supported \(P\), the paid degree-six gain three forbids invariance of \(F_6\) (the next rank is eight). Thus \(F_7=F_6+CF_6\). Its next mark adds at most one dimension, as the first mark did; it cannot be invariant because the paid degree-seven gain four would contradict \(f_8=10\). Thus \(W_8=F_7+CF_7\) has rank nine and is quiet at all living offseed rows, since \(F_7\) is. This proves the rank-one projection bound used above. If instead \(f_7=9\), the analogous exact mark fills \(F_8\), giving the rank-zero fixed-hull case. No two-increase \(F_6\to F_7\) flag has been assumed here.