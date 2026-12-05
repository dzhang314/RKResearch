# All six nonfixed clean clocks must come first when both outer Gaussian clocks enter early

**Theorem.** In the [fourteen-clock off-Gauss solitary minimal-donor chart](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md), suppose two Gaussian nodes occur among the first four distinct nonzero clean abscissae. Then the first nine physical stages, in normalized units, have the sequence
\[
             0,\quad f/s,\quad 1,\quad 2,\quad 2,\quad a,\quad c,\quad w,\quad b
\]
up to swapping \(a,c\). Here \(s=2t/5\), \(a,c=(5\mp\sqrt{15})/4\) are the two Gaussian extremes, \(b=5/4\) is their midpoint, and \(w\) is the remaining non-Gaussian clean abscissa. The two occurrences of 2 have the distinct cubic values \(1,u\). The six nonzero fixed compensated scores and four reverse pivots occupy the last ten stages. The claim is conditional on this stated chart.

The [first-four result](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) puts \(w\) after the two outer nodes and before the first nonzero fixed clock or the midpoint \(b\). It suffices to rule out a first nonzero fixed stage with normalized clock \(z\) before \(b\). Its possible clean predecessors would then be just \(0,1,2,a,c,w\), even with repeats. Set \(B(X)=X^2(X-2)^2/4\). On all those nodes except \(w\) the actual defect value \((X-2)v\) equals \(B(X)\), including both cubic classes at 2. Write \(\Delta=(w-2)v_w-B(w)\) and let \(\lambda_w\) be the grouped incoming coefficient at \(w\) in the normalized original tableau.

The fixed row integrates polynomials through degree five exactly and annihilates \((Z-2I)\mathbf v\) and \(Z(Z-2I)\mathbf v\). Its grouped coefficient on the single dirty clock is zero. Thus
\[
 I_z(B)=-\lambda_w\Delta,\qquad
 I_z(XB)=-w\lambda_w\Delta,\qquad I_z(g)=\int_0^z g(X)\,dX .
\]
In particular \(w=I_z(XB)/I_z(B)\) since \(z>0\) and \(B\) is a nonzero square. If the fixed clock is the donor \(t\), then \(z=5/2\) and direct integration gives \(w=5/4=b\), a collision. This excludes one choice for each of the five possible donors.

For the other 25 choices, the six distinct clean nodes determine their six numerical coefficients uniquely by quadrature on \(1,X,\ldots,X^5\). Their coefficient at \(w\) is nonzero, as also follows from the first identity. Hence both \(\Delta\) and \(v_w\) are determined. At the first occurrence of \(w\), its fifth defect \(H_w\) is given by the universal first-four formula in the preceding theorem. Its whole fibre is constant. The true fifth-grade vector \(\boldsymbol\chi=\mathbf H+4\mathbf v/3\) now has known values on all clean nodes, including the common value \(1/3\) on both classes at 2. Its incoming sum on the fixed row must vanish but does not for any of the 25 choices. We check the exact rational reconstruction at the common splitting-field place over \(10,000,019\): every denominator, every required node difference, and each final nonzero numerator is a unit at that place. Accordingly none can be zero in characteristic zero. The enumeration covers all five donors, all six nonzero fixed labels, and both orders of the Gaussian extremes (the calculation is symmetric between them).

All six distinct nonfixed clean labels must therefore precede any nonzero fixed stage. As in the [original forward/reverse count](../erk12-late-surplus-one-adjoint-solitary-gauss-both-before-fixed/README.md), this uses nine actual stages: the origin, the dirty clock, six distinct positive-rank clean labels, and the extra occurrence of 2. The four reverse zero-compensated pivots precede the score at the second distinct nonzero reflected interior and must fit in the final ten positions along with the six nonzero fixed compensated scores. This is equality, ruling out any additional physical stage in the initial nine. The midpoint is thus the ninth original stage.

Run the shared input verifier and then 'python3 check.py | diff -u check.expected.txt -' with SymPy and python-flint. This is not an unrestricted stage bound.
