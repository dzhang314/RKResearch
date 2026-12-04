# Eleven active rough abscissae force a four-site tail obstruction

This gives a necessary condition on a low-order discrepancy that can be tested **before** trying to fit the last stages. Its application excludes the rank-seventeen branch of a signed two-population construction; it does not rule out a real twenty-stage order-fourteen DIRK in general.

**General criterion.** Let \(E_n\) be the span of the actual stage weight vectors of all rooted trees through size \(n\). Suppose a real twenty-stage lower-triangular tableau has order fourteen. Let \(\mathbf f\) be a formal linear combination of size-five stage weight vectors whose exact scalar polynomial is identically zero. Suppose the row \(\mathbf b^\top\operatorname{diag}(\mathbf f)\) has exactly eleven nonzero entries at pairwise distinct abscissae, including the final four physical stages. Then there is a polynomial \(p\) of degree at most four that gives \(\mathbf f_i=p(c_i)\) on those eleven stages. If \(\dim E_8\ge17\), four distinct real numbers \(Y_i=1-c_i\) from the final four stages must realize the moment equations below.

Put \(J(Y)=\prod_{i=17}^{20}(Y-Y_i)\) and \(\pi(Y)=p(1-Y)\). Define
\[
        u_i=\frac{1}{\pi(Y_i)J'(Y_i)},\qquad
        \mu_j=\sum_{i=17}^{20}u_iY_i^j .
\]
There must be real \(\beta,\gamma\) satisfying all six equations
\[
   (1-(j+1)\gamma)\mu_{j+1}=(j+1)\beta\mu_j,\qquad 0\le j\le5.
\]
Also \(\sum_{k=0}^4\pi_k\mu_{j+k}=0\) for \(j=0,1,2\), where \(\pi(Y)=\sum\pi_k Y^k\). No weights need be positive. There need not be a final endpoint at \(1\), and no global adjoint simplifying conditions are assumed.

**Proof.** On the eleven active stages write \(\ell_i=b_i f_i\). Order fourteen gives \(\sum\ell_i Y_i^k=0\) for \(k=0,\ldots,9\), by adjoining leaves to the size-five discrepancy. Thus \(\ell_i=\alpha/H'(Y_i)\), \(\alpha\ne0\), for the monic hull \(H\) of the eleven active abscissae in the \(Y\)-coordinate. For any profile of size \(n\le10\), multiply it componentwise by \(\mathbf f\) and by \(Y^j\), \(0\le j\le10-n\). The resulting scalar order equations vanish: a rooted sum of sizes \(5\) and \(n\) has size \(n+4\), and the exact polynomial of \(\mathbf f\) is zero. Successive leading-coefficient comparisons in eleven-node interpolation now show that the profile on these stages is a polynomial of degree at most \(n-1\). In particular this holds for \(\mathbf f\) with degree at most four.

If \(\dim E_8\ge17\), a nonzero vector \(\mathbf v\in E_8\) vanishes on the first sixteen physical rows. The whole support of \(\mathbf v\) is among the final four, which are active. Its polynomial on the eleven active sites has degree at most seven and vanishes at the preceding seven. It is therefore a nonzero constant times their monic hull \(H_7\). Lower triangularity implies \(A\mathbf v\), too, vanishes on the first sixteen rows. Its polynomial on the active sites has degree at most eight, so there \( (A\mathbf v)_i=(\beta+\gamma Y_i)v_i\). On the final four, \(b_i v_i\) is a common nonzero multiple of \(u_i\), since \(H=H_7J\).

The native order equations, applied to each tree in \(\mathbf v\), give
\[
 \mathbf b^\top (I-C)^j A\mathbf v
   =\frac{\mathbf b^\top(I-C)^{j+1}\mathbf v}{j+1},\qquad 0\le j\le5 .
\]
The exact equality is integration by parts, and \(8+j+1\le14\). Substitution gives the six moment equations. The three equations with \(\pi\) follow because \(\sum Y_i^j/J'(Y_i)=0\) for \(j=0,1,2\). Finally the Hankel matrix \((\mu_{i+j})_{0\le i,j\le3}\) is nonsingular: it is a four-site Vandermonde matrix times the invertible signed diagonal \(\operatorname{diag}(u_i)\) times the transpose.

## The original nine-row quartic fails the criterion

In the [physical repeated-Lobatto/pilot core](../dirk14-degree-nine-five-proper-full-original-profile-inlet/README.md), choose \(\mathbf f=A(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3)\). If the five nonzero rough entries at physical stages \(3,5,7,8,9\) all have nonzero output weights and are part of the stipulated eleven-stage support, these five old values uniquely determine \(p\) independently of every later row or weight. It has four simple roots strictly between 0 and 1. Below normalize \(\pi\) to be monic; this rescales all the moments by the same constant.

**Regular case.** If \(\beta\ne0\) and no \(1-h\gamma\) vanishes for \(h=1,\ldots,6\), then \(\mu_0\ne0\) by the recurrence and Hankel nonsingularity. Substitution in the three orthogonality equations requires
\[
 F_j(\beta,\gamma)=\sum_{k=0}^4
 \pi_k\frac{(j+k)!}{j!}\beta^k
 \prod_{h=j+k+1}^{j+4}(1-h\gamma)=0,\qquad j=0,1,2 .
\]
Each consecutive pair has a resultant in \(\beta\) of degree at most twelve in \(\gamma\): after a constant rescaling their homogeneous degree-four parts agree, so subtract to use degrees four and at most three. The resultant is divisible by \(D_j=\prod_{i=2}^4(1-(j+i)\gamma)^{i-1}\), \(j=0,1\). Indeed at \(\gamma=1/(j+i)\) the two polynomials share the factor \(\beta^{i-1}\); the Sylvester matrix has corank at least \(i-1\), giving at least that order of determinant vanishing. The quotients by \(D_j\) have degree at most six. The replay interpolates each quotient at seven nonsingular rational arguments and uses a separate eighth argument as a cross-check. Both leading coefficients are nonzero. After monic normalization their resultant lies in \((-0.00011281394,-0.00011281392)\), so they have no common root.

**Singular cases.** If \(\beta=0\), all moments of indices \(1,\ldots,6\) vanish except possibly one \(\mu_h\) with \(\gamma=1/h\). One of the equations for \(j=1,2\) forces this \(\mu_h\) to vanish too: all five coefficients of \(\pi\) are nonzero and one can choose \(j\le h\le j+4\). This contradicts Hankel nonsingularity.

When \(\beta\ne0\) and \(\gamma=1/h\), necessarily \(\mu_0,\ldots,\mu_{h-1}=0\). If \(h\ge4\), four zero initial moments contradict invertibility of the four-site Vandermonde matrix. For \(h\le3\) the recurrence gives \(\mu_j=\mu_h {j\choose h}(-h\beta)^{j-h}\) for \(h\le j\le6\). On degrees through six this is a multiple of the \(h\)-th derivative evaluation at \(-h\beta\). Its four-by-four moment matrix has rank at most \(h+1\) by the product rule, excluding \(h=1,2\). If \(h=3\), the three equations for \(\pi,Y\pi,Y^2\pi\) give \(\pi'''=\pi''=\pi'=0\) at the same point. Such a quartic equals a constant plus a multiple of a fourth power and cannot have four distinct real roots.

Thus any order-fourteen continuation under these support and chronology assumptions must satisfy \(\dim E_8\le16\). The argument is insensitive to the locations of the middle measured stages; changing actual low profiles, interposing a differently supported stage among the final four, or lowering the eighth rank is not ruled out. Run python replay.py under python-flint and SymPy. No Lean verification is claimed.
