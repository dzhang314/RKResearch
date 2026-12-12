# Second-order rank exclusion of the \((3,14)\) zero-affine residue disc

**Theorem.** In the [paid zero-affine regular nineteen-stage chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), no actual point has \(t\equiv3,\ r\equiv14\) at the same place over 47. An exact auxiliary centre has a degenerate tenth quadratic; this is a way to find a centre, **not** an additional equation imposed on the actual points in the disc. The proof does not address other residues or change the unrestricted real ERK12 interval **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the primitive integer \(F\) and common integral \(4\times3\) matrix \(M\) after removal of its exact common entry factor. At any actual paid point \(F=0\) and \(\operatorname{rank} M=2\): the invertible quintic multiplication loses at most one dimension on projection, and the actual zero-affine kernel gives the reverse inequality. The evaluated \(r\)-leader of \(F\) has unit residue 29 in this disc, so \(r\) is integral.

## 1. Exact vanishing through the first jet

Take the bidegree-\((13,3)\) factor \(G(t,r)\) of the numerator of the \(X^2\)-coefficient of the original \(B_{10}\). The purpose of this degree-drop factor is only to supply an auxiliary exact point. Fixed padded pseudo-division of \(F\) by \(G\), followed by pseudo-division of \(G\) by that quadratic remainder, gives an affine relation for recovering an auxiliary \(r=U(t)/V(t)\). At \(t=3\bmod47\) the leader of \(G\) in \(r\) has residue 44, the denominator \(V\) has residue 10, and \(U/V\) has residue 14.

For clarity, pseudo-divide each tested polynomial of \(r\)-degree at most \(N\) after padding to degree \(N\). The algorithm multiplies by the leader of \(G\) once at every step from degree \(N\) down to 3, including when the corresponding coefficient is zero. The remainder has degree at most two. At a root of \(G\) its value is therefore the original polynomial value multiplied by the common power of the leader. Substituting \(U/V\) into the remainder and multiplying by \(V^2\) gives a polynomial in \(t\). In particular within the group of degree-36 inputs, or within the group of degree-33 inputs, this procedure scales all partial derivatives by the **same** specialization factor.

The replay first takes the exact gcd of the two polynomial tests for \(F=G=0\) at the recovered \(r\). Its degree is 286. It then intersects with the twelve polynomial tests for the entries of \(M\), and with the twelve cross-product tests for the corresponding entries of \(F_r M_t-F_t M_r\). The latter are legitimate numerator tests by the equal scaling just noted. The final common polynomial has degree 179; its squarefree part contains an irreducible degree-140 factor with the simple root \(t=3\bmod47\), derivative residue 3. The replay certifies these gcds over the integers, not by equality through a finite number of lifted digits.

Choose that root \(a\) in \(\mathbb Z_{47}\) by Hensel and put \(b=U(a)/V(a)\). The unit leaders make all the polynomial tests at \((a,b)\) exact. Consequently \(F(a,b)=0\), all entries of \(M(a,b)\) are zero, and all entries of \(F_r(a,b)M_t(a,b)-F_t(a,b)M_r(a,b)\) are zero. Here \(F_r(a,b)\) is a unit, with residue 35.

## 2. The second coefficient excludes every noncentral point

For any polynomial \(D\), let \(D_{ij}\) be the coefficient of \(u^iv^j\) in \(D(a+u,b+v)\). Choose the integral coefficients
\begin{equation}
 \lambda\coloneqq-\frac{F_t(a,b)}{F_r(a,b)},\qquad
 \mu\coloneqq-\frac{F_{20}+\lambda F_{11}+\lambda^2 F_{02}}{F_r(a,b)} .
\end{equation}
Then the polynomial \(F(a+u,b+\lambda u+\mu u^2)\) is divisible by \(u^3\) exactly. Along that finite jet the constant and linear coefficients of \(M\) vanish exactly by §1. The quadratic coefficient is
\[
          M_{20}+\lambda M_{11}+\lambda^2 M_{02}+\mu M_r(a,b).
\]
The replay checks \(\bar\lambda=\bar\mu=27\), and evaluates its reduced maximal minors as \(23,46,21,20\).

To apply this to an actual point in the same valued algebraic closure, write \(u=t-a\). The divided difference of \(F\) in the \(r\)-coordinate between \(r\) and \(b+\lambda u+\mu u^2\) is a unit, since it reduces to \(F_r(3,14)\). Thus the true \(r\) differs from the quadratic jet by a multiple of \(u^3\) in the valuation ring. The same polynomial divided difference for \(M\) transports its quadratic term to the actual point. If \(u\ne0\), dividing \(M\) by \(u^2\) therefore gives a matrix with a rank-three reduction. If \(u=0\), the unit divided difference forces \(r=b\) and \(M=0\). This is the same finite-jet argument as the [fourth-order origin disc](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md#2-apply-the-jet-to-any-actual-point-of-the-disc), now at order two. In either case the true rank two is impossible, including when the valuation is ramified.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
