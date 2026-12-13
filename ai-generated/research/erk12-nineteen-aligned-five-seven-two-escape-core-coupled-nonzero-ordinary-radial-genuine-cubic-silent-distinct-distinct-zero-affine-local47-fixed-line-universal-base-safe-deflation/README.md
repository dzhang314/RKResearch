# Safe scale deflation using the verified universal base pairs

**Proposition.** The eight verified base pairs of the three fixed-line equations give a smaller scale projection that remains **necessary even at the same scale and a different \(r\)**. Its deflated coefficient determinant has degree at most \(25\) and a deflated pair Sylvester determinant has degree at most \(36\). Both claims concern nonzero canonical residual rank on the shared paid regular real width-nineteen zero-affine \(F\) chart at \(47\). There is no new numerical run and no unrestricted real ERK12 change (**19–20**). The standalone [eight-representative engine](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-marker-rank-two-fixed-ordered-envelope-selector/README.md) need not use this optional refinement.

## 1. Interpolation deflation does not throw away any scale

Use the [verified fourteen base remainders](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus/base-remainders.txt) and [their algebraic meaning](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-fixed-line-universal-base-locus/OBSERVED.md). In the normalized equation \(m(\ell)\Delta-B_3(\ell)u-B_4(\ell)v\), each of the seven scalar polynomials \(p(T,r)\) of \(\Delta,u,v\) has \(r\)-degree at most two, \(T\)-degree at most eleven, and
\[
                     q_0\mid p(T,0),\qquad q_2\mid p(T,2),
\]
where \(q_0,q_2\) are the two recorded disjoint squarefree quartics. Their full geometric base pairs are exactly \((q_0=0,r=0)\) and \((q_2=0,r=2)\), which are independently canonical zero-matrix values. Interpolating at \(0,2\) and reading the \(r^2\)-coefficient \(p_{[2]}\) gives the exact characteristic-\(47\) polynomial identity
\[
 p(T,r)=\frac{p(T,0)}{q_0}\,q_0(1-r/2)
        +\frac{p(T,2)}{q_2}\,q_2r/2+p_{[2]}(T)\,r(r-2).
\]
Each coefficient quotient here is fixed polynomial division performed before evaluation. In particular neither \(q_0(T)\) nor \(q_2(T)\) is used as a unit at an actual point.

For any fixed line \(\ell\), assemble the three original equations in this new coefficient basis as \(M_\ell(T)\,Z(T,r)=0\), with
\[
             Z(T,r)=(q_0(1-r/2),\ q_2r/2,\ r(r-2))^{\mathsf T}.
\]
Over any extending field \(Z=0\) forces \(r=0\) or \(r=2\); then exactly the corresponding quartic must vanish. Those are precisely the eight canonical zero-matrix pairs. Thus \(Z\ne0\) at any actual pair under consideration, not just off their **scales**, and \(\det M_\ell(T)=0\) is necessary. The three column degrees are at most \(7,7,11\), giving degree at most \(25\). In the original ascending \((1,r,r^2)\) coefficient matrix the determinant is exactly
\[
                   (q_0q_2/2)\,\det M_\ell(T)
\]
by the triangular change-of-basis determinant. This is a safe interpretation of one deflation, including at roots of those quartics; blindly discarding all such \(T\) would not be justified. There is no extra requirement that the canonical common pivot \(\Delta\), or either high-coordinate read, be a unit.

## 2. The corresponding safe Sylvester deflation

For any two rows of positive generic \(r\)-degrees \(m,n\), the fixed \(m+n\) shifted-coefficient determinant is divisible by \(q_0q_2\): at each root \(\alpha\) of either quartic the known base \(r_0\) supplies a null vector. If an actual allowed nonbase pair occurs at that same scale, its \(r_1\ne r_0\) supplies another. The two ascending power vectors through degree \(m+n-1\) are independent by their first two coordinates. Thus the specialized determinant matrix has rank drop at least two, even if either polynomial loses degree there. Over the splitting field, choose an invertible constant row change after evaluation at \(\alpha\), so that at least two rows of the polynomial matrix are each divisible by \(T-\alpha\). Its determinant has vanishing order at least two. Removing only the one \(T-\alpha\) from the simple factor \(q_0q_2\) preserves a zero at \(\alpha\).

This proves that each nonzero pair Sylvester determinant can safely be divided by one \(q_0q_2\), keeping a necessary projection of degree at most \(44-8=36\). Away from those roots the quotient gives exactly the same zero condition. The argument concerns two positive generic degrees (matrix size at least two); an \(r\)-constant row is kept unchanged, as is any identically zero projection. No second order of the factor is removed by this proof, and a surviving projected zero does not itself produce a common \(r\).

## 3. Compact common coefficient data, if later wanted

Write the deflated \(3\times3\) matrix as
\[
             M_\ell=m(\ell)d(T)-B_3(\ell)U(T)-B_4(\ell)V(T),
\]
where \(d(T)\) is the one coefficient row of the original common \(\Delta\), and \(U,V\) contain the three normalized coefficient rows in the same new basis. Set \(X=-B_3 U-B_4 V\). Then
\[
          \det M_\ell=\det X+d\,\operatorname{adj}(X)\,m(\ell).
\]
This is the polynomial rank-one determinant expansion, not a division by \(\det X\); multiple columns from the update are proportional. The determinant term is a binary cubic in \((B_3,B_4)\); each of the three entries of \(d\,\operatorname{adj}(X)\) is a binary quadratic. Thus only \(4+9=13\) univariate coefficient polynomials of degree at most \(25\) suffice to evaluate all such deflated coefficients. The degree bound follows column by column, including for a replaced column from \(m d\).

A future engine may build these small coefficient arrays once from the pinned triple bytes with exact multiply-backs and then specialize only its permitted line directions. It still needs the exact allowed scale envelope and matching-pair/fibre checks. The present proof prescribes no implementation, factor search or run.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
