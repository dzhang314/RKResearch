# Real DIRK14 width 19: an independent fixed-slope exit in the held four-head placement

This is a **partial replacement**, not a proof of the full four-head exit. Use the real literal-terminal-one C(2), width-19 full-\(E_{11}\) invisible escaping \(M_5\) class chart, with fixed matched reverse factor \(L(x)\propto x-\tau\). There are four distinct off-pole head clocks strictly between the fifth and sixth projected weighted proper clean classes, no dirty class before the fifth, and both exceptional classes after the sixth in the true reverse-last class order. This scope is available in the saturated chart from the still-valid first part of the [four-head diagonal proof](../dirk14-m5-invisible-between-four-diagonal/README.md) and in the unsaturated \(f_5=3\) chart from the [new rank-five refund](../dirk14-m5-unsaturated-invisible-grade-eight/README.md). Take the actual first-five eigenrow \(aB_5=a(A+S Y_5)\) below. We exclude
\[
                         S\in\{0,1,1/2,1/3,1/4,1/5,1/6\}.
\]
Here \(A,S\) are the scalar intercept and slope of the true eigenrow, not the RK matrix or the terminal head model. Generic slopes and nonmatching reverse \(L\) remain open. In particular this proof never assumes the extra grade-eight scalar leak vanishes or imposes \(D_1=D_0\).

## 1. Only the earlier paid eigenrow and zero diagonal are used

Let \(X\) be the first five proper weighted clean knots in the actual reflected order and \(z\) the sixth; these six are the fixed interior Lobatto roots of \(D=L'_7/56\). Use reflected \(y=1-x\) and the true signed class ordinary/head rows \(\beta,W\). Let \(F_5(y)=\prod_{r\in X}(y-r),\ F_6=(y-z)F_5\), \(p_5=yF_5,\ I=Jp_5\) with the primitive starting at zero. On the true weighted clean classes put \(\rho_r=\beta_r/W(r)\ne0\) and \(g_r=\beta_r G'(1-r)\ne0\), \(G=xD\). The polynomial \(\widetilde Q(y)=(1-y-\tau)P(1-y)\) has degree at most five, is a common projective multiple of the interpolation of \(\rho_r/g_r\) on all six, and is zero at \(\lambda=1-\tau\).

The true projected grade-seven primitive error of \(\beta p_5\) has the form \(-W R_4\), of degree at most four in its multiplier. The correct four-head mixed square (with the extra mode explicitly refunded at \(f_5=3\)) gives \(R_4(r)=\rho_r I(r)\) on all six incl \(z\). Therefore
\[
             \sum_{r\in X\cup\{z\}}\frac{\rho_r I(r)}{F'_6(r)}=0. \tag{1}
\]
The exact nonzero \(I(z)\) and fixed distinct knots allow recovery of \(\rho_z\) from the first five. This step uses the zero diagonal square only. It doesn't use the disputed second forward primitive.

For completeness, on the first-five prefix the true \(W y^k\) and \(\beta p\) match for the anchored \(\deg p\le5\) polynomial with \(p(r)=r^k/\rho_r\) and \(k=0,1,2\): there is no dirty \(W\)-live class in the prefix, and at the true terminal \(p(0)=0\). Their model-adjusted mixed output lies in \(W\mathcal P_3\) by the actual signed advances through grade six (the duplicate correction is in \(U_r\) and advances only to \(M_4\)). Hence the top five-node divided differences of \(\rho_r Jp(r)\) vanish. With \(B_5\) the anchored numerical scalar primitive matrix, \(Y_5=\operatorname{diag}(r)\) in the first-five field, and \(a_r=\rho_r/F'_5(r)\), this gives
\[
              aB_5=a(A+S Y_5) .                                   \tag{2}
\]
It follows by noting that the row \((aB_5)_r/\rho_r\) lies in the two-dimensional Vandermonde kernel of \(1,y,y^2\), whose basis is \(1/F'_5(r),r/F'_5(r)\). No individual ordinary sign is used.

If \(r,s\) are the true first two proper weighted clocks, let \(a_0=r^3(r-2s)\rho_r,\ b_0=s^3(2r-s)\rho_s\), \(d=a_0+b_0,\ n=s a_0+r b_0\). The actual [first-two contact](../dirk14-m5-unsaturated-nonzero-pool-eight-heads/README.md), §5, or its saturated version, and matching \(L\) make \(d\lambda=n\), with \(d\ne0\): if \(d=0\) then \(n=(s-r)a_0\ne0\) by the exact no-doubling guards. Consequently the following homogeneous polynomial in the true projective clean ratio data must be zero:
\[
       H=\sum_{i=0}^5 [y^i]\widetilde Q\ n^i d^{5-i}.             \tag{3}
\]
We do not use an additional linear second-primitive condition on (2).

## 2. Nonzero intercept at every stated fixed slope

At each listed fixed \(S\), define \(M(A)=B_5-AI-SY_5\). Its determinant has degree five with leading coefficient \(-1\). At \(S=1/j\), \(2\le j\le6\), \(\operatorname{span}(y,\ldots,y^{j-1})\) evaluated on \(X\) is a true invariant subspace for \(B_5-SY_5\): it sends \(y^k\) to \((1/(k+1)-S)y^{k+1}\) on the actual nodes, with the last step zero. Thus that subspace is nilpotent and the determinant is divisible by \(A^{j-1}\) **in characteristic zero**. Deflate by exactly this factor for \(A\ne0\) and use the negative determinant so that the resulting fixed polynomial \(f(A)\) is monic. Its degree is \(6-j\) (and if \(j=6\), it is the constant one). At \(S=0\) or \(1\) use the full monic determinant with no deflation.

The fixed first row of \(\operatorname{adj}M(A)\) is a polynomial row of degree at most four. At any true root of \(f\) its first entry is nonzero: this is certified by the multiplication norm of that principal cofactor modulo the monic \(f\). Hence \(\operatorname{rank}M=4\) there, and this row spans the one-dimensional left kernel, without assuming simple roots. Multiply its entries by \(F'_5(r)\) to get \(\rho_r\) up to scale for each \(r\in X\); use (1) to recover the sixth. Interpolating \(\widetilde Q\) on all six fixed knots and forming (3) gives an explicit polynomial in \(A\), with no division by a moving quantity. The result of multiplication by this polynomial in the quotient by \(f\) has nonzero determinant in all six possible \(X\), all six nontrivial stated fixed slopes and all twenty ordered proper pairs in \(X\). Thus no nonzero-intercept root can pay matching \(L\). The unit-norm inference does not require that the cofactor or \(H\) preserve its degree modulo a split prime: their multiplication matrices are in the same monic quotient basis.

## 3. Zero intercept is paid separately

Put \(m_j=a(y^j)\), \(1\le j\le6\). Testing (2) on the anchored monomials \(y,\ldots,y^5\) gives the exact moments
\[
                     (1-(j+1)S)m_{j+1}=(j+1)A m_j .
\]
If \(A=0\) and \(S=0\) or \(1\), then \(m_2,\ldots,m_6\) all vanish. The literal nodal test \(a(p_5)=0\) gives \(m_1=0\), since \([y]p_5\ne0\), contrary to the five nonzero distinct knots and \(a\ne0\).

If \(A=0,\ S=1/j,\ 2\le j\le6\), only \(m_1,m_j\) can remain. **Both must be kept prior to the literal nodal test.** That test gives \([y]p_5\,m_1+[y^j]p_5\,m_j=0\), so the genuine projective moments are
\[
                       m_1=[y^j]p_5,\qquad m_j=-[y]p_5,
                              \qquad m_i=0\ (i\notin\{1,j\}).
\]
For \(j=6\) this still defines the first-five row since \([y^6]p_5=1\). The true anchored cardinal at \(r\in X\) recovers \(a_r\) from its coefficients paired with \(m_1,\ldots,m_5\); then use (1) and the same interpolation/first-two contact. The resulting six fixed projective ratios have nonzero homogeneous evaluation (3) on all \(6\cdot5\cdot20=600\) fixed proper cases at both split primes. This closes the actual \(A=0\) resonances without dropping any of their independent moment coordinates.

## Replay

    python3 -B replay.py
    lean -j1 FixedSlope.lean
    sha256sum -c SHA256SUMS

The standard-library replay byte-pins the exact fixed Lobatto arithmetic prefix (ending after setup) of the archived four-head script. No held rank-50 executable or proof is a publication dependency. At \(202751\) and \(202987\), respectively, products of 36 principal-cofactor norms, 720 homogeneous pole norms, the zero-intercept ratio guards, and 600 zero-intercept pole evaluations are
\[
 (89577,182851,49672,58482),\qquad(79647,191630,156620,112712).
\]
The six fixed Lobatto roots have distinct reductions and all displayed denominators are fixed units there. The exact eliminated factor \(A^{j-1}\) came from a characteristic-zero invariant chain, not a modular guess. The portable module checks the homogeneous clearing and zero-intercept projective identity; the actual RK flags and Vandermonde argument are mathematical. The generic matched four-head case remains held, as do all nonmatching cases not independently excluded.
