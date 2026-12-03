# Signed scalar attachment for the raw dead-fifth and repeated-origin seven

The [genuinely raw seven-row prefix](../dirk14-diffuse-d2-direct-signed-dead-fifth-raw-origin-seven/README.md) admits a real signed scalar rule on its full scalar site budget. It retains a zero fifth output weight with nonzero raw \(h\), and two distinct chronological origin copies with live individual shares. The fourteen scalar moments and the ten designated marked moments are exact, and all seventy literal reads of the first seven replay on the **attached** weights. An old oriented anchor, later reverse rows, and forward restoration are not supplied.

## Two different actual label hulls

Use \(X=\eta Y\) with the first-seven normalized clocks and affine factor of the predecessor. Write \(v=29/48\), so \(\lambda(Y)=1-Y/v\), and \(\gamma=1/6\) for the linear finite heights on the four living proper early labels \(x_i=\eta y_i\). Let \(H_4\) be their physical hull. They are the physical images of \(1,2/3,3/4,-29/12\). The zero-weight fifth at \(x_*=\eta v\) is **not** a scalar site. The two physical copies of the numerical origin give only one pooled scalar site. With old weighted sites \(1,b\) and five further proper numerical sites having monic hull \(R_5\), set
$$
 B_2=(X-1)(X-b),\qquad \Omega=XB_2H_4R_5,\qquad
 \Phi=(X-x_*)XH_4R_5 .
$$
The two hulls have degrees twelve and eleven respectively. On the distinct scalar sites \(\xi\) define the pooled scalar mass by the actual Lagrange integral
$$
 W(\xi)=\frac{\mathcal I(\xi)}{\Omega'(\xi)},\qquad
 \mathcal I(Z)=\int_0^1\frac{\Omega(X)-\Omega(Z)}{X-Z}\,dX .
$$
The divided integral is a polynomial in \(Z\). Exact ordinary scalar quadrature through degree thirteen follows from \(\int\Omega=\int X\Omega=0\): divide every such test by \(\Omega\), and the interpolation remainder has degree at most eleven. In particular the defect on degree fourteen is exactly \(-\int X^2\Omega\).

The designated raw marked vector on the eleven \(\Phi\) labels can use the true leading-cardinal weights
$$
 \mathsf H(\xi)=\frac{K}{B_2(\xi)\Phi'(\xi)} .
$$
The old weighted sites have zero in this vector, and the earlier origin copy is zero; assign the \(\Phi\) origin value to the **later** origin. The distinct-site leading-cardinal identity yields \(\sum \mathsf H(\xi) B_2(\xi)\xi^j=0\) for \(0\le j\le9\). The zero-weight fifth has its own live \(\mathsf H(x_*)\), which is included in these tests. This is not a rule obtained by dropping that donor or conjugating through its weight.

## Five linear equations, then actual signed shares

At a proper site in both hulls one has
\[
 \lambda(\xi/\eta)\mathsf H(\xi)
    =-\frac{K}{\eta v\,\Omega'(\xi)} .
\]
Consequently the true relation between the raw marked heights and scalar weights on the four known proper stages is exactly that
$$
  x_1\mathcal I(x_1)=x_2\mathcal I(x_2)
  =x_3\mathcal I(x_3)=x_4\mathcal I(x_4)\ne0,
  \qquad K=-\gamma v x_1\mathcal I(x_1).
$$
These three linear equations, together with the two scalar integrals, determine the five nonleading coefficients of monic \(R_5\). Fix \(\eta=13/50\) and \(b=19/25\). The exact rational solve has a live determinant. Five disjoint rational isolations certify all five simple real roots. All different numerical clocks, including the dead fifth, have gaps greater than $.016$. Every individual scalar mass other than the designated zero fifth has magnitude greater than \(7\cdot10^{-7}\). In particular the repeated origin shares are
$$
 w_7=\mathsf H(0)/g_7,\qquad w_1=W(0)-w_7,
$$
both individually nonzero. The six known nonzero weights of the seven-prefix and the actual raw mark values there are rational because their labels are rational. The unavailable later side is not reconstructed merely by assigning heights to its scalar sites.

The replay verifies all seventy actual signed physical comparisons after rebinding those rational weights. It retains both genuine raw taps to the dead fifth and never divides by that weight or its zero affine cofactor. It independently checks the strict scalar next-order defect. The fixed \(b\) is not accompanied by a paid old orientation, and no ordinary-order or width claim is made.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
