# Sixteen distinct weighted marks and three measured sites cannot complete this inlet

A twenty-stage real DIRK method cannot have order fourteen on the following support. Sixteen sites have individually nonzero \(b_i f_i\) at **distinct** abscissae. The other nonzero output weights are on three unmarked sites at distinct abscissae \(0,s,t\). The initial six physical rows consist of the unmarked sites \(0,s\), a zero-weight hidden site carrying the only nonzero component of a formal defect \(\mathbf h\), and three marked sites at \(r_1,r_2,s\), with \(r_1,r_2,s\) distinct. The stage at zero is the first row, and the hidden coordinate is already among the six; the internal order otherwise does not enter. The remaining measured site \(t\) may occur anywhere later, including but not limited to a terminal site at 1.

The stage defect \(\mathbf f\) has size at most five and zero exact polynomial. We assume \(C^3\mathbf f\) is available through size seven with zero exact polynomial, as in the single-defect constructions. The hidden singleton has zero exact polynomial and size at most seven. No full adjoint, prescribed later trace, positivity of the weights, or equality of numerical clocks across the marked and unmarked lists is assumed. This strengthens the [six-row obstruction on the reduced Lobatto curve](../dirk14-lobatto-six-row-primitive-cut/README.md): that result assumed a particular rational curve, whereas the proof below earns the list of possible rational curves and rules them all out. This is not a lower bound of 21 for general DIRK methods.

## A necessary integral that will detect the six-row cut

It suffices to find a scalar polynomial \(K\) of degree at most six and a linear functional \(\sigma\) with the following properties. Beyond row six, \(\sigma_i=b_iK(c_i)\). On the initial six rows they agree at all marked sites; for the other three rows, \(\sigma\) vanishes at the unmarked site \(s\) and the hidden site, and its value at the origin will not matter. Require \(K(s)\ne0\). Finally, \(\sigma\) must annihilate the two specific vectors \(W\) and \((Jp)(\mathbf c)\) constructed next. These conditions are impossible at order fourteen.

Indeed take \(p(X)\coloneqq X(X-s)\), let the affine polynomial \(a\) take the values \(-r_i/f(r_i)\) at \(r_1,r_2\), and set
\[
 q(X)\coloneqq(X-s)a(X),\qquad
 E\coloneqq p(\mathbf c)+q(C)\mathbf f+\lambda\mathbf h,\qquad W\coloneqq AE.       \tag{1}
\]
Use \(\lambda\) to kill the hidden coordinate. Both \(p,q\) vanish at \(s\), \(p(0)=0\), and the interpolation handles the other two marked values. Thus the initial six entries of \(E\), and hence of \(W\) by lower triangularity, are zero. The formal vector \(E\) has size at most seven and scalar model \(p\). The extension \(W\) has size at most eight and scalar model \(Jp(x)=\int_0^xp(v)\,dv\). Ordinary order therefore gives
\[
  0=\sigma W=\mathbf b^\top K(C)W
    =\int_0^1 K(x)(Jp)(x)\,dx
    =\mathbf b^\top K(C)(Jp)(\mathbf c)
    = b_s K(s)(-s^3/6)\ne0.                                           \tag{2}
\]
The first integral evaluation uses tree size at most \(8+6=14\); the second uses exact scalar quadrature, since \(\deg(KJp)\le9\). In the last equality subtract \(\sigma(Jp)(\mathbf c)=0\): the lone remaining contribution comes from the individual unmarked site at \(s\), as \(Jp(0)=0\). This is why nonzero individual weight at this measured stage matters.

## Recover the rational curve and a nonzero annihilating row

Write \(G\) for the monic product of the sixteen distinct marked linear factors. If the cardinal data \(D(x_i)/G'(x_i)\) have zero moments through degree \(k\), the degree of their reduced interpolant \(D\) is at most \(16-2-k\): the sum of the cardinal weights is the top interpolant coefficient, and multiplication by \(X\) removes each following coefficient in turn. At order fourteen, \(\mathbf b^\top C^j\mathbf f=0\) through \(j=10\) and \(\mathbf b^\top C^j\mathbf f^{\odot2}=0\) through \(j=7\). For the top exponents use the size-seven representation of \(C^3\mathbf f\), or its square with one extra leaf; lower exponents follow by distributing powers in the same grade budget. The zero-weight and unmarked sites make no contribution.

Interpolate \(b_if_i G'(c_i)\) and \(b_if_i^2G'(c_i)\) by \(L,F\) of degrees at most four and seven. Factor their common divisor to write
\[
  L=DQ,\qquad F=DP,\qquad \gcd(P,Q)=1,\qquad f_i=P(c_i)/Q(c_i)        \tag{3}
\]
at each original marked site. Thus \(m=\deg P\le7,\ n=\deg Q\le4\), and on those sites \(b_i=D(c_i)Q(c_i)^2/[P(c_i)G'(c_i)]\). All the listed denominators and \(D(c_i)\) are nonzero. Since there is a marked site at \(s\), \(P(s)\ne0\). An unmarked measured site is on the rational curve if and only if \(P\) vanishes at its clock; in that event \(Q\) is nonzero there by coprimality. Only 0 and \(t\) can be such sites. Append them when present; their number is \(z\), and the resulting monic node polynomial is \(\widetilde G\) of degree \(N=16+z\). The appended clocks cannot coincide with an originally marked root since \(P\) is nonzero at the latter.

For \(j=1,2\) set \(d_j\coloneqq \mathbf b^\top(I-C)^j A-\mathbf b^\top(I-C)^{j+1}/(j+1)\). Order fourteen makes \(d_j\) zero on all weight vectors through size \(13-j\), by integrating the unary extension against \((1-x)^j\) in the other order. At least one of the two rows is nonzero. In fact let \(i\) be the last weighted physical index with \(y_i=1-c_i\ne0\); such an index exists because the measured origin has nonzero weight. The \(i\)th entry of \(d_j\) is \(b_i y_i^j(a_{ii}-y_i/(j+1))\), and one diagonal cannot equal both \(y_i/2\) and \(y_i/3\). Fix a nonzero row \(r\) among them. We use only its vanishing through size eleven.

In particular \(r\) annihilates
\[
   P_{10}(\mathbf c),\quad \mathbf f\odot P_7(\mathbf c),\quad
   \mathbf f^{\odot2}\odot P_3(\mathbf c),\quad\mathbf h,               \tag{4}
\]
where \(P_k\) denotes polynomials of degree at most \(k\). The paid \(C^3\mathbf f\) gives the largest exponents in the second and third groups. The hidden coordinate of \(r\) is zero. The off-curve measured coordinates of \(r\) also vanish individually: multiply \(P(\mathbf c)-Q(C)\mathbf f\) by a polynomial of degree at most two isolating any one of the at most three such measured clocks. This vector is in (4), vanishes on every curve node, and vanishes at the other off-curve measured sites. Its value at the desired measured site is nonzero.

Consequently \(r\) is supported on the \(N\) curve nodes. Interpolate the three data \(r_i\widetilde G'(c_i), r_i f_i\widetilde G'(c_i),r_i f_i^2\widetilde G'(c_i)\) there by \(U,V,H\), respectively. By (4) their degrees are at most \(N-12,N-9,N-5\). Since \(Q V=P U\) at all nodes, and both degrees are below \(N\), the equation is a polynomial identity. Thus \(U=QS,V=PS\). Similarly \(QH=P^2 S\) at all nodes and hence identically: \(\deg(QH)\le N-1\) and \(\deg(P^2S)=\deg(PV)\le N-2\). Coprimality forces \(Q\mid S\). For a nonzero polynomial \(R\) we have proved
\[
 U=Q^2R,\quad V=PQR,\quad H=P^2R;\qquad
 2n+\deg R\le N-12,\quad 2m+\deg R\le N-5.                             \tag{5}
\]

## Supply the cut polynomial in every case

* **The third measured site is on the curve.** Then \(P(t)=0\). As \(N\le18\), (5) gives \(m\le6,n\le3\). Take \(K=P\) and \(\sigma=\ell Q(C)\), where \(\ell\coloneqq\mathbf b^\top\operatorname{diag}(\mathbf f)\). These agree on all sixteen marked sites, and both vanish at the third measured site. The other conditions of (2) hold since \(P(s)\ne0\); the row annihilates \(W\) because \(Q(C)\mathbf f\) has size at most seven and zero model. It annihilates \((Jp)(\mathbf c)\) by the ordinary marked scalar moments.

* **The third measured site is off the curve and \(m\le5\).** Here \(N\le17\), so \(n\le2\). Take \(K=(X-t)P\), \(\sigma=\ell (C-tI)Q(C)\). The extra factor removes the off-curve third measured point, while \(K(s)\ne0\). The same grade check works since the marked test has polynomial degree at most three.

* **The third measured site is off the curve and \(m\ge6\).** Now (5) requires exactly \(N=17,m=6\), and \(R=k\) constant and nonzero. The only appended node is the origin: \(P(0)=0\), \(\widetilde G=XG\). Also \(\deg D\le1\) since \(F=DP\) has degree at most seven. On every original marked site,
\[
 b_i\frac{(c_i-t)P(c_i)}{c_i}
      =r_i\frac{D(c_i)(c_i-t)}{k}, \qquad
 r_i=\frac{kQ(c_i)^2}{c_iG'(c_i)} .                                     \tag{6}
\]
No original marked clock is zero in this case. Take the genuine polynomial \(K=(X-t)P/X\) of degree six and use \(\sigma=r D(C)(C-tI)/k\). There is no division by a physical zero coordinate. Both sides of the cut vanish at \(t\) and have the required behavior at \(s\), with \(K(s)\ne0\). They can differ at the measured origin, but this contributes neither to \(W\) nor to \((Jp)(\mathbf c)\). The row \(r\) annihilates the product of \(W\) with \(D(C)(C-tI)\), which has size at most ten, and the corresponding scalar polynomial of degree at most five. This is the last case of (2).

None of the cases requires evaluating the final unknown rows or choosing any particular Lobatto coefficients. The proof is algebraic; `python -B replay.py` uses the standard library to exhaust the finite degree ledger and check three exact rational interpolation and cut fixtures. The fixtures exercise the scalar identities, not actual order-fourteen methods. This packet is not Lean native.
