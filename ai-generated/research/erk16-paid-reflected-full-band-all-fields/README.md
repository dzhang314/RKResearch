# Full original reflected width-24 band: all-paid rank dispatcher

Let \(K\) be any coefficient field in which \(16!\ne0\).
There is no strictly explicit width-24 ordinary order-sixteen
tableau over \(K\) satisfying the following original physical
band hypotheses. With \(t\) the literal last physical row,
\(c=A\mathbf1\), \(y=1-c\), \(N=A^T\),
\(d=2N(yb)-y^2b\), and \(S=\{y_i:d_i\ne0\}\), these are
\[
 \begin{gathered}
 b_t\ne0,\qquad c_t=1,\qquad d_t=0,\qquad |S|\ge8,\\
 E_8^\perp=d\,K[X]_{\le5}(y),\qquad
             \dim F_5\ge5,\qquad \dim F_8=9 .
 \end{gathered}
\]
Here \(E_j,F_j\) are the original numerical and pure rooted
spaces at grade \(j\) (rooted size minus one). The equality
is the full, unprojected physical annihilator. No fit rank,
exact grade-six/seven rank, forward clock-invariance,
order on \(K\), or extra hypothesis on the original origin
is assumed.

The [paid reflected-rank reduction](../erk16-paid-reflected-rank-small-band-jacobi/README.md)
fits all original \(w\in F_5\) by their actual two polynomials
\(dw=dQ_w(y)\), \(ybw=dP_w(y)\). It proves that the fit
image has rank one or two and \(\dim F_5=5\). Its initial
rank reduction and weak-four portion are field-paid; its
final characteristic-zero Jacobi exclusion is **not** used.
If the rank is two, apply
[the original fourth-grade mask exclusion](../erk16-paid-reflected-rank-two-fourth-mask/README.md),
whose two original outer and inner port pairs are established
without grade-seven rank assumptions. If the rank is one,
apply [the physical quotient, fixed grid and full finite
scalar exit](../erk16-paid-reflected-rank-one-full-band/README.md).
This latter branch uses two original reverse stops at one
physical row and, in the four-label case, one at the previous
different clock. All three- and four-label possibilities,
including a repeated physical clock and both origin
placements, are covered without assumptions on signs.

This is a shorter written exit **once the displayed original
band is earned**, not a native Lean proof and not a new
numeric stage bound. The already established
[arbitrary-ring ERK16 floor](../erk16-arbitrary-ring-floor25/README.md)
is a separate theorem. This dispatcher does not claim a
new proof of every upstream hypothesis or transport any
trace rank to a quotient ring.
