# A dimension bound for the true low defects before consecutive measured stages

Let \(A\) be a real lower-triangular Runge–Kutta matrix, \(\mathbf c=A\mathbf 1\), and \(F_{m,r}\) the span on its **first \(r\) physical stages** of the deviations of all rooted-tree weight vectors of size at most \(m\) from their continuous polynomial values. Use the usual tree normalization: for a tree \(t\) of size \(k\), its continuous stage value is \((k/t!)X^{k-1}\).

Assume the prefix contains \(a\) distinct measured abscissae, including zero. Immediately after the prefix come \(k\) further measured stages at pairwise distinct abscissae, all different from the chosen old ones. Other hidden/unmeasured rows cannot be interposed between these \(k\) new stages; any such earlier rows may be put in the prefix. On the selected old and new measured stages, assume all original stage defects through tree size \(m-1\) vanish, and all original defects of tree size \(m\) belong to a single fixed subspace of dimension at most \(d\). No restriction is put on the other prefix entries of these vectors, or on the polynomial and defect ranks of an auxiliary decoder.

**Theorem.** If \(k\ge1\) and \(2k-1\le m-1-2a\), then
\[
                         \dim F_{m-1,r}\ \le\ r+d+1-2a-k.                                \tag{1}
\]
In particular, for two old anchors, purity through size seven, and one common eighth-order shape, the maximum possible rank of \(F_{7,r}\) is **\(r-3\)** before one proper measured stage and **\(r-4\)** before two consecutive proper measured stages. At \(r=9\), the latter rank is at most five. This does not assume that the old nonzero anchor itself is pure through size eight or that the common shape is nonzero there. The field proof uses only invertible integers through the degrees of the polynomial integrations and ordinary Hermite interpolation; in particular it works over every characteristic-zero field.

## Extract exact polynomial integrands from actual trees

Let \(E\) evaluate scalar polynomials on the prefix abscissae, and put
\[
 \mathcal P\coloneqq
 \{p\in\mathbb R[X]_{\le m-2}: E(p)\in F_{m-1,r}\}.
\]
The map into the quotient \(\mathbb R^r/F_{m-1,r}\) gives \(\dim\mathcal P\ge m-1-r+\dim F_{m-1,r}\), even if scalar evaluation is not injective. Any \(p\in\mathcal P\) vanishes at each old measured abscissa. Choose a linear combination \(\mathbf f\) of the original defects through size \(m-1\) that equals \(p(\mathbf c)\) on the prefix, using the same combination of true rooted profiles on the later stages. It vanishes on all the measured stages by hypothesis.

Let \(T\) be the actual submatrix of \(A\) on the consecutive new stages, and \(\mathcal I p(X)=\int_0^X p(t)\,dt\). Define \(R(p)\) on the selected rows by \(\mathcal I p\) on old measured rows, and by \(\mathcal I p-Tp\) on new measured rows (each polynomial is evaluated at its corresponding abscissa). Equivalently, on these coordinates,
\[
            R(p)=A\mathbf f-\big[A p(\mathbf c)-(\mathcal I p)(\mathbf c)\big].           \tag{2}
\]
Indeed the vector \(p(\mathbf c)-\mathbf f\) vanishes on the prefix, and takes the values of \(p\) on the new stages, so lower triangularity and their consecutiveness give (2). On old selected rows its contribution under \(A\) is exactly zero.

Both terms on the right of (2) are in the fixed defect space on the measurements. The second is a combination of scalar primitive discrepancies of degrees at most \(m-2\): \(A\mathbf c^{\odot j}-\mathbf c^{\odot(j+1)}/(j+1)\) is the original stage defect for the extension of the \(j\)-leaf corolla, of size \(j+2\). For the first term, applying \(A\) to a tree weight vector gives its extension. Subtracting the corresponding exact scalar primitive if necessary shows \(A F_{m-1}\subseteq F_m\). Lower grades vanish on the measured rows; the remaining grade belongs to the same space of dimension at most \(d\). This proves \(\operatorname{rank}(R|_{\mathcal P})\le d\). Its kernel is a space of at least
\[
                        m-1-r+\dim F_{m-1,r}-d                                           \tag{3}
\]
polynomials having zero quadrature residual on every selected row.

## Why two successive proper stages cost two dimensions

Write \(B(X)=\prod_{z\ {\rm old\ anchor}}(X-z)^2\). For a polynomial from the kernel, its primitive \(\mathcal I p\) has both value and derivative zero at every old anchor: the value is its exact residual there, and its derivative is \(p\). Thus \(\mathcal I p=Bf\) with \(\deg f\le m-1-2a\). The primitive is injective in the stated characteristic. At the new abscissae \(u_i\), its exactness becomes
\[
 B(u_i)f(u_i)-\sum_{j=1}^k T_{ij}(Bf)'(u_j)=0,\qquad 1\le i\le k.                       \tag{4}
\]
These \(k\) functionals are independent on polynomials of degree at most \(2k-1\). To see this, take a linear dependence with coefficients \(\lambda_i\). The values and derivatives of \(f\) at the \(k\) distinct sites are independent coordinates by Hermite interpolation. The coefficient of \(f'(u_j)\) gives \(\sum_i\lambda_i T_{ij}=0\) because \(B(u_j)\ne0\). The coefficient of \(f(u_j)\) is then \(\lambda_j B(u_j)=0\). Hence every coefficient vanishes. This calculation does not divide by a diagonal or need a sign condition. The common kernel on degree at most \(m-1-2a\) has dimension \(m-2a-k\). Comparing this to (3) gives (1).

The replay checks the one- and two-site confluent determinants over the rationals. For an independent direct check with arbitrary symbolic taps and arbitrary nonzero values of \(B\), it verifies a polynomial right inverse to the functionals in (4) on Hermite data. No assertion about an unrestricted minimum stage count or existence of a new tableau is made. This proof has not been formalized in Lean.

    sha256sum -c SHA256SUMS
    python -B replay.py | diff -u expected.txt -
