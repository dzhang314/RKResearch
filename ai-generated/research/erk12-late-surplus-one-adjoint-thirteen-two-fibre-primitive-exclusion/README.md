# Scalar primitives exclude the thirteen-clock aligned Gaussian prefix

**Theorem.** In the real nineteen-stage thirteen-clock minimal-interior-donor chart with two cubic-varying fibres, suppose exactly one of those two fibres is Gaussian. Then at least one of the other two Gaussian labels has cubic value **different** from \(P(z)=z^2(z-2)/4\) in the original normalized tableau. This excludes the entire balanced subchart of the [nine-stage prefix theorem](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-balanced-prefix/README.md), for either type of varying Gaussian. It does not exclude the one-Gaussian case as a whole or change the unrestricted real stage count.

## Integrating a defect on the original initial stages

Use normalized abscissae \(z=c/s\), \(L=A/s\), \(Z=C/s\), and let \(\theta=f/s\) be the dirty abscissa. Suppose both regular Gaussian labels are aligned. The prefix theorem puts all five nonfixed clean labels and both different cubic classes on each varying label before the first positive fixed abscissa. Call these five normalized labels \(x_1,\dots,x_5\). On their numerical values the space of fibrewise-constant grade-six defects is
\[
   W=\operatorname{span}\{g,Zg,\psi,Z\psi\}\ \subset\ \mathbb R^5.
\]
Here \(g=(Z-2I)(Z-hI)\mathbf v\) and \(\psi\) are the two fifth-grade defects from the [two-fibre construction](../erk12-late-surplus-one-adjoint-thirteen-two-cubic-gauss-exclusion/README.md). The omitted fifth generator \(\mathbf d\) is supported only at the dirty abscissa. All four listed generators vanish there and on fixed fibres. In particular their restrictions to these five labels remain independent. Both \(g\) and \(\psi\) have zero Gaussian mean and their restrictions are linearly independent.

For five values \(u=(u_j)\), let \(T_u\) be the polynomial of degree at most five with \(T_u(0)=0,\ T_u(x_j)=u_j\), and let \(J u\) be the five values of its primitive \(\int_0^x T_u(y)\,dy\). The key constraint is
\[
                          Jg,\ J\psi\in W.                              \tag{1}
\]
To see this, take the actual defect vector \(\mathbf k=g\) or \(\psi\) and interpolate its numerical values by \(T=T_u\), where \(u\) is its restriction to the five labels. The actual vector
\[
    \left(\int_0^{z_i}T(y)\,dy\right)_{i=1}^{19}
       -L T(\mathbf z)+L\mathbf k
       -\frac{2T(\theta)}{\theta}\mathbf v
\]
is a defect of grade at most six. Indeed the first two terms are a linear combination of ordinary scalar moment discrepancies through degree five, and \(L\mathbf k\) extends an actual fifth-grade defect. On each clean row of the initial prefix the earlier clean sites satisfy \(T(z_j)=k_j\). At the dirty abscissa \(k_j=0\), and its total incoming coefficient in this row is \(-2v_i/\theta\). Thus the last three terms sum to zero there; the vector takes the primitive value, not an approximation to it. It has the same primitive value on both observed cubic classes of each varying label. On such a fibre every sixth-grade value is affine in \(v_i\), so constancy on these two classes implies constancy on the *whole* fibre, including any physical stages outside the prefix. Every other fibre has local dimension one. Restricting the resulting fibrewise-constant defect to the five labels proves (1). The argument requires both observed classes before the first fixed stage, not just knowledge of the numerical abscissae.

## Two rank tests, with no unknown stage coefficient

Let \(D=\operatorname{diag}(x_1,\ldots,x_5)\) on numerical labels. In addition to \(g,Dg,Jg\), the five values \(m_j=F(sx_j)\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), lie in \(W\). This follows from the fixed marker \(F(\mathbf c)-\mathbf e_{19}\): all five labels are nonfixed, and the marker is constant on the two varying fibres. The numerical values of the first defect are known without prescribing either of the two cubic classes at either exceptional label:
\[
                      g_j=(x_j-h)x_j^2(x_j-2)^2/4 .
\]
This uses the alignment assumption at the two regular Gaussian labels, the known value at \(1\), and the vanishing factors at \(2,h\).

For each of the twenty label assignments from the prefix theorem, form the four-by-five matrix with rows \(g^\top,(Dg)^\top,m^\top,(Jg)^\top\). The exact replay gives it rank four. Its signed maximal minors give a nonzero column \(\ell\) with \(W=\ker\ell^\top\). If \(\omega\) is the vector of Gaussian weights on these five labels, extended by zeros, the four-by-five matrix
\[
                   \begin{pmatrix}
                      \ell^\top\\ \ell^\top D\\ \ell^\top J\\ \omega^\top
                   \end{pmatrix}
\]
must annihilate **both** \(g\) and \(\psi\). Its first two rows follow from the definition of \(W\), the third from (1), and the last from the true donor. Yet the exact replay finds rank four again in every assignment. Its kernel is only one-dimensional, contrary to the independence of these two Gaussian-mean-zero defects.

The label assignments are the fifteen choices of the donor and the resonant Gaussian label, plus five choices when the other changing label is the Gaussian midpoint. The verifier constructs \(J\) by integrating the five Lagrange basis polynomials with value zero at the origin. All abscissae and entries lie in the specified common number field. At the compatible place above \(10{,}000{,}019\), the verifier checks every interpolation or clock denominator, every signed cofactor vector, and its asserted annihilations. Each nonvanishing maximal minor therefore proves rank four in characteristic zero, with no assumption on integrality of unknown tableau coefficients. The half clock need not be independently enumerated in these tests: its only use was the exactly cancelled dirty sum in (1).

Run the shared input verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a scoped original-tableau proof with exact replay, not a new Lean certificate.
