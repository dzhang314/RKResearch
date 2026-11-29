# Exact ordinary order twelve in 22 strictly explicit real stages

The [literal tableau](candidate22.json) has 22 distinct strict physical rows and satisfies all **7,813 ordinary rooted order conditions through twelve**. Its size-thirteen bush has factorial-normalized defect **\(1/731808\)**. This improves the fully reproducible [24-stage exact rational tableau](../erk12-twenty-four-forward-alias/README.md). It neither claims minimality nor beats a distinct real upper of 21 if that number has a separate certificate.

The real coefficient field has basis \(g^i h^j k^l\) for \(i,j,l\in\{0,1\}\), indexed by \(i+2j+4l\), with
\[
 g=\sqrt{15},\qquad h=\sqrt{495-66g},\qquad k=\sqrt{495+66g}.
\]
Take the positive branches of all three. Both inner radicands are positive. This field has degree eight: both radicands have nonsquare rational norm \(33^2\cdot165\) over \(\mathbb Q(g)\), and their product equals that rational value and is not a square in \(\mathbb Q(\sqrt{15})\). A rational square from the latter field has square class either 1 or 15. Thus the two quadratic square classes over \(\mathbb Q(g)\) are independent. [radical.py](radical.py) uses exact tower operations and nested conjugates for division.

## Exact construction and full order argument

The first eleven rows are the actual nine-row grade-five prefix and two genuine new integrals of its grade-five decoder. The scalar mesh consists of seven Lobatto sites
\[
 X=(0,(1-k/33)/2,(1-h/33)/2,1/2,(1+h/33)/2,(1+k/33)/2,1).
\]
Their literal cardinal weights \(\lambda_i\) satisfy all twelve scalar moments. Use the six-row reverse seed and bridge with rough clock \(1/2\) and final mixed clock \(y_1\), where \(y_i=1-x_i\). Its lower decoder \(\Pi_R\) is exact on words on the constant vector through length three, using reverse extension and multiplication by its clock. Let \(V\) be the two-dimensional actual polynomial discrepancy space at length four. Its evaluations at \(y_1,y_4\) are independent.

The forward decoder \(\Pi_F\) pays every genuine rooted derivative through size six. Its actual size-seven polynomial discrepancies \(\rho_t=g_t-\Pi_F\Phi_t\), where \(g_t(X)=|t|X^{|t|-1}/t!\), span a four-dimensional space \(U\) vanishing at both endpoints. The first new forward clock is \(x_2\). For the second, let \(\sigma_*\) span the kernel of evaluation at \(y_1\) in \(V\), put \(J(X)=\prod_{i\notin\{1,4\}}(X-x_i)\), and use
\[
 b_*=
 \frac{\int_0^1 XJ(X)I_{1-X}\sigma_*\,dX}
      {\int_0^1 J(X)I_{1-X}\sigma_*\,dX}.
\]
The divisor is checked nonzero. The structural replay checks on the actual forward trees that \(J(X)(X-b_*)\) belongs to \(U\).

The reverse scalar rows use \(I_{y_i}\Pi_R\) and genuine first-excess measurements at sites 1 and 4. Exact correction functionals \(T_i\) satisfy
\[
 \sum_i\lambda_i\rho(x_i)T_i(\sigma)
 =\int_0^1\rho(X)I_{1-X}\sigma\,dX
 \quad(\rho\in U,\,\sigma\in V).
\]
The four used correction sites detect \(U\) by evaluation. The second measurement site may use only the first measurement in its own correction; the displayed choice of \(b_*\) makes the corresponding pairing of \(J(X)(X-b_*)\) with \(\sigma_*\) exactly zero, so the forbidden self-tap vanishes. All other corrections are later than both probes. The two probes read actual scalar-row data minus the original decoder, and vanish on shorter words. Each original reverse donor has a negative copy with identical incoming row to cancel its contribution. Measurement formulas let the scalar and the negative copies at a shared clock have identical outgoing taps per signed mass; after the weighted transpose, this is a literal whole-row equality.

Let \(L\) be the strict reversed matrix and \(T\) its weighted transpose in primal order: \(\beta_j T_{ji}=\beta_iL_{ij}\). The forward attachment is \((I-TE)\Pi_F\), with \(I,E\) primitive and value at the actual primal clock. The suffix derivative error created by a forward child \(t\) is \((TE-I)\rho_t\), zero below size seven. Two such source factors cannot appear through size twelve. Moving each propagated single source against the weighted transpose gives a reverse word of length \(d\le11-|t|\). For \(d\le3\), the two contributions cancel by exact lower decoding, scalar quadrature and polynomial Fubini. At the only remaining top case \(d=4, |t|=7\), the lower term's scalar row values are still true because corrections see only shorter words, and the longer primitive error is canceled by the full \(U\times V\) pairing above. The polynomial products have degree at most eleven by the size count. This treats all rooted shapes. Literal whole-row folding reduces 30 virtual and forward rows to 22 distinct physical rows, merging both forward endpoints.

## Reproduce

Run `./replay.sh` with Python 3 and a C++17 compiler linked to GMP. The readable generator uses only the Python standard library, tests all guards, reconstructs the exact literal and compares it byte-for-byte. The [independent graft program](replay_graft.cpp) differentiates the literal strict tableau using unnormalized rooted recursion, clears all denominators, and checks every ordinary tree via leaf insertion at every vertex. It uses nested integer Karatsuba rather than the generator's multiplication table. Its checks do not assume the structural proof. A separate exact check records the nonzero next-order bush. No floating fit or native Lean result is claimed here.
