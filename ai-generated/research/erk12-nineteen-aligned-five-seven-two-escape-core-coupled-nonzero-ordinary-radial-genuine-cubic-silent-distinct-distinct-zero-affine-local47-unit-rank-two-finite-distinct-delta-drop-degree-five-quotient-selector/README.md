# First exact divided-Bézout support pilot: one authenticated degree-five block

**Scope.** Test only the \(\mathrm{TRI}\) block \((d_T,d_r)=(5,2)\), scale wire \(\texttt{12150c121401}\), from the shared paid regular real width-nineteen zero-affine finite-distinct unit-marker rank-two \(47\)-chart, keeping \(B_4\ne0\) and the separate \(\Delta=0\) residue case. This is the first nontrivial small coefficient algebra, not the degree-1642 block and not the scale envelope as a whole. A fixed \(T=5\) calculation is an independent implementation holdout only. No global \(N'(T)\), \(F,M\), or physical tableau is reconstructed. Unrestricted real ERK12 remains **19–20**.

## 1. Literal input and a small evaluator

Recover the seven normalized scalars from the original TRIPLES record and read all three **full polynomial** quotient wires from the [observed division receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-high-minor-remainder-selector/receipt.txt). The replay multiplies each quotient by the literal \(\Delta\) and verifies \(U_iV_j-U_jV_i\) over \(\mathbb F_{47}[T,r]\) before reducing in any quotient. Use \(W=(0,W_{01},W_{02})\). In the pencil formulas of the [degree-544 proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-homogeneous-pencil-scale-cap-544/README.md), write
\[
 A'=-D_4\tau-P+D_3\sigma,\quad B'=D_2\sigma-J-D_4P,\quad
 \Gamma'=D_1\sigma-K-D_4J,\quad C'=D_3P+D_4J-D_2\tau+K-D_1\sigma .
\]
Here \(A_N=\tau^2+\sigma A'\), \(B_N=P\tau+\sigma B'\). Expanding the universal \(\sigma^4\) numerators and canceling their exact factor \(\sigma\) gives explicit cubic evaluators with **no** division at a candidate:
\[
\begin{aligned}
 \mathcal C_2&=2P\tau B'+\sigma(B')^2+A_N C'-A'P^2,\\
 \mathcal C_3&=2J\tau\Gamma'+\sigma(\Gamma')^2
  +A'(PK-J^2)+A_N(D_2J-D_1P)-B'\tau K-B_N(\sigma D_0-D_4 K).
\end{aligned}
\]
The high leading coefficients are \(f_3=U_2^3\), \(g_3=U_2(U_1^2-U_2U_0)\); these are checked independently in every tested quotient.

For the ordered cubic resultant use the symmetric \(3\times3\) Bézout matrix displayed in the proof, with the last column replaced by the exact expressions \(c_{3j}/U_2=U_2^2g_j-(U_1^2-U_2U_0)f_j\). The program uses the negative of its determinant (the ordered resultant sign). No evaluation of a \(U_2\) inverse occurs. In **each** small quotient it compares the entire two-coordinate determinant pair, before any scalar norm or gcd, with the literal six-row Sylvester determinant whose last column has been divided in the same way. It also checks that multiplying this result by \(U_2\) gives the literal **undivided** determinant. This is full comparison in the quotient algebra, not equality of a possibly coincidental scalar norm. It covers every split component and any zero divisor, including a repeated \(r\) root. The six-row comparison is confined to the bound of this pilot: degree-at-most-five \(T\) moduli and the one fixed linear holdout.

## 2. Holdout and complete small-block classification

At \(T=5\) the [pinned witness](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-rank-two-finite-distinct-delta-drop-j3-t5-dual-witness-selector/receipt.txt) gives ordinary \(\operatorname{Res}(F_2,J_3)=18\) and \(22\) from the exact Euclidean chains at \(r=1,19\) (first polynomial \(F_2\), second \(J_3\)). The first chain gives \(-30\cdot36^3\cdot28^2\); the second gives \(-10\cdot40^2\cdot27^2\cdot26\), respectively. Passing to the projective unnormalized pencil contributes \(U_0^9\): the two \(\sigma^3\) scalings give \(U_0^{18}\) and the actual unit affine parameter change gives \(U_0^{-9}\). Dividing the literal column contributes \(U_2^{-1}\), both \(U_2\) values units there. The expected divided \(G'\) values are \(28,34\); the outer padded product \(4^{34}\cdot28\cdot34\) is \(6\), and dividing the known values \(q_0(5)^{17}q_2(5)^{34}\) gives \(N'_{\rm off}(5)=18\). The driver checks this independently along with both exact literal determinant comparisons. It does not reopen or retest physical \(T=5\) ingress.

Take the [authenticated degree-five scale block](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-canonical-scale-envelope-and-rank-zero-from-receipts/README.md) only, remove any already named \(q_0,q_2,T-5\) intersections for the present scoped test (a genuine previously excluded \(T\) set in the indicated \(\Delta\)-drop branch), and divide into four pairwise disjoint squarefree subblocks by successive gcds with \(d_2,d_1,d_0\) for \(\Delta=d_2r^2+d_1r+d_0\):

* With **unit \(d_2\)**, use the free rank-two quotient by the monic quadratic, without a discriminant inversion. For \(G'=g_0+g_1r\) and monic relation \(r^2+b r+c\), its norm is \(g_0^2-b g_0g_1+c g_1^2\). Its gcd with the scale block retains exactly the necessary geometric scale support (all omitted leading/scalar factors are units on this block).
* With \(d_2=0\) and **unit \(d_1\)**, use the one true finite root \(r=-d_0/d_1\). The same determinant comparison is run at that value. Its support gcd does not retain an artifact at \(r=\infty\).
* With \(d_2=d_1=0,d_0\ne0\), no finite \(\Delta\)-root, so empty in this branch.
* With **identically zero \(\Delta\)**, retain the entire subblock OPEN, with no degree assumption about the true \(r\).

The exact quotient factors, support wires and classification are printed. If the pilot is empty, only the stated part of this one block was eliminated; no computation on the other ten archived arrays is inferred.

## 3. Projected large-block cost, and the held boundary

The fast evaluator reports deterministic counts of rank-two products and modular \(T\)-products, explicitly separated from the small six-row comparison costs. For a prospective degree-1642 coefficient modulus the same fast kernel uses the same bounded degree-three pencil arrays and the same single \(r\)-quadratic, varying only the native \(T\)-polynomial multiplication length. A pair product costs six modular \(T\)-products (degree before reduction at most \(3282\)); fewer than 500 pair products suffice for the displayed bounded cubic expressions, the three-row determinant and its preparatory terms. Thus a conservative work budget is at most about 3,000 such native modular products plus a handful of univariate inverses, gcds and normalizations per live branch. This is an operation envelope, not a measured runtime or authorization. A future large block need not rerun any six-row oracle, since the equality is proved and checked on the small full quotient here. Neither this selector nor the underlying proof expands the global nested polynomial.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 20s python3 replay.py /path/to/ai-generated/research

One fixed call, Python 3.10+ with python-flint 0.9.0, 15 seconds wall / 13 seconds CPU, 1 GiB address space, 16 KiB output and 256 KiB authenticated reads. The evaluator rejects moduli of larger degree. No fallback or alternative block is enabled. A checksum, oracle, cap, or identity failure is not mathematical evidence. The wrapper exits after output flush only once all checks return, avoiding FLINT context teardown. No worker execution.
