# The degree-seven endpoint/trace pivot loss is impossible

Keep the strict ten-stage, all-dirty, exactly-eight-label, opposite doubled-endpoint, balanced arithmetic/arithmetic assumptions of [the linear graph ingress](../LINEAR-INGRESS.md), over any characteristic-zero field. This packet eliminates the **actual zero endpoint/trace pivot** \(c_2-h^2c_0=0\), not the regular branch.

By [the endpoint rank calculation](../ENDPOINT-PIVOT.md), on the true nonzero \(L,m\) guards the vanishing pivot is exactly the irreducible degree-seven equation
\[
 8h^7-48h^6-444h^5+1100h^4-150h^3-2052h^2-1263h-219=0 .
\]
This is one abstract coefficient field \(K\) over \(\mathbb Q\); all its characteristic-zero embeddings are governed by the same algebraic identities. The replay uses the **exact characteristic-zero** graph and folded resultant polynomials from the previous linear ingress, which are necessary for both true arithmetic end heads including their phase, label, affine, and coprimality guards. It does not infer nonexistence from merely having no points in a prime field.

## Joint degree-stable place

The polynomial for \(K\) has a simple root \(h=3\) at prime 19, preserving degree seven. Thus there is a \(19\)-adic embedding of \(K\) reducing \(h\) to 3. Any algebraic field extension needed for the stages can be extended to a place above it. The true \(h\) guards and the \(h\)-only common projection factors \(J_0\) from the exact folded calculation are all proved coprime to the degree-seven polynomial. In particular \(J_0(h)\ne0\) on this branch, not a removed possible rank component.

The remaining choices are whether the exact pair-sum factor \(C_*(h,s)\) vanishes, where \(s=u+v\) is the actual arithmetic gap sum:

- **\(C_*\ne0\).** Both reduced exact \(s\)-projections after division by \(J_0C_*^2\) must vanish. At the simple place their reductions have full nominal degrees 35 and 40, and their gcd is a unit. Thus their characteristic-zero resultant at \(h\) is nonzero, forbidding a common root over every extension of \(K\).
- **\(C_*=0\).** It has degree ten in \(s\), unchanged at the chosen place. Its gcd with the exact linear-subresultant leading \(\ell\) is a unit after reduction. Thus a legitimate \(C_*\) root cannot have \(\ell=0\). The earlier exact pseudo-division argument, which distinguishes a true point from a zero-slope root with the same sum, then requires both the degree-four quotient graph and affine minor \((0,1)\). Their nominal \(p\)-degrees stay full after reduction (\(p=uv\)); the reduced inner resultant is a degree-240 polynomial in \(s\) and has unit gcd with \(C_*\). Because \(C_*\) keeps full degree and all coefficients are integral at the place, this certifies that the corresponding exact pair in \(K[s]\) cannot have a common root in any extension.

Indeed the two modular coprimality tests can equivalently be read as tests on a true unit-leading polynomial of the exact coefficient field. A common root in any extension would be integral at the place: after dividing by the unit leading coefficient it is a root of a monic integral polynomial. Reducing it, even in an algebraically closed residue extension, contradicts the unit gcd. For the inner resultant the nominal degrees in \(p\) are explicitly checked before reduction, so it is the reduction of the exact determinant. This covers singular specialized p roots, rather than assuming any degree survives separately at each actual \(s\). Coefficient denominator integrality is checked directly.

These two possibilities for \(C_*\) exhaust the actual loss case. Thus the endpoint and paid trace normalization on the linear opposite arithmetic chart always uses its regular nonzero pivot.

Run **SYMPY_GROUND_TYPES=flint python check_degree7_fold.py** with SymPy 1.14 and Python-FLINT 0.8. The script imports the already frozen parent **check_linear_fold.py** to replay its exact minors, common factors and pseudo-division. This proof is exact and does not presume positive weights, ordered fields, simple roots of the physical projection, or nonzero grouped D masses. It is not a complete Lean theorem or a new stage-floor increase.
