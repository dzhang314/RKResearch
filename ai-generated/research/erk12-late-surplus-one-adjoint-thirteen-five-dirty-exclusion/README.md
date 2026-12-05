# No five-dirty thirteen-clock tableau has a minimal interior donor

**Theorem.** In the real nineteen-stage neutral, aligned late-surplus, full-spread, single-escape-length-one chart with a single-clock second adjoint, thirteen distinct abscissae and a minimal interior donor, the forward quadratic defect **cannot be nonzero on exactly five numerical abscissae**. In particular, in the multi-dirty case exactly **six** dirty abscissae are necessary. This eliminates the whole finite five-dirty chart, not merely rational candidates or selected positions of the known half clock. The six-dirty and solitary-dirty cases remain open; there is no unrestricted stage-bound change.

## Find a source that vanishes at every stage seen so far

Work in the minimal donor's units. The [first-clean theorem](../erk12-late-surplus-one-adjoint-thirteen-three-dirty-first-clean/README.md) leaves the initial distinct dirty clocks \(\theta,\sigma,a\), with \(a\) mixed and the first nonzero **clean** stage also at \(a\). The other dirty labels are chosen from the three Gaussian nodes and the second mixed clock \(b\). The known half ratio \(k\) is purely clean. Thus before the next new clock/status pair the only cells seen are clean zero, dirty \(\theta,\sigma,a\), and clean \(a\). Stages repeating these cells are unrestricted.

Let \(P\) be the projective dirty-amplitude polynomial determined by the two mixed moments, with \(P_0=P(0)\ne0\). In the identity below take its actual scale so \(d_i=P(c_i)\) on dirty stages. Define
\[
 W(x)\coloneqq (x-a)\big[P_0(x-\theta)(x-\sigma)-\theta\sigma P(x)\big],
 \qquad J(x)\coloneqq\int_0^x W(y)\,dy.                               \tag{1}
\]
The input \(W(\mathbf c)-\theta\sigma(aI-C)\mathbf d\) is zero on each of the five cells already seen: at clean zero the expression in brackets in (1) vanishes; at the two earlier dirty labels it produces exactly the subtracted defect term; and at \(a\) both vanish regardless of status. Consequently its image under the strictly lower-triangular \(A\) is zero at every row up through the **first new cell**. The vector \(AW(\mathbf c)-\big(J(c_i)\big)_i\) and both \(A\mathbf d,AC\mathbf d\) lie in \(F_4=\mathbf d\mathcal P_2(C)\). Therefore along these rows, \(J(c_i)\) is \(d_i\) times a single quadratic.

There are only four ways to make the next new cell:

* Either of the two as-yet-unseen dirty labels \(x\) may occur. Evaluating \(P,XP,X^2P,J\) at \(\theta,\sigma,a,x\) must give a singular matrix.
* A new nonzero clean cell can occur at \(b\) or at \(k\); then \(J(b)=0\) or \(J(k)=0\). No positive clean fixed row is possible yet: it requires two distinct clean nonfixed predecessors, whereas only \(a\) has appeared. Clean zero is not new.

The unknown common scale of \(P\) cancels from every one of these homogeneous tests. No new numerical stage coefficient has been assumed.

## All four next-cell possibilities fail in characteristic zero

The previous theorem gives twelve initial orders and a degree-preserving exact univariate projection for \(a\). At the selected place above \(10,000,019\) its leading coefficient is a unit, so any true \(a\) is integral. Together with the additional necessary inlet projection its reduction confines \(a\) to a squarefree polynomial of degree six or twelve. For each of these polynomials, the leading \(b\)-coefficient of the first clean quadratic (1) in the preceding theorem is a unit at **every** residual candidate. Thus \(b\) is integral too. Reduce its second clean primitive from that theorem modulo the quadratic in \(b\); the remaining linear coefficient is also a unit on every candidate. This uniquely reconstructs the reduced \(b\) in the entire quotient by the squarefree candidate polynomial, including all higher-degree residue-field factors.

The replay evaluates (1) and the required four-point determinants in that quotient. The gcd with the candidate polynomial is one for **all 24** choices of the next dirty cell, **all 12** other-mixed clean choices, and **all 300** half-clean choices (25 actual compatible fixed pairs). A characteristic-zero tableau would reduce to one of these cases. A next new cell must eventually occur because further actual clock/status pairs are present. This is the desired exclusion.

Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is a written proof and exact arithmetic certificate, not a Lean theorem.
