# The odd-coefficient obstruction works at every clean Gauss node

**Theorem.** Over a characteristic-zero field, let a strict SDIRK tableau of order at least ten have fifteen stages and exactly one vanishing quadratic defect, at abscissa \(a\). In the canonical weighted quartic on its fourteen dirty pairs, the coefficient of the linear defect term cannot be odd about \(a\). This applies to all five possibilities for \(a\), not just \(1/2\). There is no assumption of reflection, evenness of the scalar quartic, symmetry of the weights, or any particular matching of the two halves.

This is a shared-proof extension of the [centered odd-quartic obstruction](../sdirk-ten-fifteen-reflection-quartic/README.md), supported by exact arithmetic, not a Lean certificate. It does not exclude the general singleton case or change 15–17 over the reals.

## The opening polynomials, before reduction

By the [singleton reduction](../sdirk-ten-fifteen-singleton-feasibility/README.md), \(a\) is a Gauss node, \(\gamma=\omega_a/2\), and the first five rows are dirty. Use \(X=c/\gamma-1,\ Z=2g/\gamma^2,\ Y=2(c-a)=\Gamma+\ell X\), where \(\Gamma=2(\gamma-a)\) and \(\ell=2\gamma\). Let \(r(Y)\) be the monic product of the four retained Gauss factors \(Y-2(\beta-a)\). Under the hypothesis the dirty equation is
\[
                  P(Y,Z)=r(Y)-K YZ-QZ^2,\qquad Q\ne0.
\]
The opening coefficients and primitive formulas of the centered proof are unchanged in \(X,Z\).

Write \(u=X_2\), \(h=1+2u-u^2\), \(y_2=\Gamma+\ell u\), and put
\[
              D=y_2-\Gamma h,\qquad M=r(y_2)-h^2r(\Gamma).
\]
The first two pairs give \(K=M/(hD)\) and \(Q=r(\Gamma)-\Gamma K\). Besides \(u=0\) the only possible zero of \(D\) is \(u=2-\ell/\Gamma\); the replay checks \(\Gamma\ne0\) and \(M\ne0\) at this value for every Gauss choice. The actual second-row defect \(h\) is nonzero.

* **Star opening.** With \(y_3=\Gamma+\ell(2-u)\), the required numerator is
  \[
                 D[r(y_3)-h^2r(\Gamma)]-M(y_3-\Gamma h).
  \]
  Its degree is at most five: the degree-six terms from the monic quartic cancel. Substitution of \(u=0,1,2\) gives zero, so exact division by \(u(u-1)(u-2)\) leaves degree at most two. Those three gaps are already excluded by repeated opening pairs.
* **Arithmetic opening.** Put \(y_3=\Gamma+2\ell u\), \(d=u^3-4u^2-u+2\), \(L=4u^3-12u^2+3u+2\), so \(Z_3=hL/d\). The required numerator is
  \[
       D[d^2r(y_3)-r(\Gamma)h^2L^2]-M L(y_3 d-\Gamma hL).
  \]
  Its degree is at most eleven because the degree-twelve terms cancel by monicity of \(r\). It is divisible by \(u^3\): with \(D=D_1u+O(u^2)\), \(M=M_1u+O(u^2)\), we have \(hL/d=1+4u+O(u^2)\) and \(r(y_3)-r(\Gamma)(hL/d)^2=2M_1u+O(u^2)\). In the two terms the coefficient of \(u^2\) is \(8D_1M_1\) with opposite signs. Thus exact division leaves degree at most eight. The factor \(u=0\) is excluded; \(d\ne0\) in an actual arithmetic opening.

These are polynomial divisions and degree bounds in characteristic zero for **any monic quartic** \(r\), before any Gauss specialization or reduction. Neither uses a parity of \(r\).

## Reuse of the two primitive tests

Use §§2–3 of the centered proof verbatim with the new \(r,\Gamma,\ell\). The shared formula \(\eta Z-j=N(Z-f)\) gives the fourth-clock cubic after removing the three opening clocks. As before, invert the four-pair evaluation on \(1,X,X^2,Z\). The genuine grade-four columns for \(H=XZ,X^3\) give the fifth-pair polynomials after interpolating \(NH\) and the pure quotients; no septic equation or reflection is used. Take their norms along \(P\), exactly divide off the four known clock factors, and test the two remaining quartics for a common root. The alternate defect at each old clock is tested separately. The divisions by the opening factors and the four known clock factors are monic and exact by vanishing at those pairs; the degree bounds follow from the weights in the original proof.

## What the arithmetic establishes

Use Python 3 with SymPy (tested with 1.14.0). Run `sha256sum -c SHA256SUMS`, `python3 ../../tools/verify-inputs-v1.py .` and `python3 -B check.py | diff - exact-replay.log`. The narrow adapter in `check.py` supplies the trace and clock to the generic odd-coefficient quotient kernel in `kernel.py`. The earlier centered bundle remains unchanged.

At **each** of primes 1997 and 2203 all five Gauss nodes are distinct and split. For every node the replay computes its half-weight from its cardinal polynomial and checks the literal exceptional denominator above. It shows the gap polynomials have degrees exactly two and eight with unit leading coefficients. It checks the opening clocks, \(h,d,Z_3\) where needed, the quartic coefficient \(Q\), and the primitive evaluation guards in their respective whole quotients. It checks the fourth cubic's leading coefficient, all values divided at the fourth row, the four alternate defects and the final padded resultant. These are local **unit** checks, not identifications of characteristic-zero roots from finite-field lists.

Since the Gauss roots are locally integral and distinct at these places and the checked leading coefficients are units, a characteristic-zero opening gap and fourth clock are locally integral after the monic equations are formed. All guards and resultant contradictions therefore lift to characteristic zero. No fifth pair is reduced. This proves the theorem at all five Gauss choices.
