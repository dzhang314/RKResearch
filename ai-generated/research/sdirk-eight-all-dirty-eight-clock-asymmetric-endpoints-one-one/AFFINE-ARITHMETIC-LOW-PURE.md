# Two exact low-pure-fit exclusions in the arithmetic/different-double chart

**Result (2026-11-28).** Over every characteristic-zero field, consider the all-dirty eight-clock strict ten-stage SDIRK order-eight chart with doubled front and singleton rear endpoints, one doubled label visible in each actual end triple, and different visible doubled labels. The front triple is true arithmetic. Two additional subcharts are excluded: the quadratic front defect fit \(T\) has degree at most one; or the pure quartic relation \(L_4=\Phi T\) is an identity. All three actual reflected phases are covered. Together with the [constant-profile exclusion](FRONT-ARITHMETIC-OTHER-CONSTANT.md), these leave genuine affine \(F\), genuinely quadratic \(T\), and nonsplit pure quartic as necessary in this arithmetic chart. They do not exclude the full chart.

## True linear or constant front defect fit

Use the paid chart and literal rows in the [arithmetic companion](FRONT-ARITHMETIC-OTHER-CONSTANT.md), now allowing genuinely affine \(F\). Let \(u\ne0\) be the actual front arithmetic gap, and write \(w=t-a\) in the front fit. Its interpolants at \(0,u,2u\) are determined by the real physical residuals \(1/2,\kappa(u)/2,q_{\rm tap}(u)/2\). If
\[
D_0(u)=-2+u+4u^2-u^3,\qquad C(u)=4u^3-12u^2+3u+2,
\]
then the exact numerator identity is
\[
-\kappa(u)C(u)-(1+4u-2u^2)D_0(u)=2u^2(u-2)(u-1)^2 .
\]
Thus the actual quadratic coefficient is \((u-2)(u-1)^2/(2D_0(u))\), and degree at most one forces \(u=1\) or \(u=2\) under the genuine gap and pole guards. The fit for \(u=1\) is affine nonconstant and for \(u=2\) constant. No sign or order structure is used.

For the genuinely affine \(F\) branch, specialize those two exact gaps into the original graph and paid affine rows, including the determinant relations of the companion. The nonzero slope of \(f=F/B\) is an additional true guard in this replay, so the constant case is not silently discarded. The exact \(h\) resultant gcd is a unit for both gaps in reflected A2/A3 and for \(u=1\) in reflected star. Reflected star with \(u=2\) leaves a single irreducible degree-51 factor and the simple place \(p=13,\bar h=8\) has full nominal \(d\)-degree in a row and joint residue \(d\)-gcd one. No vanishing resultant is treated as a nonzero projection. This completes the degree-at-most-one chart, since nonzero constant \(F\) and \(F=0\) were excluded separately.

## Identity of the pure quartic product

Independently assume the identity \(L_4=\Phi T\). Since \(\deg\Phi\le2\), this forces the just-displayed quadratic coefficient \(A\) of \(T\) to be nonzero even without an assumption about \(F\). In the ordinary centered variable,
\[
T(t)=1/2+(1-u/2-Au)(t+h)+A(t+h)^2.
\]
The two remainder coefficients when dividing \(L_4\) by \(T\) must be zero. The replay independently checks the fit at the actual two singleton front rows, the denominator support in this division, and the two guarded primitive h/u polynomial shapes \((4,8)\) and \((3,7)\). Their exact \(u\)-resultant leaves two irreducible \(h\)-factors, of degrees 12 and 6. No extra unused splitting assumption on the quartic is made.

All six characteristic-zero coefficient fibres (two factors and three rear phases) have a preserved simple reduction giving a full nominal \(u\)-degree and a unique common residue \(u\), followed by full nominal \(d\)-degree and a unit common \(d\)-gcd in the original paid rows:

| \(h\)-factor degree | \((p,\bar h,\bar u)\) | All rear phases |
|---:|---|---|
| 12 | \((23,15,22)\) | \(\gcd_d=1\) |
| 6 | \((17,7,3)\) | \(\gcd_d=1\) |

As in the [front-star rank-loss proof](FRONT-STAR-OTHER-RANK.md), these are successive integral \(p\)-adic reductions after choosing a simple \(h\) place and extending the embedding. Stable full nominal degree forces integrality of \(u\), then \(d\). The one-variable gcds exclude all roots over algebraic residue extensions; no true guard is inverted at the terminal residue place. The source checks all actual rear phase formulas, and this split-product exclusion does not require nonconstant \(F\).

## Replay

Use Python 3, SymPy 1.14 and python-flint 0.8, with the optional deterministic `RK_MP_LIB` from the constant-profile packet:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_arithmetic_linear_T.py
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_split_T_rear.py

These are exact source and arithmetic certificates, not kernel proofs of physical rank ingress or unrestricted bounds.

The independent [Lean core](../../lean/RKCert/Research/SDIRKEightAsymmetricArithmeticFrontCore.lean) verifies the exact numerator identity and the guarded linear-gap conclusion on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. For the implication, the no-zero-products condition and the live integer 2 are explicit.
