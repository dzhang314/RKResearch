# Literal reflected arithmetic: the second normalized defects cannot be opposite

**Result (2026-11-28).** Over every characteristic-zero field, assume an all-dirty strict ten-stage SDIRK order-eight tableau has exactly eight clock labels, D/S endpoint multiplicities, one doubled label in each actual opening triple with different visible labels, and both openings genuinely arithmetic. The two normalized second residuals cannot be negatives of one another. Together with the [same-read exclusion](ARITHMETIC-SECOND-DEFECT-SAME.md), this proves their squares differ. These are normalized forward/actual reflected reads before multiplying the rear by \(\lambda\); the result does not say the physical square of a particular original defect equals its reflected counterpart.

## Complete conic chart

Let \(u,v\) be the two true gaps. Set \(x=u-1,y=v-1\). The opposite-read equation
\(\kappa(u)+\kappa(v)=0\), with \(\kappa(w)=1+2w-w^2\), is
\[
x^2+y^2=4 .
\]
At \(x+2=0\), the field condition gives \(y=0\); this is the literal exceptional gap pair \(u=-1,v=1\), checked separately for each placement. On the rest of the conic set \(t=y/(x+2)\). The exact identity
\((x+2)^2(1+t^2)=(x+2)^2+y^2=4(x+2)\)
gives \(1+t^2\ne0\), and thus
\[
  u=\frac{3-t^2}{1+t^2},\qquad
  v=\frac{1+t^2+4t}{1+t^2}.
\]
This parametrization is valid over the given field without positivity, taking both signs of \(y\) and not assuming roots of any additional polynomials. In particular the proof does not discard complex-field points by a positivity claim on \(1+t^2\).

## Exact exceptional checks and projection

Use the [genuine original four-row ingress](FRONT-ARITHMETIC-OTHER-CONSTANT.md) with \(F\) now affine of nonzero slope. The rear D is the physical second or third reading: \(d=h-kv\) with \(k=1\) for A2 and \(k=2\) for A3. Keep both placements. No rank assumption is imported from the equal-gap case. The exceptional pair is eliminated by directly substituting both physical gaps and checking the resulting exact \(h\) rows and true guards. There is no assumption that the rear quadratic fit has degree two; the exceptional case in particular permits \(v=1\).

For the conic parametrization, clear the powers of the single true nonzero \(1+t^2\) denominator and substitute into the original phase guards and paid graph \(G\), augmented row \(012\), Cramer numerator graph \(Z\), and affine minor \(01\). The replay groups monomials by total exponent in \(u,d\), making all added homogenizing powers explicit. The guarded exact \(t\)-resultants of \(G\) with \(012,Z,01\) have \(h\)-degrees:

| Actual reflected phase | Projection degrees | Common \(h\)-gcd |
|---|---|---|
| A2 | 994, 994, 1242 | unit |
| A3 | 910, 910, 822 | unit |

Only genuine true guards are removed. Thus no characteristic-zero point of the conic, exceptional or otherwise, satisfies the needed actual rows. Nonzero constant \(F\) and \(F=0\) were already handled in the same chronology. No unrestricted stage count is claimed.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8 with the same optional `RK_MP_LIB`:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_second_conic.py

The equations and the denominator checks are source proofs; the resulting projections are independently replayable exact rational arithmetic.
