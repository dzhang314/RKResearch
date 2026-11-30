# The actual star fourth quadratic has strictly positive leading coefficient

In the [noncubic literal star opening with actual silent eighth](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-d2-closed/README.md), the fourth pure-profile comparison polynomial D(Y) has **positive**, not merely nonzero, quadratic coefficient at every real γ. The proof works over every ordered field. It does not read either terminal row, assume equal original output weights, or assume a sign for γ. It excludes this earlier singular affine-coprime edge independently, not the remaining regular noncubic star, arithmetic head, entire affine placement, or unrestricted ten-stage case.

The two normalized star clocks a,b satisfy a+b=4, ab=2, a≠b and h(a)=(a−1)/2, h(b)=(b−1)/2. Thus (a−1)(b−1)=−1. The actual fourth cubic head has leading coefficient −1/8, as follows directly from the [literal four-stage calibration](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-u0-closed/README.md). Let l be the affine interpolant of L₄(γa)/h(a), L₄(γb)/h(b), with slope m. Then

    D(Y)=[L₄(γY)−l(Y)H₄(Y)]/[(Y−a)(Y−b)],    d₂=γ⁴+m/8.

The denominator is monic; no evaluation of D at a root is used. For P(x)=70L₄(x)=70x⁴−140x³+90x²−20x+1 one has

    35 m = 1400γ⁴−840γ³+180γ²−20γ+1.

Indeed reduce P(γa),P(γb) modulo a²−4a+2=0 and b²−4b+2=0. Both have the same affine remainder E+F·Y, where E=−1960γ⁴+1120γ³−180γ²+1 and F=3360γ⁴−1960γ³+360γ²−20γ. Since (a−1)(b−1)=−1, the actual two head readings give (a−b)35m=(a−b)(E+F). Only their known distinctness is canceled. Consequently 280d₂=1680γ⁴−840γ³+180γ²−20γ+1 and

    2304·280 d₂ = 945(8γ−1)⁴ + 10(72γ−11)² + 149 > 0.

The [stock Lean module](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarFourthPivotPositive.lean) proves the generic polynomial remainder, head comparison, reduction from the actual calibrated slope, completion of squares and final strict positivity over an abstract linearly ordered commutative ring. The normalized RK head premises and cancellation of a−b in the field are as above. Run `python -Bu certify.py` (stdlib only) to reconstruct the affine slope independently by actual division at both quadratic-field nodes and multiply out the sum of squares. Run `python stock.py LEAN EMPTY_DIRECTORY` to build and import the five public theorems. This replacement is a real/ordered proof, not by itself an exclusion over the complex roots of the quartic.
