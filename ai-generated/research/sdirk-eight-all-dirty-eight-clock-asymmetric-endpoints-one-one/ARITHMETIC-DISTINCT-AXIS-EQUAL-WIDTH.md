# Singular distinct-axis arithmetic: the equal-width factor is impossible

**Result (2026-11-28).** In the all-dirty eight-clock strict ten-stage SDIRK order-eight chart over any characteristic-zero field, with D/S physical endpoints, exactly one different doubled label visible in each true arithmetic end triple, assume the pure quartic fit is singular. The previously excluded [lower reflected fit](ARITHMETIC-REFLECTED-FIT-DEGREE.md), [proportional fit](ARITHMETIC-PROPORTIONAL-RANK.md), and [common axis](ARITHMETIC-PARALLEL-AXIS-RANK.md) leave two genuinely quadratic independent residual fits with distinct axes. This packet excludes equal discriminant-width in those distinct axes, covering both actual reflected A2/A3 positions of the other double. It also gives an exact pure symmetric projection onto a single remaining irreducible curve of bidegree \((53,53)\). The point constraints over that curve are open.

## Folded pure rank equations

Let \(u,v\) be the actual front and reflected arithmetic gaps and \(r=(u-1)^{-1},s=(v-1)^{-1}\). Both gaps differ from 1 and 2 by the prior exact degree exclusions. Set \(p=r+s,q=rs\). As before \(a=-h,b=h\) are physical endpoints, \(T,R\) are actual residual fits, and \(\Phi,\Psi\) are the measured reciprocal fits \(L_4/g,L_4/g^\star\). All four are quadratics or below, and \(T,R\) are genuinely quadratic and independent. The paid equation is \(\Psi=\lambda\Phi-JT+J\lambda R\), and singularity gives
\[
   \det(\Phi,T,R)=0,\qquad \det(\Psi,T,R)=0 .
\]
After clearing true guards, the replay checks that the second determinant numerator is the first with \(r,s\) exchanged, up to a nonzero constant. Exchanging the two gaps and negating the polynomial time variable exchanges the two measured pencils; this is not a stage permutation. The verification uses both actual arithmetic phase laws independent of whether the doubled rear label is second or third.

Since \(r-s\ne0\) by earlier equal-gap/offset exclusions, use the symmetric sum and exact divided difference to obtain two more necessary rows. In \((h,p,q)\) they have degrees \((6,8,5)\), \((6,7,5)\). Their exact \(h\)-resultant has \((p,q)\)-degree \((60,58)\), and factors into:

* \((p-q-1)^3\), forbidden by \((r-1)(s-1)\ne0\);
* the irreducible \((4,2)\) invariant
\[
 I=(q-p+1)\bigl(p^3+6p^2+13p+14-(2p+6)q\bigr)-8
\]
up to scale, which is \(\Xi(r)=\Xi(s)\) and must genuinely be checked;
* one irreducible factor of bidegree \((53,53)\).

Here \(\Xi\) is the discriminant-width of the normalized monic residual polynomial as calculated in the proportional packet. Equality of widths alone does **not** imply proportionality when the axes differ.

## Exact removal of the proportional axis root on the width curve

On \(I=0\), putting
\[
 h_0=(p^2-2q+3p+2)/2
\]
would give equal axes and equal monic constants, making the two fits proportional. It yields a known \(h\)-root of both pure rows, not an admissible actual physical point in the distinct-axis chart. The replay divides both folded sextics by the **monic** factor \(h-h_0\) with polynomial \(p,q\) coefficients and verifies both remainders vanish modulo \(I\). Consequently on \(I=0\) with actual \(h\ne h_0\), the two quintic quotients must vanish, without assuming any other pivot is nonzero.

Their nominal \(h\)-resultant, after true base guards, has bidegree \((82,62)\) in \(p,q\). Combine it with \(I\) by an exact \(q\)-resultant. The retained \(p\)-degree is 188: one irreducible degree-159 factor, plus \((p+2)^2(p+3)^{27}\). At \(p=-2\) the exact joint \(q\)-gcd is \(q-1\), excluded by \(q+p+1=(r+1)(s+1)\ne0\) from \(u,v\ne0\). At \(p=-3\) the invariant forces \(q=0\), impossible for the actual nonzero reciprocals. These are exact characteristic-zero guard exclusions, not modular ones.

## Full finite-degree fibre, with both physical reciprocal assignments

On the degree-159 factor, \(\ell=11,\bar p=4\) is a simple place with leading degree intact. The original reduced \(q\) equations keep their full nominal degrees, two and 62, and their gcd is \(q+5\). Hence \(\bar q=6\). The monic equation \(X^2-\bar p X+\bar q=0\) has exactly the two simple roots \(5,10\) even over the algebraic closure of the residue field. Retain both assignments \((\bar r,\bar s)=(5,10),(10,5)\).

The two quintic \(h\)-rows keep degree five at this pair \((\bar p,\bar q)\), so a hypothetical actual \(h\) is integral in any chosen extension of the simple place. Check the original front graph and cleared scale quadratic with the actual rear placement for each of the two ordered reciprocal assignments. The scale gate uses the actual \(T,R\) basis and the nonzero linear/quadratic pivot
\[
   T_1R_2-T_2R_1=A(u)A(v)\bigl(4h+\beta(u)+\beta(v)\bigr) ,
\]
nonzero exactly because the genuine quadratic axes differ. The coefficients of \(\Phi,\Psi\) in that basis give the previous rank-two scale quadratic; clear the linear/quadratic determinant and the genuine graph scale \(\ell_D\) before reducing. The source explicitly checks denominator support. At each of the four combinations (both true A2/A3 placements, both reciprocal orders) the reduced \(h\)-rows have joint gcd one. The conclusion is thus valid over all algebraic residue extensions. No guard or tableau weight is inverted in the reduced field.

There is no conclusion that the bivariate high factor lacks actual points. The remaining singular arithmetic candidates must lie on that high factor and must still satisfy both pure sextics and the original graph/scale/trace equations. This does not touch the independent reflected-star high/high branch.

## Replay and native checks

Python 3, SymPy 1.14 and python-flint 0.8, with optional `RK_MP_LIB` from the previous exact resultants:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_distinct_axis_equal_width.py

The companion `arithmetic_distinct_axis_core.py` contains the actual symmetric fold useful for the next rank-two calculation. The dependency-free `../../lean/RKCert/Research/SDIRKEightArithmeticWidthRank.lean` checks the cleared width-at-axis converse, exact axis division cancellation, and linear/quadratic pivot identity. Its three statements were checked in stock Lean **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1** with standard axioms only. This is not a kernelization of the physical rank ingress or these resultants. No numerical bound changes.
