# The aligned base clock is a unit at every place above 65,537

**Theorem.** Suppose a real nineteen-stage order-twelve explicit RK tableau lies in the full-spread one-adjoint-escape chart with head lengths \((2,3)\). Then both \(c_6/c_3\) and \(c_3/c_6\) are integral at **every** place over \(p=65{,}537\) of their algebraic clock field. No good-reduction or unramified-place assumption is used. Thus the [sixteen previous projective residue classes](../erk12-late-surplus-two-three-marker-pencil-boundary/README.md) reduce to fourteen nonzero finite ones: nine in the all-integral case, and five more if \(c_3\) has a pole. Consequently \(r=c_8/c_3\) and \(x=c_{10}/c_3\) are integral at every such place as well. The theorem does not yet show that \(c_3\) is always integral or that the chart is empty.

## Reduce each nonunit possibility to its leading coefficients

Write \((z,r,t)=(c_6/c_3,c_8/c_3,c_3)\). Only six already established equations are needed, all independent of the tenth clock: the two [primitive projections](../erk12-late-surplus-two-three-projective-inlet-reduction/README.md) \(M_{135}(z,r),N(z,t)\), the scale equations \(f_r,R_3\), and the [clock-pencil](../erk12-late-surplus-two-three-chow-clock-pencil/README.md) and [scale-marker-pencil](../erk12-late-surplus-two-three-marker-pencil-boundary/README.md) determinants.

Consider a valuation with \(v(z)\ne0\) and divide the valuation by \(|v(z)|\), so that \(v(z)=s\) is \(+1\) or \(-1\). In a given row let \(R=r-b(z)\) for its indicated clock centre. For a nonzero \(R\), the two bivariate projections give finitely many possible valuations \(v(R),v(t)\): use the lower Newton polygons of \(M_{135}(z,R+b(z))\) and \(N(z,t)\). For each exponent of \(R\) or \(t\) minimize \(s\) times the exponent of \(z\); the *negative* lower-edge slopes are the candidate valuations. The integer coefficients at every relevant polygon vertex are checked to be \(p\)-units (the denominators 2 and 32 of the clock translations are units too). This matters: otherwise one could miss a slope coming from a coefficient of positive valuation.

For a fixed slope pair all the valuations are rational. Choose a common denominator \(D\) and take \(u\) with \(u^D=z^s\) in an algebraic closure of the valued field. Then \(z=u^{sD}\) exactly. Divide \(R,t\) by their indicated powers of \(u\); their residues \(\rho,\eta\) are nonzero. Every one of the six transformed polynomials gives an equation on \((\rho,\eta)\): retain the lowest-weight monomials, put the leading coefficient of \(z\) equal to one, and reduce their integer coefficients modulo \(p\). Coefficients divisible by \(p\) disappear; an identically zero face imposes no constraint. Positive powers of \(\rho\) or \(\eta\) common to one equation can be removed. Factor the univariate \(\rho\)-gcd and test the \(\eta\)-gcd over each corresponding residue field, allowing its full algebraic closure. No bound on residue degree is assumed.

## The two valuation signs

The table records **all** nonempty torus intersections after each indicated restriction. A displayed leading residue is that of \(R/u^{D v(R)}\). Thus, for example, when \(s=-1\) and \(v(R)=-1\), this residue is precisely that of \(R/z\).

| \(s\) | Centre \(b(z)\) | Restrictions from previous row | Surviving \((v(R),v(t);\rho)\) |
|---:|---|---|---|
| \(-1\) | \(0\) | none | \((-1,1;3/2)\) |
| \(-1\) | \(3z/2\) | \(v(R)>-1,\ v(t)=1\) | \((0,1;-1/2)\) |
| \(-1\) | \((3z-1)/2\) | \(v(R)>0,\ v(t)=1\) | none |
| \(+1\) | \(0\) | none | \((0,-3/5;5/2),\ (0,-1/2;5/2),\ (1,-1;2)\) |
| \(+1\) | \(5/2\) | \(v(R)>0,\ v(t)\in\{-3/5,-1/2\}\) | \((1,-1/2;-29/32)\) |
| \(+1\) | \(5/2-29z/32\) | \(v(R)>1,\ v(t)=-1/2\) | none |
| \(+1\) | \(2z\) | \(v(R)>1,\ v(t)=-1\) | none |

The change of centre at each step is forced by the previous leading coefficient; it is not an assumption on a higher term. For example, the first negative-sign row forces \(r/z\) to reduce to \(3/2\). The second forces \(r-3z/2\) to reduce to \(-1/2\). The third tests the resulting *positive* valuation of \(r-(3z-1)/2\). On the positive-sign side the two initial leading residues \(5/2\) and 2 give the two separate continuations in the table.

There is one additional case whenever a centre is introduced: \(R=0\) **exactly** has no finite valuation. The original \(r,t\) are nonzero. For every nonzero centre the replay separately substitutes \(r=b(z)\) into \(M_{135}\) over the rationals. At a putative pole of \(z\) its highest nonzero coefficient is a \(p\)-unit; at a putative zero its lowest nonzero coefficient is a \(p\)-unit. After removing any power of the nonzero \(z\), this precludes a root with the sign under discussion. Thus the table misses no exactly centred inlet.

Neither valuation sign remains. This is a mixed-characteristic restriction on a characteristic-zero tableau; by itself it is not a stage-bound improvement. Run `python3 check.py` with SymPy and python-flint. The replay rebuilds the two characteristic-zero pencils, translates the original integer equations, checks the unit vertices and exact-centre endpoints, and calculates the finite-field gcds. It is not a native Lean theorem.
