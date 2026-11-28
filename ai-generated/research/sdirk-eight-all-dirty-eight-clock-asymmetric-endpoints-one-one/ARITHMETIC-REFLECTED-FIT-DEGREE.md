# Both physical arithmetic residual fits must be quadratic

**Result (2026-11-28).** Over any characteristic-zero field, an all-dirty strict ten-stage SDIRK method of rooted-tree order eight with exactly eight clock labels, D/S endpoint multiplicities, one visible doubled label in each literal opening triple with the visible labels different, and both openings true arithmetic cannot have a reflected residual fit of degree at most one. Both genuine rear positions of the other double and both possible reflected degree drops are excluded. This does not assume a singular or nonsingular pure rank. In this arithmetic chart, both the forward and reflected residual fits are therefore genuinely quadratic.

Let \(u,v\) be the actual front and reflected gaps. The normalized residual values of the reflected opening are \(1/2,\kappa(v)/2,q_{\rm tap}(v)/2\) at literal reflected offsets \(0,v,2v\). The [prior cleared arithmetic interpolation identity](AFFINE-ARITHMETIC-LOW-PURE.md) applies to this scalar **local law**, not by reorienting the old front-only tableau exclusion. In fact the local reflected quadratic coefficient is
\[
 A(v)=\frac{(v-2)(v-1)^2}{2D_0(v)} .
\]
The actual nonzero phase denominator and characteristic-zero field make degree at most one imply \(v=1\) or \(v=2\). Because reflection swaps the types of the physical endpoints, the old front-only proof does not itself dispose of these rear candidates.

For each of the four literal cases substitute \(d=h-kv\), with \(k=1\) for the rear D in the second actual reflected row (A2), \(k=2\) for the third (A3). The other interior row is singleton. Use the [original graph and pure rows](FRONT-ARITHMETIC-OTHER-CONSTANT.md) without constant \(F\). The forward degree, signed offset no-match and second-defect-square exclusions are already available in this orientation, as are all original paid guards. No lower-degree condition on the reflected side is used to strip a guard other than its given literal \(v\).

The guarded exact \(u\)-resultants of \(G\) with \(012,Z,01\) have the following degrees:

| Genuine placement | \(v\) | Three \(h\) projection degrees | Single retained irreducible \(h\)-degree | Simple stable terminal place \((p,\bar h)\) |
|---|---:|---|---:|---|
| A2 | 1 | 221, 221, 264 | 18 | \((17,0)\) |
| A2 | 2 | 181, 181, 237 | 14 | \((11,3)\) |
| A3 | 1 | 221, 221, 265 | 18 | \((17,11)\) |
| A3 | 2 | 181, 181, 239 | 15 | \((11,0)\) |

In each terminal place at least one true primitive \(u\)-row has full nominal degree, and the reduced joint gcd of the actual rows is one. Thus \(u\) would be integral in the corresponding embedding of its algebraic coefficient field and would reduce to a root even in an algebraic residue extension, a contradiction. No true denominator is inverted in the residue field, including \(h\) at the displayed places where it reduces to zero. Constant \(F\), \(F=0\), and lower forward fit were settled in earlier exact packets; the new rows specifically cover the remaining genuinely affine profile.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_low_reflected_fit.py

The optional `RK_MP_LIB` uses the same exact coefficient-bound backend. The native scalar arithmetic coefficient identity is independently recorded in `SDIRKEightAsymmetricRearStar.lean`; the two-placement proof here is an exact source and arithmetic replay. No unrestricted lower bound changes.
