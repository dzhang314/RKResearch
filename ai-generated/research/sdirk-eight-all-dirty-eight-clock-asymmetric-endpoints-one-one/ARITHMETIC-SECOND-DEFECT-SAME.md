# Literal reflected arithmetic: the second normalized defect cannot match

**Result (2026-11-28).** Over every characteristic-zero field, suppose a strict ten-stage SDIRK order-eight candidate is all-dirty with exactly eight clock labels, has a doubled front endpoint and singleton rear endpoint, one visible doubled label in each literal end triple with the visible labels different, and two true arithmetic openings. Their normalized second residual reads cannot agree. The genuinely affine part of the proof covers both actual rear placements of the other doubled label, whether second or third. No numerical stage bound follows.

Let \(u,v\) be the actual forward and reflected arithmetic gaps. The two second normalized reads are \(\kappa(u)/2,\kappa(v)/2\), where \(\kappa(w)=1+2w-w^2\). Their equality forces
\[
0=\kappa(u)-\kappa(v)=(u-v)(2-u-v),
\]
so \(v=u\) or \(v=2-u\) over a field. The first case is the [equal-gap proof](ARITHMETIC-EQUAL-GAP.md). The signed defect equality here refers to the actual normalized forward and reflected reads, before applying the rear scale \(\lambda\); it does not equate physical coefficients across the mirror.

## Exact complementary-gap proof

In the second case, use the literal rear arithmetic reads from the [asymmetric arithmetic chart](FRONT-ARITHMETIC-OTHER-CONSTANT.md) with \(v=2-u\). The actual other doubled label is \(d=b-v\) (A2) or \(d=b-2v\) (A3). The other singleton has the other literal interior position. These are two chronological cases; no stages are interchanged. In both cases \(F\) is genuinely affine and the front fit \(T\) is genuinely quadratic, by the preceding exact constant/low-pure packets. No nonzero degree assumption is added for the reflected \(T_R\).

The arithmetic replay substitutes \(d=h-k(2-u)\) in the original paid equations, with \(k=1,2\) according to the actual placement. It does not import a parity sign for \(\lambda\) from equal gaps. The graph \(G\), the augmented triple \(012\), the Cramer-cleared graph \(Z\), and the ordinary pair minor \(01\) are genuine original necessary rows. Their derivations do not divide by Cramer's determinant or by a \(J\)-coefficient. Strip only genuine guards after substituting this literal gap relation and do not use an identically zero resultant as a nonzero projection. The three exact \(u\)-resultants of \(G\) with \(012,Z,01\), after guard factors, have \(h\)-degrees respectively

| Actual reflected phase | Exact projection degrees | Common \(h\) polynomial |
|---|---|---|
| A2 | 497, 489, 610 | unit |
| A3 | 448, 455, 404 | unit |

Therefore no characteristic-zero \(h\) can satisfy the complementary-gap conditions. All hypotheses concern the two literal arithmetic openings only. The prior constant and lower-degree exclusions apply to the same chronology, and \(F=0\) was handled separately.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_complement_gap.py

The same optional `RK_MP_LIB` backend and exact coefficient-bound checks are used. The result is independent of any signed-opposite residual claim.
