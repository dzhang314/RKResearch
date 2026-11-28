# A new fourth singleton cannot be followed by its own doubled endpoint

In the [new singleton chart](README.md), assume that the actual physical fifth row has the same label as the first, with its distinct second copy of the quadratic residual. The following exact argument excludes this chronology over every characteristic-zero field. The other fifth choices are not thereby excluded.

## A paid two-column test with no grade-two rank assumption

Use local offsets \(0,u,2u,w\) for the four known rows. The new fourth coefficient in the previous packet is nonzero, so its actual \(g_4=3\kappa R(w)/(\kappa f+qw)\) is available before any rank test. All four defects are nonzero and the four offsets distinct. Let \(T\) be the unique cubic that interpolates their defects. With \(P(Y)=Y(Y-u)(Y-2u)(Y-w)\), put \(S(Y)=Y T(Y)-[Y^3]T\,P(Y)\), another polynomial of degree at most three. These two cubic scalar traces yield physical grade-three columns \(\mathbf g-T(\mathbf y)\) and \(\mathbf y\odot\mathbf g-S(\mathbf y)\), both zero on the literal first four rows. Integration of an ordinary polynomial starts at offset \(-1\).

For either \(W=T,S\), with corresponding affine coefficient \(\ell(Y)=1,Y\), the genuine primitive congruence writes its output as
\[
       -JW(\mathbf y)+\mathbf g\odot(Q_0(\mathbf y)+a\mathbf g),
        \qquad \deg Q_0\le2.
\]
At the first four physical rows this is zero. Let \(\mathcal R\) be the cubic interpolant of \(JW(y_i)/g_i\) on those rows, and write \(r_0=\mathcal R(0),\ r=[Y^3]\mathcal R,\ d_g=[Y^3]T\). Polynomial uniqueness gives \(\mathcal R=Q_0+aT\), hence \(r=a d_g\) without dividing by \(d_g\). Compare the first output with the literal fifth output at the same offset \(0\). Since the fifth coupling to a zero prefix has only its diagonal, the difference is \(\ell(0)(g_5-g_1)\). Subtract the two output formulas and use the genuine distinct residual copies to get \(r_0+a g_5=\ell(0)\). Thus writing \((r_0,r)\), \((s_0,s)\) for the two cubic readings gives the necessary scalar
\[
                      r s_0+s(1-r_0)=0.
\]
This identity also holds when \(d_g=0\); it is not a matrix inversion in disguise. `fifth_own_double_cross` in the previously checked Lean scalar module proves this last elimination over a commutative ring.

## Finite exact algebraic exclusion

Expanding the required scalar gives numerator exactly proportional to \(u^3(u-1)^2(u-2)P_5(u,w)\) where \(P_5\) is irreducible of bidegree \((6,3)\). Every denominator factor is supported by literal phase/clock guards and the known nonzero fourth numerator and coefficient. If \(u=1\) or \(2\), check that branch directly against the retained \((37,25)\) new-fourth factor of the previous packet. Otherwise project \(P_5(u,s+h)\) against the true primitive quadratic. The exact factors after genuine guards are a univariate gap quadratic, \(u-1\), \(u-2\) and a bidegree \((15,15)\) polynomial. The table lists the complete irreducible exact \(h\) factors obtained by projecting each against \((37,25)\):

| Gap or projection branch | Exact \(h\)-degrees | Exclusion receipts |
|---|---|---|
| Gap quadratic | 28, 42 | Simple places \((17,4,11),(17,9,11)\) |
| \(u=1\) | 1, 3, 4, 5, 16 | Degree 1 forces \(n(x_u)=0\); other places \((17,4,1),(13,5,1),(13,11,1),(23,8,1)\), respectively |
| \(u=2\) | 1, 5, 14 | Degree 1 forces \(n(x_u)=0\); other places \((13,11,2),(17,7,2)\) |
| Bidegree \((15,15)\) | 3, 12, 321, 491 | Degrees 3,12 force \(C(u)=0\); other places \((19,5,9),(17,3,0)\) |

Each place is listed as \((p,h,u)\), with degree preservation in at least one exact \(u\) equation and in the \(v\) graph at the forced \(u\). All the \(v\) gcds are units against the paid opposite endpoint and reflected singleton rows. The last reduction happens to have \(u=0\) in residue characteristic 17; this is **not** interpreted as an actual zero or discarded. The already exact guarded polynomial equations give a unit gcd even there. Each exceptional exact fibre is computed in its true coefficient field, not inferred from modular guard loss. Thus the five-stage prefix specified in this packet is impossible, with no assumption on the field's ordering or on the sign or grouped cancellation of the weights.

If both actual fourth rows (one at each end) are singleton, their three singleton reads on each end exhaust all six S, so the two middle physical rows must be the two spare D copies. This packet excludes the own-endpoint-first ordering of those two middle rows. It leaves the opposite-endpoint-first ordering. If the reflected fourth is a D rather than S, no blanket fifth conclusion follows.

Run **`PYTHONDONTWRITEBYTECODE=1 python check_own_fifth.py`** with Python-FLINT 0.8 and SymPy 1.14. It independently replays the first packet on import, computes the two exact primitive divided differences, their resultant factors and every reported algebraic fibre. Ordinary proof transfer and the exact coefficient receipts are source proofs, not an end-to-end Lean tableau theorem.
