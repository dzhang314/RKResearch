# Centered rear star: exact exclusion of the genuine linear pure equation

**Result (2026-11-28).** In the characteristic-zero all-dirty eight-clock strict ten-stage SDIRK order-eight chart with D/S physical endpoints, one doubled label in each literal end triple and different visible doubled labels, true front arithmetic and true rear star, assume the [centered pure fit](REAR-STAR-CENTERED-RANK.md) has \(\Delta\ne0\). Its pure squared-gap equation cannot have exact degree one. This result treats both affine and constant \(F\) and both reflected star orders and does not assume real ordering or splitting.

Write \(P=P_0+P_1 s+P_2s^2\), where \(s=(d-(h-1))^2\) is the actual squared gap. In the exact linear branch \(P_2=0,\ P_1\ne0\), so \(s=A/B=-P_0/P_1\). The roles \(A,B\) here are only the numerator and denominator of this scalar, not the tableau matrix or rank-profile coefficient. The true guards include \(A,B,A-B,A-2B\ne0\) and the two nonzero actual Cramer numerators \(C_0(s),C_1(s)\), since \(\lambda,J\ne0\). No guard is divided out on the identity branch; that is covered by the separate [zero-polynomial proof](REAR-STAR-PURE-IDENTITY.md).

Use the original necessary front graph rows \(X,Z\) with actual \(\lambda\) cleared by its Cramer reconstruction. Reduce them modulo \((d-(h-1))^2-A/B\) after multiplying by supported powers of \(B\) to get
\[
   x+y(d-(h-1)),\qquad X_0+Y(d-(h-1)).
\]
Actual coexistence has the necessary norm \(Bx^2-Ay^2=0\) and the same-actual-clock minor \(xY-yX_0=0\), independent of rank in the two remainders. The symmetric norm of the second row is included in the terminal tests. The two exact \(u\)-resultants with \(P_2\), after only the guarded removals, have degrees 2868 and 2376 in \(h\). Their common polynomial has degree 931, with factor degrees and multiplicities
\[
43^4,\ 3^6,\ 3^6,\ 12^6,\ 15^6,\ 24^6,\ 3^7,\ 7^7,\ 4^{14},\ 12^{18},\ 1^{75}.
\]
Equal degrees can represent different factors. No generic polynomial degree collapse is silently discarded.

Seven factors are excluded by stable successive residue checks, each with full nominal \(u\)-degree after a simple \(h\) place and full nominal \(d\)-degree on every retained \(u\) residue. The original paid rows include the explicit square \(B(d-(h-1))^2-A=0\); their \(d\)-gcd is one in each required algebraic residue extension. Three more factors, of types \(3^7,4^{14},1^{75}\), are excluded by exact true-guard factors in their rational coefficient fields. The final \(12^{18}\) factor is handled without high-degree field division: at the simple place \(p=17,\bar h=5\), one projected row preserves full nominal \(u\)-degree and the common residue \(u\)-gcd degree is two. The monic characteristic-zero common gcd therefore has degree at most two. Indeed, its roots are integral because it divides a row with unit leading coefficient, so the monic factor itself reduces at the same degree and continues to divide all the reduced rows. The exact gcd of the projected rows with the square of the **true nonzero front third-residual numerator** has degree two over the characteristic-zero \(h\)-field. The replay reduces each rational row by that small univariate square before extending coefficients. This fills the entire upper degree cap with an exact forbidden support: no residue guard zero is treated as equality upstairs.

Together with the singular and identically zero cases, the remaining centered rear star must have full rank and genuine quadratic \(P\). The [low-factor quadratic proof](REAR-STAR-QUADRATIC-LOW.md) leaves only the two high graph projection factors intersecting; this packet does not resolve them.

## Replay

Python 3, SymPy 1.14 and python-flint 0.8. Use the same optional deterministic one-dimensional `RK_MP_LIB` as the other centered star packets:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_rear_star_degree_one.py

The replay reconstructs the exact resultants from source, not a salvaged polynomial cache. The earlier native Lean scalar module checks the actual centered interpolation and degree-drop identities, not these arithmetic projections or the complete stage-theory transfer.
