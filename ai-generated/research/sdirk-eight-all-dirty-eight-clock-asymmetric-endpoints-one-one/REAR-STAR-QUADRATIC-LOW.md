# True quadratic centered rear star: exact exclusion of all low projection factors

**Result (2026-11-28).** Continue the [centered star chart](REAR-STAR-CENTERED-RANK.md) for strict ten-stage SDIRK order eight over any characteristic-zero field, with all physical quadratic defects nonzero and exactly eight clock labels. D/S endpoints, one visible doubled label in each literal end triple, and different visible labels are assumed. The actual front is arithmetic and the actual rear is star. In the remaining genuinely affine \(F\) chart assume genuinely quadratic \(T\), nonzero \(\Delta\), and nonzero \(s^2\) coefficient \(P_2\) for the pure equation. Then both actual graph projections have to lie on their irreducible \((103,73)\) factors. All subbranches involving one of the lower factors, including the center \(h=1\), are excluded. No claim is made about intersections of the two large factors.

## Exact projection and low-factor census

The cleared polynomial \(P\) obtained from the three actual rear quartic rows has degree four in \(d\). This is the quadratic in \(s=(d-(h-1))^2\) after supported factors are removed. The graph equations \(X,Z\) in the replay are the actual front singleton graph reads with \(\lambda\) replaced by its Cramer numerator and denominator cleared; no rank or nonzero denominators apart from stated chart guards are inferred. The two exact \(\operatorname{Res}_d(P,X)\) and \(\operatorname{Res}_d(P,Z)\) are necessary at every actual common \(d\) and require no assumption of splitting or positivity. Strip only true independent-of-\(d\) guards, including \(\Delta,P_2,u-1,u-2\), the latter two excluded by actual degree of \(T\). The irreducible factors have degrees in \((h,u)\)
\[
  (1,0),(6,7),(103,73)\quad\hbox{from }X,\qquad
  (7,6),(103,73)\quad\hbox{from }Z.
\]
All have multiplicity one. The first \(X\) factor is \(h-1\). A specialization at this exact value is performed before testing degrees. In the resulting finite system, exact projections in \(d\) from \(P,G\) and \(P,01\) give \(u\) polynomials of degrees 40 and 64 with unit gcd.

The other lower pairs have exact \(h\)-projection degrees:

| \(X\) factor | \(Z\) factor | Exact \(h\)-projection degree |
|---|---|---:|
| \((6,7)\) | \((7,6)\) | 82 |
| \((6,7)\) | \((103,73)\) | 1121 |
| \((103,73)\) | \((7,6)\) | 1117 |

Every irreducible factor of those univariate projections is checked independently. The terminal checks use either exact true-guard saturation in its characteristic-zero coefficient field or a simple \(h\) place with a preserved full nominal degree of a \(u\) projection, followed by a preserved full nominal degree of an original paid \(d\) row and unit joint \(d\)-gcd. If there are several possible irreducible \(u\)-residue factors, each separately receives the \(d\)-unit check over its finite extension. Thus each check uses both algebraic signs of the squared gap where relevant, rather than treating a base-field scan as an exclusion. Degree retention forces successive integral algebraic residues; true guards need not reduce to units in this finite-place argument.

A bivariate gcd of the two large factors, even if one, is not a point exclusion. Those intersections remain open and are outside all counts above.

## Replay with optional exact two-dimensional CRT kernel

Python 3, SymPy 1.14 and python-flint 0.8 are used throughout:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_center_one_star.py
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_rear_star_quadratic_low.py

Use the previous `RK_MP_LIB` for one-dimensional interpolation. To accelerate the two bivariate resultants, build the optional `RK_BIMP_LIB` using the path to a local compatible FLINT shared library:

    cc -O3 -fPIC -shared flint_bivariate_multipoint.c \
      ../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/flint_multipoint.c \
      "$FLINT_SO" -Wl,-rpath,"$(dirname "$FLINT_SO")" -o /tmp/rk_bimp.so
    export RK_BIMP_LIB=/tmp/rk_bimp.so

The bivariate kernel computes a full nominal-degree Sylvester resultant in the eliminated variable, using interpolation grids in both retained coordinates over each prime. In each grid it evaluates only where the eliminated variable's leading coefficients are preserved. It uses individual-coordinate degree bounds and a strict coefficient upper bound from Hadamard on the two complex unit circles: bound each polynomial coefficient in the eliminated variable by the sum of its absolute integer coefficients in the retained variables, and use these row Euclidean norms in the Sylvester determinant. Exact CRT reconstruction is unique once the accumulated modulus exceeds twice the bound. The replay independently compares the full first residue with FLINT's multivariate resultant and three ordinary exact integer specializations. The portable alternative computes the same bivariate resultant directly with python-flint, without the C helper.
