# One-read Legendre and Jacobi divisor gates in characteristic zero and 103

All statements here are scalar. Let \(K\) have characteristic zero
or \(103\). Let \(L_8\) be the monic shifted degree-eight Legendre
polynomial (weight 1), and \(D_7\) the monic shifted beta Jacobi
polynomial (weight \(X(1-X)\)). For a subset \(S\) of distinct roots
of the indicated polynomial \(D\), set
\(Q=D/\prod_{\xi\in S}(X-\xi)\).
The following formal polynomial integrals are nonzero:

| Fixed polynomial | Number removed | Read point \(a\) | Integral |
|---|---:|---|---|
| \(L_8\) | 3 | \(a\in S\) | \(\int_0^a Q\) |
| \(D_7\) | 2 | \(a\in S\) | \(\int_0^a XQ\) |
| \(D_7\) | 3 | \(a\in S\) or \(a=1\) | \(\int_0^a XQ\) |
| \(D_7\) | 4 | \(a\in S\) | \(\int_0^a X(1-X)Q\) |

Roots are allowed in any extension. Ordering in the choice of
the other roots is immaterial. Multiplying \(Q\) by any nonzero
scalar preserves the veto.

The replay constructs the two monic polynomials by polynomial
differentiation, checks their exact rational moments, and verifies
square-free reductions away from zero and one.
It checks the Legendre triples in the degree-six extension of
\(\mathbb F_{103}\), and the Jacobi choices in the degree-four
extension. The five enumerations, splitting the third table
row into interior and endpoint, have \(168,42,105,35,140\)
cases respectively. Every displayed integral is explicitly
nonzero in the stated field. These splitting-field checks
include every geometric tuple in characteristic \(103\).

For characteristic zero, over \(\mathbb Z_{(103)}\) adjoin
an ordered tuple of distinct roots via successive monic
division after each adjoined root. The quotients at each
step are monic, so the resulting algebra is finite free.
After reduction and scalar extension to the finite splitting
field it is the product over the ordered distinct tuples:
the chosen polynomials have simple roots modulo \(103\).
The primitive element in each case is integral at \(103\).
It is a unit after reduction, by the five exhaustive
checks, hence a unit over the localization by its finite
multiplication determinant. Specializing an actual
characteristic-zero tuple therefore gives a nonzero value.
No reduction of tableau coordinates or real-root argument
is used.

    python3 replay.py
