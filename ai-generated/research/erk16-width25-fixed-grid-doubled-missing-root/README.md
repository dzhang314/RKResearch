# A doubled missing root on the fixed eight-node beta grid

Let \(B\) be the monic degree-seven Jacobi polynomial for weight
\(Y(1-Y)\), and let \(\mathcal B\) be its seven roots together
with \(1\). Work over characteristic zero or \(103\);
all integrals are formal. There are two exact scalar claims.

1. For a four-element subset \(M\subset\mathcal B\),
   \(\xi\in M\), and \(a\in\mathcal B\setminus(M\cup\{1\})\),
   \[
                   I_{0,a}\!\left(Y(Y-\xi)
                           \prod_{m\in M}(Y-m)\right)\ne0 .
   \]
2. For a three-element subset \(M\subset\mathcal B\),
   \(\xi\in M\), and distinct
   \(u,a\in\mathcal B\setminus(M\cup\{1\})\), put
   \(G=(Y-\xi)\prod_{m\in M}(Y-m)\).
   There is no nonzero affine \(L\) satisfying both
   \[
                 I_{u,1}((1-Y)GL)=0,\qquad I_{0,a}(YGL)=0 .
   \]

The extra factor \(Y-\xi\) is an actual **second copy** of
the selected missing node, not another root from the
complement. The order of the two marked values labels
their distinct physical uses, with no numerical ordering
required. These are scalar assertions, not a stage-floor
claim or a statement at all paid primes.

## Exact checks and transfer

The second assertion is exactly the nonvanishing of the
\(2\)-by-\(2\) matrix of the two stopped moments on \(1,Y\).
The replay constructs the rational normalized Rodrigues
polynomial \(B\), checks its seven moments and verifies
coefficientwise reduction over \(\mathbb F_{103}\).
It checks all seven simple nonendpoint roots over
\(\mathbb F_{103^4}\). It then takes **all** geometric
choices of the marked subsets, ordered marks and doubled
missing root: 980 choices in the four-root assertion
and 2520 choices in the three-root assertion. Every
indicated scalar or determinant is nonzero in this
splitting field.

This proves the claim directly in characteristic \(103\)
over any extension. For characteristic zero a hypothetical
failure only specifies algebraic grid nodes, since all
are roots of the fixed \(B\) or are \(1\).
At a valuation over \(103\) they are integral (the monic
Rodrigues coefficients are integral there) and remain
distinct since the full reduced grid is simple, including
the extra node \(1\). The displayed scalars and determinants
have paid denominators and would reduce to zero at this
same geometric choice, impossible by the replay. The
argument transfers the necessary scalar condition, not a
tableau and not an unknown affine coefficient vector.
There is no place interchange with other primes.

The fixed-grid convention agrees with the
[original fixed Jacobi grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
Replay with Python and python-flint:

    python3 replay.py
