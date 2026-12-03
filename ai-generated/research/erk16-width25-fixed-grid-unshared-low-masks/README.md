# Fixed eight-node beta-grid primitive tests with an unshared clock

Let \(\mathcal B\) consist of \(1\) and the seven internal roots
of the monic beta Jacobi polynomial \(B\) for weight \(Y(1-Y)\).
Work over characteristic zero or \(103\). All integrals are
formal primitives. With \(G=\prod_{m\in M}(Y-m)\) for a subset
\(M\subseteq\mathcal B\), the following hold:

* If \(|M|=5\) and \(a\in\mathcal B\setminus(M\cup\{1\})\),
  then \(I_{0,a}(YG)\ne0\).
* If \(|M|=4\) and \(u,a\) are distinct in
  \(\mathcal B\setminus(M\cup\{1\})\), the two rows
  \(I_{u,1}((1-Y)G L),\,I_{0,a}(YG L)\) are independent
  on the affine polynomial \(L\).
* If \(|M|=3\) and \(u\in\mathcal B\setminus(M\cup\{1\})\),
  the two rows \(I_{u,1}((1-Y)GL),\,I_{u,1}((1-Y)^2GL)\)
  are independent on the affine polynomial \(L\).

These are only scalar statements; the third does not say
that two left stops are freely available in a tableau.
The second uses both physically distinct marks but no
numerical ordering. There is no all-paid or stage-floor claim.

For the second assertion the replay directly takes the
\(2\)-by-\(2\) determinant on \(1,Y\). For the third, the
span of the multipliers \(1-Y,(1-Y)^2\) is the same as that
of \(1-Y,Y(1-Y)\); the resulting determinant is, up to a
sign, the \(2\)-by-\(2\) Hankel determinant of the first
three left moments for weight \(1-Y\). Both representations
use only paid coefficients. The first assertion has no
unknown polynomial coefficient.

The exact rational Rodrigues construction is compared
coefficientwise with its reductions. The replay checks all
geometric configurations over \(\mathbb F_{103^4}\) and,
independently, over the prime field at \(1033\), where the
grid splits. In each field there are 147, 630 and 245
nonzero scalars or determinants in the three respective
assertions. Every grid root is simple and the internal
roots avoid \(0,1\). A hypothetical characteristic-zero
failure involves only algebraic fixed-grid nodes.
At a place over \(103\) these are integral and remain
distinct because the monic grid is squarefree there.
The displayed scalar or determinant would reduce to
zero in one of the forbidden geometric configurations.
No unknown clock or free fit coefficient is assumed
integral in this transfer.

The grid convention agrees with the
[original fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
Replay with Python/python-flint:

    python3 replay.py
