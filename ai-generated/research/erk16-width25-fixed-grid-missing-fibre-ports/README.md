# Fixed-grid two-right and extra missing-node primitive tests

Let \(\mathcal B\) consist of \(1\) and the seven roots of the
monic degree-seven Jacobi polynomial for weight \(Y(1-Y)\).
Work in characteristic zero or characteristic \(103\).
Let \(M\subset\mathcal B\) have three elements and put
\(G(Y)=\prod_{m\in M}(Y-m)\). Use formal primitives, and
let \(u,a\) be distinct internal roots outside \(M\).

* The two rows \(I_{0,a}(YG L)\), \(I_{0,a}(Y^2G L)\)
  are independent on the affine polynomial \(L\).
* The three rows acting on a degree-at-most-two \(P\)
  \[
       I_{u,1}((1-Y)GP),\qquad I_{0,a}(YGP),\qquad T(GP)
  \]
  are independent for each of the following choices of
  the additional test \(T\):
  \[
  T(H)=I_{\beta,1}((1-Y)H)\quad(\beta\in M,\ \beta\ne1),
     \qquad
  T(H)=I_{0,\beta}(YH)\quad(\beta\in M).
  \]

These are scalar ranks, not a claim that the additional
missing-label port is available at every physical row.
The left missing-label test excludes \(1\), where its
interval would have length zero. The right test includes
\(1\). Neither the choice of markers nor the proof assumes
a numerical ordering on the field.

The exact replay constructs the monic grid by Rodrigues,
checks the rational beta moments and coefficientwise
agreement at \(103\), and takes every geometric root
in \(\mathbb F_{103^4}\). The \(2\)-by-\(2\) right
determinant is nonzero in all 245 choices of the
missing triple and right mark. The \(3\)-by-\(3\)
determinants are nonzero for all ordered marks outside
the missing triple, with all additional specified
missing-label choices: 2100 left and 2520 right.

Thus the assertions hold in characteristic \(103\)
without constraining the coefficient field further.
In characteristic zero the only scalar parameters of
these determinants are the algebraic fixed-grid nodes.
The monic rational grid is integral at \(103\); the
replay checks its reduction squarefree and away from
\(0,1\). At any place over \(103\), all the marked
nodes therefore remain distinct as required, and the
original determinant with paid denominators would
reduce to zero at a tested geometric configuration
if it vanished in characteristic zero. This gives
the characteristic-zero statement without
specializing a tableau or coefficient vector.

Grid convention: [exact beta grid](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
Run with Python/python-flint:

    python3 replay.py
