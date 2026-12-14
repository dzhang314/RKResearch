# An exact 70-stage explicit method of order twenty

The tableau has exact order 20 with coefficients in any nonzero commutative ring in which 20! is a unit. It improves the previous factorial-unit upper bound of 71. No inverse of 21 or additional primes is required.

## Construction

Use the previous 27-row forward chart and retain 25 of the 27 reverse donor rows, omitting the parallel primitives at centered clocks ±1/2. In the previous centered scalar grid, written as integer labels divided by 6, remove the labels 8 and −7 and insert 9, 10, and 13. The 20 distinct scalar nodes integrate polynomials through degree 19 by cardinal interpolation. All pairwise node differences are units in the coefficient ring. Among the 11 live sites, no unpaid prime kills two weights.

The lower reverse decoder captures all words through length eight. Seven higher reads pin the remaining directions except for two polynomial modes. Five early weighted sites recover those two modes. The six later live sites introduce polynomial corrections that agree with the negative primitive error on the early sites. Two extra compensation identities for each mode allow the signed late rows to remove the intermediate defect without adding a physical stage. At the top grade the 11 weighted measurements recover eight polynomial directions and the two correction modes. The maximal minors generate the unit ideal; individual scalar masses need not be units.

### Order via two defect spaces

Use the 113-row virtual tableau, with the first 27 rows forming its forward prefix and the final 86 its suffix. Write \(T\) for the strict suffix matrix, \(E\) for evaluation at its clocks, \(J\) for evaluation of the primitive from zero, and \(\Pi\) for its nine-coefficient forward decoder (output degree at most eight). The virtual tableau and initial output support are
\begin{equation}
 K\coloneqq TE-J,\qquad
 A\coloneqq\begin{pmatrix}A_F&0\\-K\Pi&T\end{pmatrix},
 \qquad \mathbf b^{\mathsf T}\coloneqq(0,\mathbf b_S^{\mathsf T}).
\end{equation}
Here \(C_F,C_S\) are the prefix and suffix clock matrices. The owner map sends each virtual stage to its physical counterpart. Summing row coefficients over owners gives exactly the corresponding physical row, so the rooted stage profiles agree by induction. The weights fold by the same map. Two scalar rows already occur in the forward chart, and the result has \(27+25+20-2=70\) physical stages.

Use normalized columns \(N_t=(t!/|t|)\boldsymbol\Phi_t\), of grade \(j=|t|-1\). Let \(G_j\) be the genuine normalized defect span of the prefix through grade \(j\), with reference columns \(\mathbf c_F^{j}\) in the respective grades. This span exists without any forward order assumption. The [primitive, clock and product recurrence](../../rk-divided-power-defect-algebra/README.md) computes it exactly. Over \(\mathbb Q\), it includes the paid primitive defects and is closed under \(A_F,C_F\) at cost one and entrywise products at summed grade. Set
\begin{equation}
 \rho_j\coloneqq X^j-\Pi(\mathbf c_F^{j}),\qquad
 \mathcal P_j\coloneqq\mathbb Q\rho_j+\Pi G_j,\qquad
 S_d\coloneqq
 \operatorname{span}_{\mathbb Q}\{ W(T,C_S)Kf:
                   f\in\mathcal P_j,\ j+1+|W|\le d\}.
\end{equation}

**The key step is a silent filtration on the whole virtual tableau:**
\(F_d\coloneqq G_d\oplus S_d\). The block form ensures \(A,C\) raise the grade by one: the only additional suffix term is \(-K\Pi G_d\), already a source for \(S_{d+1}\). The grade-\(d\) monomial primitive defect has suffix \(dK\rho_{d-1}\). The prefix recurrence includes its prefix component. Exact decoding through tree size nine gives \(\mathcal P_j=0\) for \(j\le8\), so \(S_d=0\) for \(d\le9\). At a paid product \(i+j\le19\), one of its two suffix spaces is zero: two nonzero suffix factors would cost at least 20. The prefix product is covered by the exact \(G\) recurrence. Therefore \(F_i\odot F_j\subseteq F_{i+j}\); no nonlinear rank assumption is made.

It remains to annihilate the suffix. For a length-\(d\) word, move its operators to the other side of the weighted pairing. The result is a reverse word in \(L,C_S\) applied to \(\mathbf1\), because \(b_{S,i}T_{ij}=b_{S,j}L_{ji}\). If the resulting vector is \(\mathbf w\), the source row is \(K^{\mathsf T}(\mathbf b_S\odot\mathbf w)\). The source budget is \(j\le18-d\), and \(\deg f\le j\) for \(f\in\mathcal P_j\). Reverse word spans of *exact* length \(d\) are generated from the previous span by \(L\) and \(C_S\). The replay verifies the following entirely by linear algebra:
- \(d\le7\): the source row vanishes on all polynomials of degree at most \(18-d\). There is no need to compute any prefix defects above grade ten.
- \(d=8\): test \(\mathcal P_9+\mathcal P_{10}\), of dimension 10.
- \(d=9\): test \(\mathcal P_9\), of dimension 7. Larger \(d\) cannot meet a nonzero source.

The now-silent \(F_d\) and scalar quadrature through degree 19 suffice by the [shared defect-filtration theorem](../../../lean/RKCert/ReviewedNative/DefectFiltrationOrder.lean). This proves the coefficients over \(\mathbb Q\). Because the literal tableau lies in \(\mathbb Z[1/20!]\), all the resulting cleared polynomial equalities hold there and specialize to every admissible ring. No rational row-echelon basis is asserted to descend.

**Negative control.** The top charge from \(C_S^9\mathbf1\) sends \(f=X(1-X)\) to 7 modulo 23. Thus even an input of degree two vanishing at both endpoints cannot replace the actual top source space. The suffix products are removed by their grade, not by disregarding product closure in the prefix.

Two actual size-21 order defects have an integer linear combination equal to one. This excludes order 21 after every nonzero allowed base change. The replay evaluates each witness on the folded literal and verifies both the unit combination and the factorial divisibilities. The earlier [71-stage construction](../order-20-factorial-71/README.md) remains available. This is exact arithmetic, not a Lean certificate.

## The block argument also covers the 24-stage order-12 method

The mechanism does not require an interpolation decoder. For a block
tableau with prefix matrix \(A_F\), suffix matrix \(T\), and forward-to-suffix
block \(B\), use the full suffix clocks \(B\mathbf1+T\mathbf1\).
Let \(G_j\) be a prefix defect filtration, silent under the prefix weights.
To obtain a filtration \(G_j\oplus S_j\) on the whole tableau, it suffices
that \(T S_j\), \(C_S S_j\) and \(B G_j\) lie in \(S_{j+1}\), that the
suffix primitive defect of grade \(j+1\) lies there, and that the suffix
weights annihilate \(S_j\). If \(S_0,\ldots,S_r=0\), every product through
grade \(2r+1\) has one zero suffix factor. Thus only the prefix product
inclusion remains to check for order at most \(2r+2\). These inclusions
do not need division or strict triangularity.

For the [24-stage order-12 construction](../../erk12-twenty-four-forward-alias/README.md),
the rank-one change to \(B\) advances the first nonzero suffix defect
from grade seven to grade six. The same argument applies with \(r=5\).
The [exact replay](../../erk12-twenty-four-forward-alias/verify-block-filtration.py)
checks the two block filtrations and the fold from 42 virtual rows to
24 physical stages. The first suffix defect is \(-\mathbf k/12288\);
its squared output is 15 modulo 17. The product argument cannot simply
be reused at grade twelve, even though the relevant linear sources
are silent. The original order-thirteen failures and
[separate Lean certificate](../../erk12-twenty-four-forward-alias/LEAN.md)
are unchanged.

## Reproduction

The [short exact filtration replay](verify-block-filtration.py)
reconstructs the pinned literal and verifies 967 lower, 270 intermediate,
and 245 top pairings without enumerating paid rooted trees. It uses the
standard library, checks the owner fold, and retains the separate
size-21 exactness check. Run it from this directory without `-O`:

~~~sh
python -B verify-block-filtration.py "$(git rev-parse --show-toplevel)"
~~~

For the original enumeration-based replay, run:

~~~sh
python -B replay.py .. \\
  --prior-receipt ../order-20-factorial-71/receipt-20-factorial-71.json
out=$(mktemp)
python -B replay.py .. \\
  --prior-receipt ../order-20-factorial-71/receipt-20-factorial-71.json \\
  --emit-literal > "$out"
cmp tableau-20-factorial-70.json "$out"
~~~

The standard-library replay checks the input hashes, compares the old forward and retained reverse charts to the earlier structural receipt, verifies 7,910 owner-fold entries and the finite rooted identities, and requires the reproduced literal to match SHA-256 `172b4074ca84dc5546907eacc434780a980662b1bfaa51c99e6b43ecab2e5e44`.
