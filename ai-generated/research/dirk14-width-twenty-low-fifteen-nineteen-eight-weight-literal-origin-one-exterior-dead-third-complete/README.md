# The dead third debut is impossible with one weighted exterior singleton

**Theorem.** Consider the normalized real width-twenty DIRK14 seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Then the third proper retained debut has nonzero sixth head.

The new proof excludes the last remaining placement of the alleged dead third debut: the two preceding live raws at actual stages \(7,8\). The alternatives with the second live raw at stage \(7\) or a ghost predecessor to stage \(8\) were already excluded. This is not an exclusion of the all-live chart or an unrestricted stage bound.

## 1. Two possible ordinary-grid norms for the last placement

Suppose there is a dead third debut. The [stage-seven second-live exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-stage-seven-closed/README.md) and [terminal-ghost exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-terminal-ghost-closed/README.md) leave only the two actual live rows at \(7,8\), followed by the dead weighted raw \(9\). Let \(u,v,r,w\) be the original clocks of those first three proper debuts and the fourth proper debut. As in the earlier proofs, all four are distinct nonzero roots of the same ordinary proper hull \(W_\theta=J_7+\theta J_6\). In particular if the fourth raw is itself an unweighted helper, its actual clock is still that of its ordinary-weighted class.

On the actual consecutive live placement the [two terminal column equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-terminal-live/README.md) give \(P_9(u/r,v/r)P_{15}(u/r,v/r)=0\). Those are the exact monomial polynomials of that proof, including its branch with a zero linear elimination pivot. Define
\begin{equation}
   H_i(u,v,r)\coloneqq r^i P_i(u/r,v/r),\qquad i\in\{9,15\}.
\tag{1}
\end{equation}
The corresponding norms are products over distinct proper-root indices: all 210 ordered triples for \(H_9\), and 105 triples with the first two indices unordered for \(H_{15}\), which is symmetric in them. The actual \(u,v,r\) force the respective norm to vanish for at least one of the two choices. The previous exact degree caps are \(540\) and \(435\). For the same two live clocks in either case the [calibrated fourth-debut theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-calibrated/README.md#2-a-fourth-debut-polynomial-of-degree-at-most-four) gives a fourth polynomial of degree at most four, \(Q_{u/r,v/r}\), with \(Q_{u/r,v/r}(w/r)=0\).

## 2. There are seven factor fields to check at 727

The two exact interpolation modes compute the homogeneous norms on all 727 prime-field parameter samples. Each reconstruction uses the seven split roots, keeping multiplicities at repeated samples and using the homogeneous expression when a role endpoint is zero. Both the finite-difference and power-sum interpolants verify every sample. The degrees \(540,435\) attain their characteristic-zero caps and the leading coefficients reduce to \(82,318\), respectively. The first norm has four simple irreducible factors of degrees \(8,46,225,261\). The second has three simple irreducible factors of degrees \(2,84,349\). The norms are coprime modulo \(727\); each relevant factor is checked rather than omitting any possible residue based on this fact.

In each case full degree and unit leading coefficient force \(\theta\) to be integral at every compatible place above \(727\). If its valuation were negative, the top-degree term would have strictly smallest valuation among all terms of its vanishing norm. As in the [prior 727 closure](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-third-terminal-ghost-closed/README.md), extend such a place to the actual clocks and any coefficients. The ordinary hull has unit leading coefficient, so its roots are integral. In each of the seven residue factor fields the specialized hull is square-free with nonzero constant term. The actual proper clock residues are therefore nonzero and distinct. In particular \(r\) is a unit, as are all normalized proper-clock difference factors used in the quartic. The exact normalized head evaluations are also nonzero in the checked roles. We only reduce the already-derived characteristic-zero equations, not the unproved graded structure of any residue tableau.

## 3. Ordered and unordered role coverage

At a simple root of either reduced norm, the root expansions of the square-free \(W_{t+Y}\) show that exactly one role of that norm vanishes, because every vanishing role contributes at least one power of \(Y\). For \(H_9\) this is the same ordered-role argument as before: Frobenius fixes each of \(u,v,r\), and their residues lie in the factor field. The check enumerates all ordered triples of linear roots and finds the unique vanishing role.

For \(H_{15}\) simplicity instead fixes \(r\) and the **unordered** pair \(\{u,v\}\). Frobenius either fixes both entries or exchanges them. The residue pair is therefore either two different linear roots or the two roots of a single irreducible quadratic divisor of the hull. The check enumerates both possibilities in the factor field. It evaluates the symmetric \(H_{15}\) on sum and product (power sums of the pair obey \(s_j=(u+v)s_{j-1}-uvs_{j-2}\)). Thus it covers the unique actual pair whether or not the two entries themselves are in the field.

The fourth polynomial is symmetric in the two live clocks, even though their actual chronology is ordered. In the calibrated formula \(G=x(x-a)(x-b)\) and its moment kernel \(R\) are unchanged by exchanging \(a,b\), while the two calibrated evaluations are exchanged. The two Hermite primitives and their derivative and affine multiplier rows are then exchanged componentwise. The marked primitive \(I_0\) is unchanged by its uniquely specified interpolation conditions. Hence the three two-by-two determinants \(D,X,N\) all change sign, and \(X(I_0'D+N)-I_0D^2\), and its divisor \(x^5(x-1)^5(x-a)^3(x-b)^3\), are unchanged. This proves that either ordering gives the same quartic and, for a quadratic pair, that its coefficients lie in the factor field.

For a quadratic pair, the replay implements its two-dimensional quotient directly, using the multiplication relation of the quadratic divisor and its conjugate to invert a nonzero scalar. It evaluates the exact rational fourth expression at seven fixed distinct base-field arguments different from \(0,1\). These cannot equal a quadratic pair entry. Each evaluation has zero quadratic component. Five values determine the degree-at-most-four polynomial, and the two modes choose different sets of five and verify all seven values. No larger splitting field, enumeration of field elements, or arbitrary choice of matrix row ordering is needed.

## 4. The contradiction at the fourth debut

Divide \(W_t(\bar r x)\) by the three paid normalized old-clock factors; for the quadratic-pair case the first two factors are removed as their single quadratic in normalized time units. In all seven fields this leaves a degree-four polynomial coprime to the actual calibrated fourth quartic. The check computes their gcd in the factor field. This rules out common roots even in a residue extension, which is necessary because the actual fourth label need not be linear over the factor field. But the reduced \(w/r\) must be a root of both. This contradiction eliminates the last consecutive-live placement and proves the stated theorem.

## Replay

The two modes give exact factor digests, role receipts, and all seven fourth gcds. The symmetric quadratic case uses only its two-dimensional quotient, not a field containing all seven roots.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
