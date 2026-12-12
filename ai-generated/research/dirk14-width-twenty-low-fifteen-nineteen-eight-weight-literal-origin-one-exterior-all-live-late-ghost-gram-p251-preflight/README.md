# Unrun p251 Gram norm preflight for a late ghost at the weighted fourth debut

**Status.** Source draft only. The p251 arithmetic has not been run. This packet prepares a norm diagnosis, not a residue-factor exclusion or a stage bound.

## Physical scope

Take the normalized real DIRK14 width-twenty seven-pair chart with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, exactly one ordinarily weighted exterior singleton, and a noninvariant \(U=F_6^0\). Require that the first physically weighted nonorigin raw be the fourth proper retained debut, and that an exterior ghost be physically later than the third live proper debut. The [weighted-fourth calibration](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-calibration/README.md#4-a-physically-late-ghost-forces-the-terminal-diagonal-to-be-zero) then gives the actual terminal diagonal \(\delta=0\) and the preceding Gram determinant \(\Gamma=0\). That proof places the unique late ghost at stage 9 and the weighted fourth at stage 10. The clock of that ghost may coincide numerically with a proper label.

This draft only addresses that late-ghost branch. It does not use the separate nonzero third-tap theorem for the earlier-ghost placement, does not assume \(\delta=0\) for that placement, and makes no assertion about an earlier or later first physically weighted raw, invariant \(U\), other supports, or the unrestricted stage count.

## The homogeneous polynomial and its degree price

Write \(u_1,u_2,u_3,r\) for the four **original**, unscaled proper clocks, \(r\) the physically weighted endpoint. They are distinct nonzero roots of \(W_\theta=J_7+\theta J_6\). Let \(e_1,e_2,e_3\) be the elementary symmetric coefficients of the three early labels. Set
\begin{equation}
 \begin{split}
  Z_j&\coloneqq \frac{420}{j+5}r^3-\frac{420}{j+4}e_1r^2
                     +\frac{420}{j+3}e_2r-\frac{420}{j+2}e_3
                    \quad(j=0,1,2),\\
  \mathcal G(u_1,u_2,u_3;r)&\coloneqq Z_0Z_2-Z_1^2 .
 \end{split}
\tag{1}
\end{equation}
Indeed, in units of \(r\) the polynomial of the three early labels is
\(x\prod_{i=1}^3(x-u_i/r)\). Thus \(Z_j=420r^3\int_0^1 x^j x\prod_i(x-u_i/r)\,dx\) at the nonzero original \(r\), and
\(\mathcal G=420^2r^6\Gamma\). The common multiplier \(420\) clears denominators \(2,\ldots,7\), so (1) is an integer polynomial and is evaluated without dividing by \(r\) or any role clock after specialization. Its degree in the endpoint coordinate is at most six and in each earlier coordinate at most two, since each \(Z_j\) is affine separately in every \(u_i\). Its total homogeneous degree is six.

Let \(\mathscr N(\theta)\) be the product of (1) over a distinguished root index for \(r\) and an unordered triple of distinct remaining root indices, \(7\binom63=140\) factors. Indices are retained with multiplicity for specialization. The polynomial in the seven root variables is symmetric and integral, so \(\mathscr N\in\mathbb Z[1/6435][\theta]\) by the fixed leading coefficient \(6435\) of \(W_\theta\) and the fundamental theorem of symmetric polynomials. At large real \(\theta\), six roots stay bounded near the six simple roots of \(J_6\), by their simplicity in \(J_6+\theta^{-1}J_7\); the remaining root is \(O(\theta)\) by the root sum. Such a single possibly large root participates in \(\binom63=20\) endpoint factors and \(6\binom52=60\) factors as an earlier label. Consequently
\begin{equation}
                          \deg \mathscr N\ \le\ 20\cdot 6+60\cdot 2=240 .
\tag{2}
\end{equation}
A genuine late-ghost proper quadruple must give \(\mathscr N(\theta)=0\).

## Why test 251 and what would constitute a usable place

The candidate prime \(251\) does not divide \(6435\) or \(420\), and \(251-1>240\). Thus evaluating (1) for every prime-field parameter and interpolating determines the exact reduced norm of (2). The preflight checks every sample against the interpolant, including the ten values beyond the 241 needed by the degree bound. The alternate direct mode replaces the elementary-symmetric evaluation of (1) by the exact coefficient expansion of the monic early cubic, and replaces finite differences by finite-field power-sum interpolation. These are alternative arithmetic realizations of the **same** norm, with all sample root multiplicities kept.

Attaining reduced degree \(240\) would certify the exact characteristic-zero degree and a \(251\)-unit leading coefficient. Then any characteristic-zero \(\theta\) satisfying the vanishing norm is algebraic and integral at every place over \(251\): a pole would make the highest term of strictly least valuation. The hull can then be made monic by its unit leading coefficient, so its roots are integral at a chosen extension of the place. A degree drop or zero reduction would not justify that conclusion from this preflight.

Independently, the script diagnoses the hull at all reduced norm factors using coprimality with \(W_\theta(0)\) and the Sylvester determinant \(\operatorname{Res}_X(W_\theta,\partial_XW_\theta)\). The latter has parameter degree at most 13 because it is the determinant of a 13-by-13 matrix with affine parameter entries, so fourteen exact determinant evaluations suffice; all prime-field repeated-root and zero-root flags are independently checked by the sample factorizations. This diagnostic neither discards a factor with a bad hull nor claims that a zero residue clock prevents evaluation of (1).

In a later screen, a simple norm factor and a square-free hull would permit the formal root-lifting argument: each vanishing role contributes at least one parameter order, so exactly one distinguished endpoint and unordered triple vanish. Frobenius fixes the endpoint and stabilizes the triple; those three roots can be represented by a union of irreducible hull factors of total degree three in the factor field. Repeated norm factors or repeated hull roots would require separate coverage. The present preflight does **not** create those factor fields, test a companion equation, or exclude any role.

## Fixed resource bounds

In one invocation the script uses exactly \(251\cdot140=35{,}140\) Gram-role evaluations, at most 251 split reconstructions of degree-seven hulls, and 14 small modular Sylvester determinants. The sample splitting field degree is at most 12: it is the least common multiple of degrees of irreducible factors in a partition of seven. The possible degrees are checked explicitly. The only norm factorization is one polynomial of degree at most 240 **over the prime field**. Interpolation holds at most 251 samples and 241 coefficients. No residue-factor extension, field-element search, or new prime is included. The wrapper imposes a 15-second wall cap on the arithmetic invocation; an unexpected result or timeout is a stop and report, not a request to expand the run.

## Prepared invocation, not run

After the source is approved and both pinned parents are available, the standard preflight or, separately, its direct counterpart can be run by the wrapper. No expected numerical transcript is included in this unrun source draft.

~~~sh
sha256sum -c SHA256SUMS
bash preflight.sh
# Independent mode, when requested:
bash preflight.sh direct
~~~
