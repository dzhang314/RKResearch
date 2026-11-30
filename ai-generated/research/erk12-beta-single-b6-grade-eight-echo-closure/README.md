# Sharp p11 obstruction for the one-direction late B6 echo

This is a separate proof for the [genuine exact late B6 echo](../erk12-beta-single-b6-grade-eight-echo/README.md), not a claim about all repeated-clock methods. It allows the clocks and quadratic scalar \(Q\) in that mechanism to move. A bounded exact diagnostic binds both real physical adjoints on their lower required grades, but it fails at p10; it does not refute the obstruction.

The hypotheses are the twelve distinct raw sites \(0,e\), ten later ordinary clocks away from \(0,e,1,\zeta\), the earlier old B6 rough bank and two actual modes \(h/F,h\) at grade seven with \(F=X-\zeta\), the literal single late B6 copy at \(e\) after all ordinary stages, and its exact echo
\[
 A_{\mathrm{late}}=A_{\mathrm{early}}+\lambda\nu A,\quad
 \Delta=e_{\mathrm{late}}-e_{\mathrm{early}}-\lambda\nu
                       \quad\text{annihilates }\mathcal{V}_{10}.
\]
Here \(A\) on the right is the eighteen-row earlier array, \(\lambda\ne0\), and the extended row \(\nu\) is zero on the six rough axes and the late copy, with raw numerator \(F\). The two same-clock columns genuinely differ at size eight. The ordinary scalar masses retain \(\nu_i/p_i=J(c_i)/[\varepsilon(1-c_i)Q(c_i)]\) with nonzero denominators and quadratic \(Q\) at most; the quartic \(J\) has \(J(1)\ne0\). This is exactly the compatible family of scalar recipes used in the echo.

## The true V10/V9 null hierarchy

The actual through-six rough residual and one-clock-multiple ranks kill all six rough coordinates of any annihilator through at least seven. Barycentric pure-clock moments on the twelve raw sites and the actual rational mode force a factor \(F\) in its raw numerator. The physical mode at \(e\) is honest, so there is no unmatched family pole residue. A through-ten annihilator therefore has aggregate proportional to \(\nu\); a through-nine annihilator has numerator \(F\) times an affine polynomial. There is at most one lift of any aggregate to either true annihilator space: two lifts differ by a pure same-clock difference, which already fails size eight.

Let \(g=\nu(C-e)\) on the earlier stages, extended by zero on the late stage. The actual echo relation through ten implies \(gA=0\) on \(\mathcal{V}_8\) and \(gCA=0\) on \(\mathcal{V}_7\). Indeed add one or two extra leaves alongside a child of size at least seven and apply the echo equation; the values at ordinary stages have the actual corresponding clock factor while the two copies have the common factor \(e\). For the smaller input sizes these evaluations are already paid by flat moments. The raw \(g\) kills all flats through nine, and these two primitive identities then give all its nonflat nulls through nine. Thus the through-nine null space is \(\langle\Delta,g\rangle\), and the through-ten null space is \(\langle\Delta\rangle\). This uses actual low profile responses, not just raw scalar site counts.

## The two full physical adjoints cannot be bound at p11

If the complete physical shifted row \(\widehat p\) were true p11, then
\[
 W_0=\widehat p A_{\mathrm{full}}-\widehat pT_1,\qquad
 W_1=(\widehat p C)A_{\mathrm{full}}-\widehat pT_2
\]
kill \(\mathcal{V}_{10}\) and \(\mathcal{V}_9\), respectively, by rooted attachment and the exact Fubini identities. Put \(p\) for the earlier scalar output with both same-clock masses assigned to the early copy; write \(p_l\) for the actual late mass and \(\tau=\lambda p_l\). By strictness the physical late-column entries are \(-p_lT_1(e)\) and \(-p_lT_2(e)\), fixing the \(\Delta\) coefficients uniquely. On the earlier eighteen rows the first actual equation reduces to
\[
                   (p+\tau\nu)A=R,\qquad R=pT_1+\tau T_1(e)\nu .
\]
The second reduces to \((pC+\tau e\nu)A=pT_2+\tau T_2(e)\nu+\mu g\). Since \(R=0\) at the last earlier ordinary column, which has no later receiver in the earlier array, its actual second equation fixes \(\mu=2\tau T_1(e)/3\). Hence
\[
                    (pC+\tau e\nu)A= R\,T_2(C)/T_1(C) .
\]
If \(R_i=0\) on all ordinary stages after a given ordinary column, the two left receiver rows agree on all those stages: \(p_i(c_i-1)+\tau(e-1)\nu_i=-2R_i\). Strictness then makes the two right-hand sides equal at the current column. The factor \(T_2/T_1=(1+2C)/3\) is not 1 there, so \(R=0\) at the current clock. Induction forces \(R=0\) at all ten ordinary clocks. In the specified scalar recipe this would give ten roots of a degree-at-most-four polynomial comparing \(Q(X)(1-X)^2\) to a nonzero multiple of \(J(X)\). It is nonzero at 1. This is impossible. The proof is not dependent on enforcing the stronger full \(gA=0\) used by the diagnostic.

## Bounded exact binding at lower grade

The script constructs the physical full \(pA\) row with the exact live echo on its right, and the physical full \(pCA\) row with an actual **degree-three** correction \(\mu_3\nu(C-e)(C-t)(C-b)\) in addition to the two desired low rows. This term really vanishes on \(\mathcal{V}_7\), but exactly fails a \(\mathcal{V}_8\) test. It checks all 486 true p9 and 1,205 ordinary10 conditions, alongside all 1,205 echo-V10 equations and all 85 actual W1-through-seven nulls. Its first selected p10 failure is exactly \(8\mu_3\ne0\) on the root with a size-eight bush and a leaf. The extra cubic direction is not available in the true V9 null space, explaining why this verified diagnostic cannot extend to p11 under the stated hypotheses.

## Replay

Use Python 3, SymPy, python-flint, and the adjacent exact echo packet:

~~~sh
python3 -B bind9.py
sha256sum -c MANIFEST.sha256
~~~
