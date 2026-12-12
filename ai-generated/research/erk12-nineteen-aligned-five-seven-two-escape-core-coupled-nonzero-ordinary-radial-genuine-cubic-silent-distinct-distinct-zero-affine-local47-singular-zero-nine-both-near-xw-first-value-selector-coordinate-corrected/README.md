# Coordinate-corrected single-selector for the true \(XW\) value jet

The first immutable selector (manifest a3b38be08f913406a050a728d0cca980a9a24cb5b1e0647f44b1cf1024358c78) stopped at its near donor precision guard before giving arithmetic output. Its dense coefficient variable is \(\delta=X-2\), but some evaluations passed a physical clock directly to a Horner routine in \(\delta\). At the near donor this evaluated the scalar defect coefficient at \(X=y+2\), so the tracker correctly refused a digit that would then need an unknown second head jet. This is an implementation-coordinate error, not an unpaid head coefficient in the original equation.

This independently sealed correction explicitly separates Horner evaluation at \(\delta\) from evaluation at physical \(X\) (which first subtracts \(2\)), at every old donor, receiver input, upper fit evaluation, and formal check. The first repaired lower difference is formed from \(p(Y)/V_Y-p(y)/V_y+q(Y)-q(y)\), after exact transmitter division, so the only terms dividing a head contain the true \(O(t)\) scalar factors. The common head-independent term is subtracted directly. No second near-head coefficients, alternate inputs, extra scans or fallback logic are added. This corrected driver has not run.

This is the same **unrun arithmetic selector**, not a new mathematical result. It asks one finite arithmetic question from the [both-near necessary condition](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-near-two-rank-and-both/README.md#3-a-single-first-jet-condition-is-necessary-for-the-original-upper-input): for the original input \(T=XW\), is
\[
 \overline{P_T(2)/t}+\bar\lambda\,\overline{p_0(2)/t}=12,\qquad
          \bar\lambda=-\bar P_T'(2)/45?
\]
If the returned value differs from \(12\) with every named guard checked, it excludes only the remaining two-near branch of the paid rational \((0,9)\) disc. If the value equals \(12\), this calculation gives no exclusion. A failed guard gives no conclusion. There is no other upper input, prime, root enumeration, alternate pivot hypothesis, or fallback search.

## 1. Precision and actual original rows

The [physical second-square inputs](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-tenth-second-square/README.md) supply \(r\) and \(Q\) through order two, the actual \(y\) and \(Y\) shifts through order two, the far data through order one, and the two near heads through order one. The selector reuses those pinned exact input digits, and it cross-checks the actual \(V_y\) and \(V_Y\) first digits \(8,12\) of the earlier hand computation. It does **not** read a second coefficient of either near head. Its coefficient arithmetic tracks known precision: adding takes the common known truncation, multiplying by a coefficient of positive valuation can increase the precision relative to the truncated factor, and dividing by a unit retains only the provably known digits. The exact factors below justify powers of \(t\) removed in characteristic zero; a numerical zero in the selector does not supply that divisibility.

The first-five input fits use both virtual affine filled evaluations obtained from the two actual filled heads, the true literal, and the two coefficients of the remainder after exact filled subtraction and harmonic division by \(\delta=X-2\). This is the same integral unit frame in the lower source. The genuine transmitter defects \(d_T\) are affine on the marker and have the exact factor \(\delta\), before either physical near donor is substituted. On each near donor the scalar part of \(d_T/\delta\) is \(O(t)\), from the exact center first-five calculation and its true harmonic factor. Thus the second known coefficient of \(d_T(j)/(\delta_j V_j)\) never requires the second head coefficient. Take the true near/tenth difference and divide by \(t\) only after that characteristic-zero cancellation. Apply this both to the three original lower rows (with their actual driver corrections) and to \(XW\).

For a lower row let \(V_{\rm raw}\) be the genuine first-five advance less its primitive and the original \(W_0\)-driver correction. Recover the combined cubic \(\widetilde{PL}\) and scalar \(\ell\) **jointly**, not by reducing the original pole in \(PL\). Its two anchored values at \(1,2\) are fixed. On the true harmonic pair use the two normalized coefficients of
\[
   \widetilde{PL}+\ell\,\delta w_h/f=V_{\rm raw}(X,f,w_h)/f
                       \pmod{Q}.
\]
The exact polynomial factor \(\delta\) is removed from the right numerator first; then \(X^2\) is a unit on the harmonic quotient. At the actual untapped far receiver use
\[
   \widetilde{PL}(z)+\ell(z-2)W_z/V_z
                      =V_{\rm raw}(z,V_z,W_0(z,V_z))/V_z .
\]
The far head is a unit. At the rational center the harmonic constant gives \(\ell/3\) after the anchored \(2\) value is removed, and its linear coefficient gives the derivative. These, and the values at \(1,2,z\), give full rank in the cubic. Thus this **actual** coefficient matrix is a unit solve throughout both required digits; the center is used only to justify inversion and for verification, and no first-order interpolated value is assigned from the center. The true receiver affine polynomial is \(V_{\rm raw}(X,V,W_0)-V\widetilde{PL}-\ell\delta(P-mV)\), before its exact division by \(\delta\). Include the true divided marker row. Use the three actual compensated donor columns and this true original receiver frame to compute \(\mathsf I,\mathsf H,\mathsf H_j\) by their original Cramer replacements.

For the upper \(XW\) old frame use the actual nine pure features \(P,XP,X^2P,\psi,V,V\delta,\ldots,V\delta^4\) and the exact old row transformations. In the normalized near/tenth columns the fixed-head difference passes through a **polynomial** \(\delta\) division before evaluation. The part divided by the head is \(O(t)\): after subtracting the constant harmonic remainder plus \(4B(2)\), its rational-center term vanishes exactly. Its precision after the subsequent difference divided by \(t\) therefore uses only first near-head digits. The original right-hand side is the first-five scalar primitive \(J\) plus the paid tenth tap correction. In the repaired row the latter is evaluated from the true original moments as
\[
 \frac{(N(Y)-D(Y)V_Y)/t}{12V_Y(z-y)}
    \left[\frac{(z-Y)(d_T(y)/t)}{\Delta_y/t}
           +\frac{(Y-y)d_T(z)}{\Delta_z}\right].
\]
Here all actual denominators are units; \((N(Y)-D(Y)V_Y)/t\) is paid from the true marker data, and divided \(d_T(y)\) is taken using its exact transmitter factor before substituting its head. In particular the potentially variable second clock shift of \(Y\) is used only where already known, not to pay a missing tap normalization. The eight-by-eight old unit solve with the \(V\delta^4\) coefficient fixed to \(0\) or \(1\) recovers respectively the true particular and null direction to both needed digits.

Finally form both true upper numerators and divide by their full monic \(\Pi_7=(X-2)(X-1)Q(X-y)(X-z)(X-Y)\) in the coefficient ring. The actual proof has paid exact divisibility; the selector checks the remainders to both digits and checks both degree caps, the independently known \(\bar p_0\), and \(\bar P_T(15)=24\). It then reports the two first value coefficients and their single prescribed combination. The expected result of that last equality is **not** built into the driver.

## 2. One bounded run

Every direct parent manifest and its payload files is independently hash-checked by the driver; the only executed parent is the pinned original second-square replay, whose stdout must exactly match its own receipt. There is a hard 20-second runtime cap inside the selector; no network access, writes, or analysis of alternative selectors. Review EXPECTED_INVARIANTS.txt before interpreting the returned value.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 20s python -B replay.py [pinned-research-parent-directory]
