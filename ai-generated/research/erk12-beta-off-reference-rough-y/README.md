# Two true rough size-five reads off the Radau reference, with an independent fourth moment

This is a real causal ingress and paid-direction result, not an ordinary order-twelve tableau. Two actual first-stage receivers \(x,y\) have nonzero shared incoming size-five error, and \(y\) is **not** a reference atom. Consequently an honest B6 hole placed immediately after them can receive a real causal degree-six pulse that changes only the fourth actual adjoint \(pC^3A\), while preserving \(pA,pCA,pC^2A\). The true rank and shape checks below use original physical rows.

## Exact off-reference ingress

Use the same literal old seven-row B6 bank and through-five nominal alias primitive plane \(U,V\) of the adjacent grade-five release. Let \(x=3/20\), \(H=XJ_4\) with the same degree-four \(J_4\). Put \(L_x=V'(x)U-U'(x)V\). After the first true \(x\) row solves through input size four, the only remaining nominal primitive of the actual old-plus-\(x\) kernel is \(L_x\); its derivative at \(x\) is zero. The \(x\) incoming error evaluates on that kernel as \(-L_x(x)\). Hence the desired real row at \(y\), with its incoming size-five error \(\eta H(y)\) matching the **same** nonzero defect \(\eta\) as at \(x\), is compatible if
\[
 H(x)L_x(y)-L_x(x)H(y)=0.
\]
The degree-five numerator is divisible by \(y(y-x)\). Its monic cubic factor for this \(x\) is
\[
 y^3+(84383/24015)y^2-(386611/96060)y+1274/1601.
\]
The three simple real branches are approximately \(-4.45685510,\ 0.26223742,\ 0.68085545\). Each has nonzero \(H(y)\) and \(L'_x(y)\); all are disjoint from the reference and old guards. The middle branch is used for the weighted example.

The source computes the exact incoming row in the degree-three field and checks every original through-five read, not just the single nominal elimination equation. The actual \(y\)-to-\(x\) coefficient is nonzero on all three embeddings, near \(0.11231816\) on the middle one. The actual through-five ranks on widths seven, eight and nine are exactly \(7,8,9\). The genuine \(x,y\) incoming size-five errors are both nonzero and proportional exactly as \(H(x),H(y)\). The polynomial decoder on the first nine original columns realizes both actual rows and yields true ordinary profile polynomials through-six. The old honest B6 at \(e=1/2\), inserted immediately after \(y\), remains a physical hole rather than the polynomial continuation. Adding two ordinary rows gives actual V6 prefix ranks \(9,10,11,12\). Its unit tap through the first nine is genuinely V5-null while nonzero on size six (the recorded bush).

## Fourth paid direction with genuine chronology

Let \(J_4\)'s four real roots and \(0,e\) be the exact degree-ten \(\ell_1=\int_0^1(1-X)\) reference with masses \(q_s\). For a polynomial \(R\), \(\psi(R)=\ell_1(R)-q_eR(e)\). On the causal nodal \(N_3=X(X-x)(X-y)\) this leaves exactly four nonzero signed reference masses, since \(y\) is no longer a root of \(J_4\). The \(4\times4\) moment block \(\psi(X^{i+j}N_3)\) for \(0\le i,j\le3\) is nonsingular by the four-root Vandermonde, even with signed weights. The literal exact field solve therefore gives a cubic \(P\) with
\[
 (\psi,\psi X,\psi X^2,\psi X^3)(N_3P)=(0,0,0,1).
\]
An actual stage correction \((N_3P)(c_i)\tau_e\) at each later ordinary receiver is strictly causal. The receiver at \(e\) itself is not changed, and all earlier polynomial sites are roots. Its degree six respects the first **actual** size-seven profile response to a V5-null tap.

For a root-defined full physical prefix, put five further rational ordinary sites at \(1/10,1/3,2/5,11/25,3/5\), and \(B_7=(X-x)(X-y)\) times their nodal. Let \(W(s)=q_s[(X-e)H]'(s)\). Use \(\epsilon=10^{-18}\) and four further ordinary clocks defined by the monic \(P_4=J_4+\epsilon R_3\), where
\[
 R_3=\frac{(X-e)(1-X)}{B_7W}\pmod {J_4}.
\]
All four simple, disjoint real brackets and their nonzero guards are checked. With \(N=B_7P_4\), their cardinal weights are the adjacent paid ordinary rule for \(L_3=\epsilon\); unlike before neither \(x\) nor \(y\) is a reference root, so both use the ordinary nonintersection formula. The exact residue \(\Lambda_sN(s)=\epsilon/H'(s)\) at the five roots of \(H\) gives degree-eleven ordinary scalar quadrature, with the origin and endpoint reserves as in the adjacent packet. It also pays the actual \(H\) mode since the honest hole and final endpoint have zero \(H\) coefficient. Thus the actual transpose of the change is exactly
\[
 \Delta(pA,pCA,pC^2A,pC^3A)=(0,0,0,\tau_e).
\]
The final strict endpoint is \((p-b_{\mathrm{pre}}A)/b_{20}\) so \(bA=p\). This verifies **a fourth independent direction**, not that the earlier three adjoints or the fourth already equal the full desired moment rows.

Both barycentric directions on the twelve effective ordinary scalar sites still annihilate all actual V10, using the real source-grade polynomial bounds; the six nonorigin old rough columns and the \(e\) hole have zero weight in both. The weighted example gives ordinary seven, and all flat first-Beta eleven/ordinary twelve conditions, with the next high adjoint coupling deliberately not fitted.

## Replay

~~~sh
python3 -B ingress.py
python3 -B paid.py
sha256sum -c MANIFEST.sha256
~~~

Use Python 3, SymPy and python-flint, retaining the adjacent exact polynomial-hole packet and its dependencies. The independent raw split-field leaf-graft checks run at 2521 and 2687; each recomputes the full literal transpose changes and the genuine \(1205/85/572/913\) V10/ordinary-seven/flat conditions. The exact real conclusion is the displayed algebraic construction and outward real branch guards, not an inference from split primes.
