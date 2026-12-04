# Nonliteral first marked adjoint: the third causal receiver obstructs order twelve

This is the genuine alternative to setting both first suffix adjoints equal to their scalar values. Keep the fixed nine-row half front, its quartic decoder and scalar output positions, the ten-row suffix with first eight distinct off-anchor clocks (with or without an earlier unit), then half and final unit. Keep the literal unmarked row \(q_0=b^\top B=b^\top(I-C)\) on the suffix. Do **not** assume that the first marked row is literal, or that the size-six states are polynomial. This packet excludes the case when its first-eight defect is nonzero. It does not cover a nonliteral \(q_0\), and does not exclude any unrestricted stage count.

Write \(a=1/2\), \(K=X(X-1/4)(X-a)\), \(N_8=\prod_{i<8}(X-c_i)\), and \(\eta_i=1/[K(c_i)N_8'(c_i)]\). The original first-level order conditions on \(H_{10}=KP_6\) imply that the \(q_1\) defect on the first eight coordinates is \(\alpha\eta\) for some \(\alpha\). Indeed \(q_1=b^\top CB\), and its reference row is \(b^\top(I-C^2)/2\); the scalar rule is exact on the reference polynomial of every \(H_{10}\) input, because the resulting degree is at most eleven. The defect at the half clock is \(\zeta=b_8(1-a)^2/2\ne0\), since only the terminal unit taps it and \(q_0\) there is literal. Take \(\alpha\ne0\). The replay rechecks the original front decoder and short-child spans; the full first marked order identity gives the row
\[
 \ell=(\alpha\eta,\zeta,0)
\]
annihilating all actual suffix deviations of rooted weights through size ten.

**Compensated Gaussian moments.** For an actual profile \(\mathbf z\), write \(p_{\mathbf z}=D\mathbf z_{\rm front}\) and \(\delta_{\mathbf z}=\mathbf z_{\rm suffix}-p_{\mathbf z}(c)\). Multiplication by the full tableau satisfies
\[
 \delta_{A_{\rm RK}\mathbf z}=B\delta_{\mathbf z}+g_{\mathbf z}(c),\qquad
 g_{\mathbf z}=Jp_{\mathbf z}-p_{A_{\rm RK}\mathbf z}\in KP_2 .
\]
The inclusion follows from the literal forward integral and value rows at the three contacts. For a short-child discrepancy \(h\in H_d\), all true moments of \(Bh\) are \(\int X^s J_Xh\) through \(d+1+s\le12\): apply the original order identity to one extension and subtract the integrated decoded polynomial. Similarly \(b^\top C^s B^2h=\int X^s J_X^2h\) through \(d+2+s\le12\). For the latter, expand the actual suffix deviation twice as above and use the already verified first-level rule on the \(g_{\mathbf z}\) term. These comparisons refer to original trees and their linear combinations.

For \(d=6,7,8\), the true \(\ell C^r Bh=0\) for \(0\le r\le9-d\) follows by using an extension and extra root leaves. The decoder correction vanishes in this pairing: it is a polynomial of degree at most \(5+r\), vanishing at all three anchors, with its first-eight part killed by \(\eta\). Subtract the half-clock multiple of the unmarked pairing. It follows that first-eight \((c_i-a)(Bh)_i/K(c_i)\) are samples of a polynomial \(P_h\) of degree at most \(d-2\). The half value is \(\theta P_h(a)\), with \(\theta=\alpha/[\zeta N_8(a)]\); this is the partial-fraction form of \(\ell Bh=0\), since the barycentric pairing of \(R(X)/(X-a)\) is \(-R(a)/N_8(a)\) for \(\deg R\le7\).

Subtracting consecutive actual moments now gives the functional
\[
 \mathcal R(p)=\sum_{i<8} b_i(1-c_i)K(c_i)\frac{p(c_i)}{c_i-a}
              +b_8(1-a)\theta p(a).
\]
It satisfies \(\mathcal R((X-a)p)=\int(1-X)Kp\) for \(\deg p\le7\), and \(\mathcal R(X^r P_h)=\int(1-X)X^r J_Xh\) for \(0\le r\le10-d\). Let \(W=66X^4-132X^3+84X^2-18X+1\); it is orthogonal against \(P_3\) for \((1-X)K\). Let \(\widehat h\) denote the cubic obtained by converting the first four target moments \(\int(1-X)X^r J_Xh\) to this Gaussian polynomial form.

For \(h=K,K(4X-1)^2\), the target against \((1-X)W\) is zero, as checked exactly. Therefore \(P_h=(X-a)\widehat h+\kappa_h W\), using the four moments after multiplying by \(X-a\). Their cubics are coprime, and the first clock \(t\ne a\) is a literal zero of both states. Thus \(W(t)\ne0\) and at least one \(\kappa_h\ne0\). The unmultiplied zeroth moment implies \(\mathcal R(W)=0\). Multiplying in succession by \(X-a\) proves \(\mathcal R(WP_4)=0\); since \(W(a)\ne0\), \(\mathcal R\) is exactly the four-node Gaussian rule with masses divided by \(\lambda-a\) on degree at most eight. In particular any state of size six or seven has
\[
 P_h\equiv (X-a)\widehat h\pmod W .
\]

**The early scalar and original third-receiver gates.** Let \(t,y,w\) be the first three suffix clocks and \(U=(X-t)(X-y)\). For the size-six companion \(h_c=K[(4X-1)^2-(4t-1)^2]\), the first two receiving values vanish; hence \(((X-a)\widehat h_c/U)\bmod W\) has no cubic coefficient. For \(h=KU,KXU\), the actual first three values vanish, so the cubic quotients \(((X-a)\widehat h/U)\bmod W\) both vanish at \(w\). Here \(U,W\) are coprime: \(W(t)\ne0\) above, and if \(y\) were a Gaussian node, both \(H_7\) Gaussian targets would vanish at \(y\), impossible by the determinant of their two linear conditions in \(t\) (exact gcd in the replay).

A second extension supplies a new gate *before* any of the late contacts is chosen. Put \(K_p=K/(X-a)\), and take the actual auxiliary vector
\[
 v_i=K_p(c_i)\ (i<8),\qquad v_8=\theta,\qquad v_9=0 .
\]
For either size-six \(h\) write \(r_h=P_h(a)=\kappa_h W(a)\) and \(Q_h=(P_h-P_h(a))/(X-a)\). Then the actual vector \(Bh\) is \(KQ_h(c)+r_h v\) up to a terminal coordinate, with \(KQ_h\in H_7\). At least one \(r_h\ne0\), so the true moments of \(Bv\) follow from the second-extension moments above. Their model source is the polynomial \(v_* = K_p(1-W/W(a))\). To see this, the continuous source after subtracting \(KQ_h\) and dividing is
\[
 (J_Xh-KQ_h)/r_h = v_*+(J_Xh-K\widehat h)/r_h .
\]
The last summand has zero moments against \((1-X)P_4\) by the Gaussian target definition and the two \(W\)-target identities; hence its single extension contributes zero to all moments through \(s=4\). Thus \(b^\top C^s Bv=\int X^sJ_Xv_*\), \(0\le s\le4\).

The same actual size-ten-and-below \(\ell\) test, applied after two extensions of this \(H_6\) source and with up to two additional leaves, gives \(\ell C^r Bv=0\), \(0\le r\le2\). In transferring it from the original profiles, the pure decoder terms are killed directly and the \(B\)-applied \(H_7\) terms by the one-extension identities. Therefore \(Bv\) has a degree-at-most-five numerator \(P_v\), with the same half compensation, and \(P_v\equiv(X-a)\widehat{v_*}\pmod W\).

Write \(P_K,P_{KX}\) for the actual state numerators. Their known Gaussian residues determine \(P_K\) (degree at most four) from its value zero at \(t\), and \(P_{KX}\) (degree at most five) from its values zero at \(t\) and \(tP_K(y)\) at \(y\) (only one donor at that receiver). Similarly \(P_v\) follows from its residue, zero at \(t\), and \(P_K(y)/(t-a)\) at \(y\). The first-two-value fits for the degree-five polynomials use a linear multiple of \(W\), uniquely by \(W(t)W(y)\ne0\) and \(t\ne y\). At the third literal receiver, the two available donors have clocks \(t,y\). Evaluating their reciprocal \(1/(X-a)\) in the linear Newton basis gives the necessary equality
\[
 P_v(w)=\frac{P_K(w)}{t-a}
 -\frac{P_{KX}(w)-tP_K(w)}{(y-a)(t-a)} .
\]
This is an original three-receiver consequence and is independent of the late clocks and the value of \(\alpha\).

**Exact exclusion.** Clearing the multiplication-by-\(U\) denominator, the two H7 cubics' resultant in \(w\) has its invertibility determinant cubed and one degree-twelve factor. After using the companion equation and eliminating \(y\), the exact resultant has degree 96 in \(t\); remove \(W(t)^6\), known nonzero, to obtain a primitive degree-72 projection. Modulo 101 this polynomial retains degree and factors into degrees \(1,8,22,41\). The companion retains its full leading degree in \(y\), with a linear gcd, and at least one original \(w\) cubic retains its full leading degree, again with a linear gcd. The first three clocks are distinct and avoid \(a\); \(W(t),W(y)\) remain units. In every residue field the expected and actual expressions in the final displayed equality differ. The unit leaders and denominators make the reductions valid for any putative solution by successive integrality at prolongations of the 101-adic valuation. Hence the entire nonzero-\(\alpha\) alternative under the stated \(q_0\) and front hypotheses is impossible; no late-tap search is needed. This is not an unrestricted lower bound and was not formalized in Lean.

Replay engineering check: field zero and nonzero controls are asserted, and field values are compared explicitly against zero. The arithmetic uses no truthiness of raw finite-field elements.
