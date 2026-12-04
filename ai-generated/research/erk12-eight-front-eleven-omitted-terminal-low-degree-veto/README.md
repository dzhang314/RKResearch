# Eleven live rows: the omitted terminal root with quadratic-or-lower numerator

This closes the distinct eleven-live eight-row Cash–Karp case where the first adjoint is zero, the terminal clock is one, the second-adjoint alias is zero, and \(u(1)=0\) with \(\deg u\le2\). The 19-stage bound is not changed: in particular the cubic omitted-terminal case and repeated clocks are outside this packet.

Keep the actual output numerators \(u,v\) and the interpolants \(W,U_E,U_\Delta\) from the preceding packets. Put \(a=\deg U_E\). The zero alias is \(uU_E=pW\), with \(p\ne0\), \(\deg p\le2\), \(a\le7\). For any actual endpoint-zero branch (old endpoint \(s\)) we have \(uU_\Delta=vU_E\). The exponent rule for \(D\) in the previous packets applies unchanged, treating the omitted terminal as an off-grid position for this rule. Thus \(D\mid u,U_E\), \(u/D\mid v\), and on every nonterminal output
\[
 b_i(U_E/D)(c_i)=\frac{p(c_i)(u/D)(c_i)}{N_{11}'(c_i)}.
\tag{1}
\]
If \(\deg D\ge2\), test exact quadrature against \(P_6\): the quotient has degree at most five and the nominal barycentric numerator has degree at most nine. This first kills the terminal correction; then the squared integral of that quotient is zero by the same nominal moments, impossible. Hence \(\deg D\le1\).

In particular \(a\ge6\). If \(a\le5\), use (1) with no division. Since \(\deg(pu)\le4\), its test against every polynomial of degree at most five leaves only a possible terminal correction \(\eta f(1)\). Thus the integral functional of \(U_E\) is \(\eta\) times evaluation at one on these degrees. Its degree-five kernel takes a nonzero value at zero, contrary to the actual origin value (or \(U_E=0\) if \(\eta=0\)).

## Two elementary reductions

First, write \(g=\gcd(u,W)\), \(u=g u_0\), \(W=gT\), so \(p=u_0q\) and \(U_E=qT\). On all retained outputs with \(q\ne0\), \(u_0E=T\). If an effective exception to this equality occurs at a live root, that root uses a zero of \(q\) (unless it is the omitted terminal). Any nonzero old off-grid zero of \(p\) is also a zero of \(q\), by the actual value \(U_E=pE\) and relative primality.

Second, use the following exact two-point moment observation. If the regular nonterminal differences satisfy \(E=T\), the omitted terminal value is zero and \(T(1)\ne0\), then for every test of allowable degree the linear output marks and exact quadrature give
\[
 \int T f=b_{\rm last}T(1)f(1).
\tag{2}
\]
If \(\deg T\le5\) and there is no second exception, testing against \(P_6\) is impossible. If \(T\) has degree six and \(T=(X-y)R\), \(y\ne1\), the degree-six extension of (2) for \(R\) is
\[
 \int R f=c_y f(y)+b_{\rm last}R(1)f(1),\qquad \deg f\le6 .
\tag{3}
\]
This follows by subtracting \(f(y)\) and applying (2) to the quotient. The coefficient \(c_y\) is nonzero by testing (3) against \(P_6\); its terminal coefficient is nonzero. Thus whenever a true output branch is a polynomial multiple \(wR\) on the nonterminal clocks and vanishes at the terminal, its ordinary unmarked equation, by exact quadrature, forces \(w(y)=0\). The same argument works with a linear mark killing the terminal if the regular branch times that mark is \(vR\). All such polynomials below have the required degree for exact quadrature.

The identity \(uU_\Delta=vU_E\) holds for **every** actual \(\Delta\) if \(a=6\): the polynomial difference has degree at most ten and vanishes at the ten nonterminal active clocks and origin. If \(a=7\), the same identity for all \(\Delta\) follows whenever there is one additional zero distinct from those clocks and origin. A zero of \(p\) at an old nonorigin off-grid clock is such a zero; so is the terminal when \(U_E(1)=0\); so is a nonorigin off-grid zero shared by \(u,U_E\). A double zero at a retained live clock also suffices.

## Wherever the identity holds for every branch

If \(p(s)u(s)\ne0\), the identity makes every \(\Delta(s)=0\), immediately contradicting the true old-endpoint extended-bush residual.

Suppose \(p(s)=0\), so \(q(s)=0\). If \(u_0\) is linear, \(q\) is proportional to \(X-s\), and \(T\) has degree \(a-1\), with \(u_0 E=T\) on all nonterminal outputs. If \(T(1)=0\), the equality holds also at the terminal and testing \(T\) against degrees through five forces either \(T=0\) or \(T\propto P_6\), contrary to \(T(1)=0\). If \(a=6\), \(T\) has degree five; testing \(T\) against \(P_6\), with the single missing terminal value, is impossible. If \(a=7\), \(T(1)\ne0\). Evaluating the all-branch identity at one gives \(v(1)=0\), so \(v=(X-1)w\) and \(u_0U_\Delta=wqT\). If \(u_0\) and \(q\) are relatively prime, \(u_0\mid w\). Otherwise \(u_0\) is proportional to \(X-s\); then \(U_\Delta(s)=0\) and \(T(s)\ne0\) also force \(u_0\mid w\). In both cases \(u\mid v\), and the ratio is affine by \(a=7\). The old midpoint selector is nonzero (the only possible off-grid zero of \(p\) must also be a zero of \(q\), namely \(s\)), so the earlier two-row veto applies.

If \(u_0\) is constant and \(p(s)=0\), \(E=T\) on the active clocks except possibly at the terminal and one nonterminal root \(z\) of \(p\). If \(\deg T\le5\), zero exceptions are impossible by the square equation. One effective exception must be at a Gauss root, by testing against \(P_6\), with \(T\propto P_6/(X-z)\); this cannot be the terminal and cannot give the required zero at the terminal for a sole nonterminal exception. With two effective exceptions, \(u=(X-1)(X-z)\) up to scale and \(p\) is proportional to \((X-s)(X-z)\). If \(a=6\), \(T\) has degree four, so testing against \((X-z)P_6\) (degree seven) is exact and has zero nominal barycentric sum, but leaves a nonzero terminal term, impossible. If \(a=7\), cancel \(X-z\) in the all-branch identity; terminal evaluation gives \(v=(X-1)w\), and \(U_\Delta\) is proportional to \(w(X-s)T\). Its actual zero at \(z\) gives \(w(z)=0\), restoring \(u\mid v\) and the affine-ratio veto with the midpoint selector paid.

The other subcase with \(p(s)=0\) has \(a=7\), \(p\) proportional to \(X-s\) and \(\deg T=6\). There is no possible nonterminal exception, and the terminal must be effective. Again \(v=(X-1)w\). If \(u/(X-1)\) is constant or is relatively prime to \((X-s)T\), the all-branch identity immediately restores \(u\mid v\). If its single root \(y\) equals \(s\) with \(T(s)\ne0\), the actual \(U_\Delta(s)=0\) restores division instead. Otherwise the only issue is \(T(y)=0\): then \(T=(X-y)R\), and cancellation in the identity gives \(U_\Delta\) proportional to \(w (X-s)R\). Thus \(\Delta=wR\) on the nonterminal grid (including any \(y\) on that grid), \(\Delta(1)=0\), and (3) forces \(w(y)=0\). This again gives affine ratios and the same veto.

Finally, suppose \(u(s)=0\) but \(p(s)\ne0\). Then \(u=(X-1)(X-s)\) up to scale and \(u_0\) is constant (its denominator factor cannot vanish at \(s\)). On the nonterminal outputs \(E=T\); there is no possible nonterminal zero of \(u\). Hence \(T\) has degree six with an effective terminal exception, as otherwise the square or the degree-six \(P_6\) test contradicts the moments. Write \(T=(X-s)R\). The all-branch identity reduces to \((X-1)U_\Delta=v pR\), up to a nonzero normalization. If \(p(1)\ne0\), it gives \(v=(X-1)w\); thus \(\Delta=wR\) on nonterminal outputs by the true barycentric values and is zero at the terminal. Equation (3) forces \(w(s)=0\) and hence \(\Delta(s)=0\). If \(p(1)=0\), \(p\) is linear: indeed \(T\) has degree six, so \(\deg p=a-6\le1\). Test the true output equation with \(X-1\): the regular values of this marked profile are \(vR\) and its terminal value is zero. Equation (3) now forces \(v(s)=0\), again \(\Delta(s)=0\). This deals with all global-identity cases.

## The remaining a=7 case

We may now suppose the identity is not already known for every \(\Delta\). In particular \(p(s),p(m),u(s)\ne0\) (any such selector zero at the old nonorigin clocks supplies the extra interpolation node), and \(U_E(1)\ne0\). With \(D\) constant, \(u\mid v\) for every endpoint-zero branch, and its ratio is affine by \(a=7\); the two-row veto applies. With \(D=X-y\) up to scale, the mixed equation restores full divisibility unless \(y\) is a common root of \(u,W\) off-grid, or \(W\) has a multiple zero at that live root. This is the one-residue/one-correction argument of the nonzero-alias packet: \(v=(u/D)w\) has \(\deg w\le2\), so \(wW/D\) has polynomial part of degree at most nine, and uses one nonzero mixed coefficient unless the indicated cancellation occurs.

The root \(y\) cannot be terminal because \(U_E(1)\ne0\). In either remaining cancellation case \(u=(X-1)(X-y)\) and \(g=u\). Thus \(E=T\) on the nonterminal nodes except a possible \(y\); if \(y\) is live, \(W\) is multiple there, so \(T(y)=E(y)=0\) and the equality holds there too. The single effective terminal exception forces \(\deg T=6\), so \(p\) is linear and \(T(1)\ne0\). For every endpoint-zero branch \(v=(X-1)w\). If off-grid \(y\ne0\), then \(u(y)=U_E(y)=0\) gives the extra interpolation node, already handled above. If \(y=0\) and \(T(0)\ne0\), the actual value \(U_\Delta(0)=0\) immediately forces \(w(0)=0\). If \(y=0\) and \(T(0)=0\), write \(T=X R\); the regular values are \(\Delta=wR\), with zero terminal value, and (3) forces \(w(0)=0\). If \(y\) is live, \(T=(X-y)R\). When \(p(y)\ne0\), interpolation gives the regular polynomial values \(\Delta=wR\) also at \(y\), so (3) forces \(w(y)=0\). When \(p(y)=0\), the polynomial \(uU_\Delta-vU_E\) for **any** actual \(\Delta\) has a double root at \(y\), since \(u(y)=U_\Delta(y)=0\) and \(U_E\) has a double root there. This is an extra interpolation condition, hence the global identity already handled.

Every case either contradicts the actual endpoint bush directly or gives affine ratios with the midpoint selector paid and the same two-row contradiction. Thus the stated omitted-terminal cell with \(\deg u\le2\) is excluded.
