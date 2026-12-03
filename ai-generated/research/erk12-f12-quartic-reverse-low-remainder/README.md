# Low reverse remainders and the stationary Jacobi old-bank boundary

This records two exact restrictions on the degree-five \(E=TQ_4\) F12 cardinal chart, separately from the [moved order-ten method](../erk12-f12-quartic-adjoint-moving-nineteen-ten/). It is not a general order-twelve exclusion: the cubic-remainder moving branch is not closed.

Let \(T=1-X\), \(J_5\) be the monic Jacobi polynomial for \(XT\), \(Q_4\) monic and coprime to \(J_5\), \(J_5=(X+a)Q_4+W\), and \(D=(\int_X^1TW)/T\). The [actual reverse-band gate](../erk12-f12-quartic-adjoint-fixed-front-high-cap/) requires \(D=L W\) modulo \(Q_4\) with \(L\) affine.

If \(\deg W\le2\) then \(\deg(D-LW)\le3\), so this is an exact equality of polynomials, not just a quotient relation. In that case \(W\) must be a nonzero constant times \(T^k\) for \(k=\deg W\). To prove this, differentiate \(\int_X^1TW=TLW\). At a root \(r\ne1\) of \(W\) of multiplicity \(m\), comparing the order of \(TLW'\) with the other terms forces \(L(r)=0\). There can be only one such \(r\), and it must be real because \(L\) is real affine. Then \(W\) is a constant times \(T^\ell(X-r)^m\), and the definite integral from \(r\) to \(1\) cannot be zero: the integrand has one strict sign on the open interval between the endpoints, also when \(r>1\). This contradicts its \(TLW\) expression at \(r\). The remaining powers \(W\propto T^k\) do satisfy \(D=(T/(k+2))W\). The same argument applies to a cubic remainder if the \(Q_4\) multiple is literally zero; the nonzero cubic multiple is open.

In the **stationary** old bank \(K_6=XJ_5\), let the actual last old clock be a root \(h\) of \(J_5\), \(K_5=XJ_5/(X-h)\), and \(L_h=(JK_5-K_6/6)/K_5(h)\) its original high primitive, with \(Jf(c)=\int_0^cf\). The first two original high payments \(I(TQ_4 L_h)=I(TXQ_4L_h)=0\) imply \(I(TW L_h)=0\), because \(I(TJ_5L_h)=0\) by \(XT\) orthogonality. But for \(W\propto T^k\), \(k=0,1,2,3\), these are incompatible:
\[
 I(T^{k+1}L_h)=\frac{w_h T(h)^{k+1}}{(k+2)h}>0 .
\]
Here \(w_h\) is the true positive Gaussian weight for \(XT\). Fubini reduces the primitive term to \(I(T^{k+2}K_5)/(k+2)\); the \(K_6\) term vanishes by \(XT\) orthogonality. The remaining Gaussian integrand after removing \(XT\) has degree \(k+5\le8\) and is zero at every Gaussian node except \(h\), where the derivative cancels the same factor in \(K_5(h)\). This checks the exact higher signed obstruction without any raw stage fitting.

An independent stationary boundary is even simpler. With the required coefficient-twelve error \(\epsilon=I(XTJ_5^2)\), every off-unit raw scalar mass on the thirteen distinct scalar nodes is exactly zero, whatever \(Q_4\) and whatever the six off-old nonterminal labels. Indeed its full scalar cardinal is \(K_6T P_5\) times a nonzero scalar, \(\deg P_5\le5\); the continuous integral is \(\epsilon[X^5]P_5\) while the assigned coefficient-twelve correction is its negative. This is zero output support in the *physical* ordinary covector. No active tableau follows from a stationary old entrance. The cited moved method breaks this cancellation by a nonzero \(B_4\) in \(K_6=X(J_5+B_4)\).

## Replay

With Python 3 and SymPy:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
