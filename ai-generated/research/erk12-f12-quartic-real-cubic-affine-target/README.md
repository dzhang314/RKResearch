# A real quartic with a genuine cubic affine high remainder

There is a real algebraic monic quartic \(Q_4\) with four distinct simple real roots, coprime to \(J_5\), whose literal reverse remainder satisfies the two original high affine tests with a **cubic** \(W\) and nonzero \(Q_4\) multiple. This is a high-polynomial fixture only. It does not pay the old primitive contacts, a Runge–Kutta row, or any ordinary order. Indeed the selected slope is not the subsequently necessary exceptional slope for a fully independent actual old source frame.

Put \(Y=1-X\), \(J^-(Y)=J_5(1-Y)\). For a polynomial \(P(Y)\) define the exact weighted reverse operator \(\mathcal D(Y^i)=Y^{i+1}/(i+2)\); in physical \(X\) this is \(P\mapsto\int_X^1(1-c)P(1-c)\,dc/(1-X)\). Take \(R=3/5\), \(\beta=1/4\), \(C=1/5-\beta=-1/20\), \(\alpha=C(5/2-R)\). Let
\[
 J^-=\sum_i j_iY^i=(1-20Y+120Y^2-300Y^3+330Y^4-132Y^5)/132,
 \qquad \widehat W=w_0+w_1Y+w_2Y^2+Y^3.
\]
The original two polynomial identities are
\[
 Q_4(1-Y)=\{\mathcal D\widehat W-(\alpha+\beta Y)\widehat W\}/C,
 \qquad J^-=(R-Y)Q_4(1-Y)+\omega\widehat W .
\]
Take \(G=C\omega-R\alpha\). When \(G\ne0\), the coefficients of \(Y^0,Y^1,Y^2\) in the second identity determine the three \(w_i\) in triangular order. The coefficient of \(Y^5\) is automatic by the leading term. The coefficient of \(Y^4\) is automatic with the stated \(\beta=1/4,\alpha\). The remaining \(Y^3\) coefficient is exactly the following univariate polynomial equation after multiplying by \(506880000 G^3\):
\[
\begin{split}
0={}&506880000G^4-57600000G^3
     -1152000G^2R+2560000G^2\\
   &-25600GR^2+80800GR-52000G-384R^3+1480R^2-1450R+375 .
\end{split}
\]
At \(R=3/5\) use the unique root in the exact rational interval \((.05797454,.05797455)\), with nonzero derivative. Then \(\omega=(G+R\alpha)/C\simeq-.0194908823\), so \(W(X)=\omega\widehat W(1-X)\) is genuinely cubic. Both literal identities hold; in particular the difference of the original weighted reverse primitive divided by \(T\) and the true affine multiple of \(W\) is \(\omega C Q_4\), not zero as a polynomial. Its coefficient \(\omega C\simeq.0009745441\) is live.

The outward sign replay isolates four disjoint simple real \(Q_4\) roots, approximately \(-.00566024,.45839395,.73245462,.91481167\), and verifies \(W\ne0\) at each; this proves coprimality with \(J_5\). The characteristic-zero symbolic replay checks the original identities and the explicit quartic eliminant. No arbitrary numerical fitted tolerance enters either proof.

## Replay

Python 3, python-flint and SymPy:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B replay.py | cmp - replay.log
