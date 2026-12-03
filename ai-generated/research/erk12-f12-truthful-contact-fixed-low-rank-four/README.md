# Fixed-old-fibre cap at the truthful rank-two entrance

Keep the **specific** algebraic old rows from
[the truthful contact and exact low-collapse ingress](../erk12-f12-truthful-contact-low-collapse/).
Take the relaxed paired payout on seven distinct raw sites, including
a non-folded contact at the old \(h=1/2\) row and a separate terminal
\(1\). Assume all raw masses and nonterminal first adjoint entries
are live, as well as the actual two lower and one high source conditions.
An ordinary order-twelve completion with degree-six \(E=TQ_5\)
and **quartic** off-unit remainder is impossible at this old fibre.
This does not rule out changing the old head, remainder degree,
a failed support guard, or a different architecture.

Write \(R_6=(X+a)Q_5+uU\) for the literal off-unit raw polynomial,
where \(U\) is monic quartic, \(u\ne0\), and put
\[
 P=XU-Q_5,\qquad p=[X^4]P,\qquad V=P-pU .
\]
Then \(Q_5\equiv -V\bmod U\), \(\deg V\le3\), and \(V\ne0\):
otherwise \(U\mid Q_5,R_6\), contrary to the live nonterminal adjoint.
The original four lower marks on \(L=L_x,L_y\) appear from
\(X^jE\) interpolated on the seven actual raw sites, \(j=0,\dots,3\).
They test \(TF_j\) where \(F_j=\operatorname{rem}_{R_6}(X^j Q_5)\).
For the relaxed lower actuator
\(\lambda_i W_i(L)=I(\kappa_i L)+a_L/R_7'(c_i)\),
the mark is \(I(TF_j L)-a_L[X^5]F_j\) by the actual top
Lagrange coefficient. The first \(F_0=Q_5\) fixes \(a_L\).
On subtracting \([X^5]F_j Q_5\) in the other three, the tested
span is exactly \(U,V,TV\) among original degree-at-most-four
polynomials; in detail, the second tests \(U\), the third adds
\(P=XU-Q_5\), and the fourth adds \(XP-pQ_5=pP+XV\).
Thus the two actual lower polynomials \(L_x/X,L_y/X\) must each
pair to zero with \(V\) and \(TV\) under the \(XT\) integral.
The three genuine high marks would additionally give
\(I(TV L_h)=0\), but that assumption is not needed for this veto.

The four lower test rows on \(1,X,X^2,X^3\) have exact rank four
in the specific pinned cubic real field; their fifth, genuine
high row leaves that rank unchanged. Therefore \(V=0\), already
impossible. No claim regarding the rank of a different old
fibre or a \(T^5\) reverse band is used.

## Replay

Python 3, SymPy and python-flint through the pinned old source:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B fixed.py | cmp - fixed.log
