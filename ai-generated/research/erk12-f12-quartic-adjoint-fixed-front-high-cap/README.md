# Two original affine high defects at the fixed moved quartic-adjoint head

This excludes order twelve at the **particular exact twelve-row real head and \(Q_4\)** of the [moved degree-five 19/10 control](../erk12-f12-quartic-adjoint-moving-nineteen-ten/), for any choice of distinct all-live off-old nonterminal raw labels on the original cardinal chart, with terminal \(1\), and the fixed \(E=TQ_4\) first-adjoint polynomial up to a nonzero scalar. It does not exclude moving the old head or \(Q_4\), using another first adjoint, or changing the ordinary/raw support. In particular this is not a global width-19 lower bound.

## Original high source and bands, independent of the chosen raw clocks

The old audit checks the high contrast of the two actual normalized safe size-seven trees
\(\texttt{[[][][][][][]]}\) and \(\texttt{[[[][][][]][]]}\). All their children have size at most five. Consequently both normalized profiles have the same true values on every evaluated old and raw clock, independent of the raw shape, and the same old decoded polynomial. Their difference on the old hidden stages, however, has a nonzero actual \(q_h\) contrast, seen by both separate rooted recursions and separated from zero by an outward interval. Under the unary operation the corresponding actual size-eight discrepancy is \(V(L)\) for that contrast combination \(L\), because its prior discrepancy and decoded polynomial were both zero. The two lower contrasts already occur in true size seven by the independent actual size-six source rank. Subtracting those gives an actual high actuator at size eight. This is not inferred just from a third permitted polynomial.

On any proposed live raw mesh the map \(V\) is injective on primitive polynomials of degree at most five even after restricting to the six nonterminal entries. Indeed their raw cardinals span \(T\mathbb R[X]_{\le5}\); if all six entries vanish then \(I(T L^2)=0\), so \(L=0\). No positivity of the \(\lambda_i\) is used. Thus the actual size-seven discrepancy rank is at least two. For order twelve the four distinct live \(\eta C^j\) marks kill that space, which then has rank exactly two. The [graded covariance proof](../erk12-f12-cubic-adjoint-reverse-band-cap/) of the degree bands uses only these actual spans, \(E\), and the true marked primitive payments, not the polynomial degree of \(E\). It applies with the actual size-eight high actuator here: the first three high marks are required. Its necessary bands are \(d_2\in\eta\mathbb R[C]_{\le1}\), \(d_3\in\eta\mathbb R[C]_{\le2}\), \(d_4\in\eta\mathbb R[C]_{\le3}\), and \(\eta C^jN\in\eta\mathbb R[C]_{\le j+1}\) for \(j=0,1,2\).

## The actual degree-five change gives a different high condition

Let \(R_6\) be the monic nonterminal raw nodal polynomial. On the three independent actual primitive columns the first three marks correspond to the weight-\(XT\) rows \(Q_4, XQ_4, X^2Q_4-R_6\) acting on \(L/X\). On polynomials of degree at most four the row kernel in polynomials of degree at most five is the line \(J_5\). Since \(Q_4\) is coprime to \(J_5\), the first two rows are independent, and rank at most two then requires
\[
 R_6=Q_4 C_2+\kappa J_5
\]
for a monic quadratic \(C_2\). If \(\kappa=0\), the raw polynomial contains all four simple \(Q_4\) roots, contrary to six active true \(\eta\) entries. This gate concerns the actual six raw roots, not a projected mesh. Write \(C_2=X^2+c_1X+c_0\), and \(J_5=(X+a)Q_4+W\), \(\deg W\le3\). At every actual nonterminal raw clock,
\[
 C^2E=-(c_1+\kappa)CE-(c_0+\kappa a)E-\kappa TW,\qquad E=TQ_4 .
\]

For the original strict block \(N\), write normalized action
\({\cal L}(P)_i=\sum_{j>i}\lambda_jN_{ji}P(c_j)/\lambda_i\).
The three direct degree bands, along with \(d_1=\eta\), give \({\cal L}(T^r)=J_{\rm rev}(T^r)+E A_{r-1}\), \(1\le r\le4\), where \(J_{\rm rev}P(X)=\int_X^1P\), and \(\deg A_{r-1}\le r-1\). Since \(TW\) is in that polynomial span, \({\cal L}(TW)=J_{\rm rev}(TW)+E A\) with \(\deg A\le3\). The other three degree bands give \({\cal L}(C^jE)=E B_{j+1}\), \(\deg B_{j+1}\le j+1\). Apply the action to the displayed actual pointwise identity, and divide the resulting equation by \(\kappa\ne0\) and by the nonzero \(T(c_i)\). The polynomial
\[
 D+Q_4 P_3,\qquad D=\frac{J_{\rm rev}(TW)}{T},\quad \deg P_3\le3,
\]
has degree at most seven and vanishes at all six distinct actual off-unit sites. It is \(R_6\) times an affine polynomial. Reducing modulo \(Q_4\) and substituting the original \(R_6\) relation forces \(D\) to be an affine multiple of \(W\) modulo \(Q_4\). Equivalently the four actual values \(D(q)/W(q)\), on the four simple distinct real \(Q_4\) roots \(q\), must lie on an affine line. The denominators here are separated from zero independently.

[replay.py](replay.py) checks the original \(W\) and reverse primitive \(D\) on the exact moved root, with no expanded eliminated polynomial used to choose their signs. The affine fit determined by the first two \(Q_4\) roots misses the third by \(-0.07589119783964314155479\) and the fourth by \(+0.06941532249739192167687\), both rigorously separated. These two defects are independent of the raw \(C_2,\kappa\); no tuning of that raw mesh can repair this fixed head. This use of the affine condition is different from demanding a vanishing fourth direct high mark, which only occurs at size thirteen.

## Replay

With Python 3 and python-flint, using RK_RESEARCH_DIR to find the frozen witness if needed:

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B replay.py | cmp - replay.log
