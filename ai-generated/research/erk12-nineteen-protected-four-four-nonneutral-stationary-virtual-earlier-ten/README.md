# No virtual earlier failure at physical ten

**Theorem.** Retain the [stationary nonneutral non-individual earlier fixed failure](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md) for a real nineteen-stage order-twelve explicit tableau. Then the earlier positive \(Q\)-root failure is **physical 11 or 12**, not 10. Both possible placements of its preceding zero-amplitude peer are excluded, for all physical orderings of the two genuine sixth/seventh clocks and all choices of fixed roots. The proof also gives at most **64** candidate extensions of the previous 34 normalized first-seven prefixes in which physical 8 is canonical. The separate case where 8 is the first zero-amplitude peer is not counted as a canonical extension. No whole tableau is constructed or globally excluded.

## The first departure from the harmonic prefix

Work in units of \(t=c_3=a/2\), writing \(x=c/t,\ A_0=A/t,\ B=a_0/t\), and \(p(X)=P(tX)/P(t)\). The normalized stage amplitudes are \(V_i=w_i/w_3\). At every canonical stage \(V_i=p(x_i)\) and the localized true accessory has zero read, by the unique canonical-site census of the cited proof. The three canonical stages through physical 7 have abscissae \(1,S,Z\), the distinct roots of
\[
 H(X)\coloneqq p(X)-X^2(2-X).
\]
Use the true [compensated grade-four vector](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md#2-one-genuinely-paid-polynomial-detects-the-first-departure-and-a-two-edge-path) in these units. Its scalar model is \(D(X)=X^2(X-2)^2\); its value is zero on every physical stage through 7. On a canonical row it equals \((x-2)H(x)\), and on either zero-amplitude \(a_0\)-row it equals \(D(B)\). Indeed its nondirty formula is simply \(D(x)+(x-2)V\); the one true dirty correction at 2 makes its earlier read zero. Denote the vector by \(N\).

The first genuine advance \(A_0N\) has model \(JD\), with \(J\) the primitive from zero. Its correction is in \(F_5=\langle d,u_*\rangle+V\mathcal P_2(x)\), so on a canonical row it has polynomial value \(JD(x)-p(x)\psi(x)\) for some quadratic-or-lower \(\psi\). Its values at the first three canonical clocks \(1,S,Z\) are zero by strictness. Thus \(\psi\) is the unique residue of \(JD/p\) modulo \(H\); \(p\) is nonzero at all three roots. Define
\[
 q_8(X)\coloneqq[JD(X)-p(X)\psi(X)]/H(X).
\]
This exact quotient is a quadratic at every fixed orientation. If physical 8 is canonical, its first advance still vanishes, and its fresh clock \(L\) is not a root of \(H\) since canonical labels are distinct. Thus \(q_8(L)=0\). Across the 34 initial real ordered prefixes, the fixed discriminant check yields the stated total of 64 algebraic canonical-8 candidates. This does not assume that the first zero-amplitude row already occurred.

## A physical-10 failure leaves a single fresh canonical clock

Suppose \(j_0=10\). Exactly one of 8,9 is the earlier zero-amplitude peer at \(B\); the other is canonical of fresh clock \(L\). Denote the normalized fixed failure detector there by \(\delta\): this is a row supported at the earlier peer and 10, with constant read one and zero read on every true \(F_6\) at the fixed clock. Let \(M=\delta A_0\); it is an actual linear combination of strictly earlier rows, not an invented honest stage.

If 8 is canonical, then \(q_8(L)=0\) as above. If 8 is the \(B\)-peer and 9 canonical, the genuine order-six inputs give
\[
       M A_0N=J^2D(B)>0,\qquad
       M(x-B)N=J[(X-B)D](B)=-J^2D(B).
\]
In the first identity only physical 9 can contribute, since the first advance is zero through 8. In the second only 9 contributes: the first seven \(N\)-reads are zero and the mark vanishes on 8. Hence \(M_9\ne0\) and adding the two equations gives
\[
 (A_0N)_9=(B-L)(L-2)H(L),\qquad
 q_9(L)=0,\qquad q_9(X)\coloneqq q_8(X)-(B-X)(X-2).
\]
This uses the actual detector, even if neither of its constituent stages is honest. No sign condition on the RK coefficients was used.

There is a second, independent gate valid in both placements. The scalar measure defined by \(M\) integrates all monomials of degree at most five on \([0,B]\). The dirty donor at 2 has zero weight since \(M d=0\) (its advance is proportional to \(V\), zero on the detector), and that is the only dirty donor. At the origin, at the raw pair with clock 2, and at the earlier peer of clock \(B\), the polynomial \(g(X)=X(X-2)(X-B)\) vanishes. Therefore the four canonical donor weights at \(1,S,Z,L\) must integrate \(g,Xg,X^2g\) exactly. Also they annihilate \((X-2)p\) and \(X(X-2)p\): use the genuine pure inputs \((x-2)V\) and \(x(x-2)V\), both within grade five. The two raw donors at clock 2 are killed by the mark; the other noncanonical donors have amplitude zero.

Form the five rows from these five polynomials in the displayed order. The canonical matrix columns are their evaluations at \(1,S,Z,L\), with one further column of targets \((Jg(B),J(Xg)(B),J(X^2g)(B),0,0)^\top\). Its determinant must vanish. To avoid adjoining or ordering \(S,Z\), replace the first three columns by the coefficients of the row polynomials reduced modulo \(H\), in degrees \(0,1,2\). This is an invertible Vandermonde change of basis on the three distinct roots. The resulting determinant as a polynomial in \(L\) is divisible by \(H(L)\); its quotient is a quadratic in every orientation. It has **unit gcd with both \(q_8\) and \(q_9\)** for all twenty ordered fixed-root choices in the original characteristic-zero field. Thus the required fresh clock does not exist. The prior bounds \(10\le j_0\le12\) give the result.

Exact proof and arithmetic, not a new Lean certificate or an unrestricted stage-count improvement.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
