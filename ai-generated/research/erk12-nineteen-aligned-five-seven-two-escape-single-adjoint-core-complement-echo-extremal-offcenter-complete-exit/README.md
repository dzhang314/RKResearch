# The off-center extremal complementary echo is impossible

**Theorem.** In the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) one-clock core with \(\alpha=0,\delta=1,\beta=0\), the forward clean echo cannot occur. The central host and the rank-three and shifted alternatives were proved impossible earlier. This packet excludes all four remaining off-center fixed hosts of the rank-four extremal pair chart. No claim about both-fresh inlets, inserted peers, dense status, or the unrestricted 19–20 interval is made here. Exact characteristic-zero proof, not native Lean.

## 1. One exact projection in the quartic field

Use the [finite and central extremal theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-extremal-finite-center-exit/README.md), with its genuine first pair \(y=\lambda/t\), actual echo polynomial \(E(t,z)\), clean grade-six gate \(G_0(t,z,y)\), quadratic \(Q(\mu)\), clock-witness gate \(W(t,z,y)\), and cross-advance gate in \(\mu\) from equation (3). There is no new tableau modeling in this packet.

Let
\[
             K=\mathbb Q[\xi]/(66\xi^4-132\xi^3+84\xi^2-18\xi+1).
\]
The quartic is irreducible modulo 19 by the Rabin check in the [rank-three echo proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-rank-three-complete-exit/README.md). Every off-center real host specifies a field embedding of \(K\). In \(K[t,z]\) form \(R_1=\operatorname{Res}_y(G_0,W)\), and in \(K[t]\) form \(T_1=\operatorname{Res}_z(E,R_1)\). These exact polynomials have degrees \((156,96)\) and 708 respectively.

For a cubic \(A=a X^3+bX^2+cX+d\) and another polynomial \(B\) of degree \(m\ge3\), let \(P\) be its formal pseudo-remainder, computed by the \(m-2\) descending coefficient eliminations. On the roots of \(A\) it equals \(a^{m-2} B\). The fixed cubic–quadratic determinant, retaining the quadratic slot even at a realized degree drop, therefore equals
\[
                          a^{2m-4}\operatorname{Res}_X(A,B).
\]
This follows from the determinant product over the three cubic roots and is an identity of formal polynomials. The replay constructs both resultants this way, first in \(y\), then in \(z\), reducing every coefficient modulo the fixed host quartic. Each scale division is performed by reversing the polynomial in its remaining variable or variables, inverting the reversed divisor with its nonzero constant coefficient by truncated Newton multiplication, reversing the quotient, and checking the full multiplication identity in \(K\). Thus neither a modular guess nor a numerical expansion is used in these divisions.

The exact integer-local polynomial \(T_1\) is divisible in \(K[t]\) by the guard product
\[
        P(2t)^{48}(\operatorname{lc}_z E)^{36}
                       \operatorname{Res}_z(E,3z^2-15z+20)^6 ,
              \qquad P(X)=D_5(X)/(X-\xi).
\]
The replay divides these three powers exactly and checks each multiplication identity. The quotient has degree 324. Every guard is nonzero at an actual real tableau: the first by the true clean5 read, the second by the exact cubic-leading-coefficient-zero exit at all fixed hosts, and the third because \(3z^2-15z+20\) has no real roots while the echo at such a root would give \(J_5^*(tz)=0\), with \(t\ne0\) and all roots of \(J_5^*\) real. Hence the quotient is a necessary equation in the same actual \(t\).

## 2. A good place excludes all four conjugates

Use the simple place of \(K\) over 491 with \(\xi\equiv232\). Its existence and simplicity are direct polynomial checks. In this place the exact \(R_1,T_1\) reduce to the directly recomputed original residue resultants, also checked coefficient by coefficient. The 324-degree quotient has integral-local coefficients and retains its leader. Thus an actual \(t\) is algebraic and integral at a place extending this one.

Let \(T_2\) be the original characteristic-zero cross-advance projection: take the exact resultant of \(Q\) and (3) in \(\mu\), then with \(G_0\) in \(y\), then with \(E\) in \(z\). The known input degrees in \(\mu\) are \(2,4\); the formal degree bounds after this elimination in \(t,z,y\) are \((60,22,16)\), and after the next elimination the formal \(z\)-degree bound is 146. The residue calculations attain every eliminated degree. Hence the residue \(T_2\) is the reduction of the original characteristic-zero polynomial, even without materializing that larger polynomial over \(K\). Its residue degree is 1088. Its gcd with the reduction of the exact 324-degree quotient is constant. The reduction of an actual integral \(t\) would be a common root, contradiction. We have not assumed the integrality of any other unknown, nor relied on a reduced gcd of two unsaturated projections.

The quartic is irreducible, so this single exact good place suffices for all its real conjugates: any actual solution in any real embedding would yield a common characteristic-zero factor over \(K\), or an integral root after extending the chosen place to its algebraic field. Combining this with the central, rank-three and shifted exits finishes the \(\beta=0\) complementary forward-echo branch.

## Replay

Python with python-flint verifies the two exact quartic-field cubic resultants, the three earned guard divisions, the original-reduction comparisons, and the final coprimality. The cold exact replay took 1m45.151s, exit zero. The larger second projection is computed only in the good residue field, after the exact first projection has provided its degree and saturation.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
