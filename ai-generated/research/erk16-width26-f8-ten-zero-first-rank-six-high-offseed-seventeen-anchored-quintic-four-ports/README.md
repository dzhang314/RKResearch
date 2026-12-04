# Four physical ports exclude an anchored quintic hull

The following is one exact obstruction in the original real width-26, order-sixteen, high-label seventeen-seed offseed-extra chart. It applies to the surviving ahead-clock or genuinely nonuniform quintic with five distinct individually living offseed clocks (all other offseed sites silent, and their axes in the actual \(F_5\) kernel). Assume the monic quintic \(J\) has \(J(0)=0\). Write \(H\) for the hull of the five original live offseed clocks, including the unique unit terminal. In the cases here
\[
                      G=JH/[X(X-1)]
\]
is monic of degree eight and orthogonal through degree five for weight \(X(1-X)\). The actual grade-five lift \(\mathbf w\) realizes \(J\) on seed. There are genuine grade-six \(J\) and \(XJ\) realizations \(\mathbf w,C\mathbf w\), and the true ordinary second mark \(C^2\mathbf w\) is in \(F_7\).

Let \(a\) be the clock of the first physical nonzero living offseed stage outside the single visible clock \(\xi\), if present, and let \(b\) be the clock of the last physical living nonunit offseed stage. Assume:
- The row at \(a\) is actually \(F_7\)-quiet and there is no earlier live offseed \(\xi\)-input with nonzero effective profile \(J(\xi)-w_\xi\). In particular, this holds when all earlier live offseed clocks are zero with the same effective profile zero, or when the single offseed visibility starts after \(a\) and all earlier other live clocks are zero.
- The row at \(b\) is actually quiet for the terminal-zero part \(T_7\) of \(E_7^\perp\). For example, in the visible nonunit independent forms of the ahead-clock or genuinely nonuniform branch, \(T_7\) has only offseed support at \(\xi\); \(b\ne\xi\) suffices.

These are conditional physical hypotheses. This proof does not assume quietness at an earlier nonliteral zero with \(w_\xi\ne0\), or at the visible row itself. The five distinct live clocks and the unique terminal guarantee that \(a,b\) are distinct actual nonunit clock values in the stated hypotheses, with \(a\ne0\); \(b=0\) is allowed.

## 1. The two original left and two original right primitives

At the physical row \(a\), \(A\mathbf w\), \(A(C\mathbf w)\), and advances of the true silent axes are in the quiet \(F_7\). The polynomial inputs \(J,XJ\) of degrees at most six have their true scalar discrepancies in the same \(F_7\). Subtract their actual pure realizations to remove seed inputs. The remaining earlier live offseed profiles are zero: other earlier live clocks are zero and \(J(0)=0\), and any earlier visible input is covered by the effective-profile assumption. The silent axes can be subtracted without changing the read at \(a\). Hence \(\int_0^a J=\int_0^a XJ=0\).

For the actual later row \(b\), put \(\mathbf h'=\mathbf b\odot\mathbf w\) and \(\mathbf V=\mathbf b\odot(J(\mathbf c)-\mathbf w)\). The latter is zero on seed and on individually silent stages. For \(j=0,1\) the true \(N(I-C)C^j\mathbf h'\in T_7\): before the transpose advance its two terms are actual ordinary fits in \(P\), since their \(w\)-marks have grades through seven, and the strict reverse advance gives terminal zero. Thus these terms have no read at \(b\). The scalar reflected discrepancy of \(X^j(1-X)J\) is of ordinary degree at most seven and lies in \(T_7\) as well; the true actual terminal has clock one. All later living offseed inputs of \((I-C)C^j\mathbf V\) are zero at unit. Therefore
\[
                  \int_b^1 X^j(1-X)J(X)\,dX=0
                               \qquad(j=0,1).
\]

## 2. Exact quartic pencil after removing the anchor

Put \(Q_4=J/X\). The two left moments, with \(X=aT\), say that the monic normalized quartic \(Q_4(aT)/a^4\) lies in the two-parameter family
\[
                 T^4+uT^3+vT^2
                   -\left(\tfrac65u+\tfrac65v+\tfrac87\right)T
                   +\tfrac25u+\tfrac3{10}v+\tfrac37 .
\]
This follows by solving the two linear coefficients against \(T,T^2\) on \([0,1]\). The right moments are those of \(X^{j+1}(1-X)Q_4\). Normalize each right integral by the nonzero \((b-1)^2\), leaving a \(2\times2\) affine system in \(u,v\) with rational polynomial entries in \(a,b\). Write \(D\) for its determinant and \(U,V\) for its two Cramer numerators.

The hull factors in original positions as \(G=Q_4(X)(X-a)(X-b)S_2(X)\) with \(S_2\) monic quadratic: the canceled zero comes from \(J\), so the two factors from \(H\) remain, even with \(b=0\). If \(D\ne0\), form the true \(6\times3\) weight-\(X(1-X)\) moment matrix of the six tests on \(D Q_4(X)(X-a)(X-b) S_2\). All its maximal minors vanish. We remove only factors \(a,b-1\) and the actual nonzero normalized determinant \(D_0\); all twenty reduced minors have bidegree \((21,27)\).

If \(D=0\), consistency requires \(U=V=0\). Removing only powers of \(a,b-1\) from these three polynomials, projecting the latter two against \(D_0\) in \(b\) gives degree \(33,39\) in \(a\) and exact gcd associated to \((a-1)^4R_{23}(a)\). The replay derives its irreducible degree-\(23\) factor over \(\mathbb Q\).

For the nonzero pivot, the faster exact replay computes just one full rational degree-\(927\) resultant, using the first against the second minor in lexicographic row order, and divides its exact factor \((a-1)^{36}R_{23}(a)^9\). At an actual root not among these fibers this division is legitimate. The degree-\(684\) quotient retains its degree at prime \(10{,}000{,}000{,}141\), and it has gcd one with the other three projected residues (first minor against third, fourth, fifth). Every minor retains its full degree in the b-resultant variable, so reduction commutes with the formal Sylvester matrices. Consequently there is no admissible common characteristic-zero root outside the fibers. The leading-unit argument is the ordinary Gauss argument: a monic divisor of the cleaned first projection is integral at the selected prime and its degree persists after reduction. Shared finite roots force projected vanishing even at parameters with a specialized degree drop.

Thus \(a=1\) (inadmissible) or \(a\) is a root of \(R_{23}\). In the exact degree-\(23\) field the normalized rank-drop equations have common linear \(b\)-gcd \(b-b_0\). The reduced generic moment minors are exactly verified to be divisible by \((b-b_0)^3\) in that field; their common residue gcd at a simple finite place over the same prime is exactly that cubic, and the first minor keeps degree \(27\). The leading-unit Gauss argument there proves that the only possible \(b\) even in the generic projection is \(b_0\), where \(D=0\). For the actual rank-one pivot, use a genuine nonzero matrix coefficient to solve one parameter, not the degenerate Cramer-scaled matrix. The fifteen maximal minors of this actual \(6\times3\) affine moment matrix then have exact gcd one in the remaining parameter over the degree-\(23\) field. Hence this anchor/port slice is impossible.

No claim follows when the earlier visible profile contaminates the first left port, when the last nonunit \(T_7\) row is not quiet, or for a quintic with no zero factor.
