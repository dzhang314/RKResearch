# Minimal-stage order-four exact storage and a sparse radix-six obstruction

Status: written proof and exact arithmetic replay (PASS). Not native Lean; no ODE solves. This is an extension of the same-support order-three finite-radix result, not another order-four truncation optimization.

**Main results.** For a real four-stage explicit order-four tableau and an integer radix \(B\) divisible by six, the tableau belongs to \(R_B=\mathbb Z[1/B]\) if and only if its three strict subdiagonal entries are units of \(R_B\). In particular, a nominal rational tableau outside \(R_B\) cannot be repaired exactly in the same \(q\)-digit format by \(O(B^{-q})\) changes, even allowing the old support to change. The precise fixed-product lower bound from the preceding packet applies with four factors.

Over the smallest admissible radix, six, there is a much stronger sparse obstruction: if the third row has no origin tap (\(a_{31}=0\)), **there are exactly two** four-stage order-four tableaux over \(R_6\). A bounded-clock, positive-weight rational example with that zero has no exact same-support repair at any precision; if old nonzero entries may be dropped but that zero must remain, its exact minimum absolute coefficient displacement is one. A contrasting degenerate-clock family with a different zero pattern is dense over \(R_6\). Thus admissible arithmetic does not imply same-support density.

## 1. Ring identities for all four-stage explicit order-four tableaux

Write the row sums of the last three stages as \(x,y,z\), the strict subdiagonal entries as \(x,u,v\), and the fourth-row middle entry as \(w=a_{42}\). Let \(b_4=\beta\). The tableau has
\[
 A=\begin{pmatrix}
 0&0&0&0\\
 x&0&0&0\\
 y-u&u&0&0\\
 z-w-v&w&v&0
 \end{pmatrix}.
\]
The chain condition is \(24\beta v u x=1\). Thus over any nonzero commutative ring satisfying the denominator-cleared order-four conditions, all of \(24,\beta,v,u,x\) are units. In particular fractions with denominators dividing \(24\) below are legitimate even in that ring.

Put \(P=ux\) and \(Q=wx+vy\). The two fourth-order mixed conditions and the order-three chain give
\[
 b_3P+\beta Q=1/6,\qquad b_3 yP+\beta z Q=1/8,\qquad
 b_3ux^2+\beta(wx^2+vy^2)=1/12.
\]
Subtract \(x\) times the first from the last, and \(z\) times the first from the middle. Using the unique chain product, these become
\[
 y(y-x)=2P(1-2x), \qquad
                   b_3P(y-z)=(3-4z)/24.                      \tag{1}
\]

The quadrature moments applied to \(T(T-x)\) and \(T(T-x)(T-y)\) give
\[
\begin{split}
 b_3y(y-x)+\beta z(z-x)&=(2-3x)/6,\\
 \beta z(z-x)(z-y)&=(3-4x-4y+6xy)/12.
\end{split}                                                     \tag{2}
\]
Multiply the first of (2) by \(y-z\) and use (1) and the second of (2). The resulting identity is
\[
 (3-4z)(1-2x)-(3-4x-4y+6xy)=2(2-3x)(y-z).
\]
The difference of its two sides is exactly \(2x(z-1)\). Since \(2x\) is a unit,
\[
                              z=1.                              \tag{3}
\]
No separation of the clocks or rank assumption was used.

The second identity of (1), combined with the chain, now says
\[
                         b_3(y-1)=-\beta v.                     \tag{4}
\]
The right side is a unit. Thus \(b_3\) and \(1-y\) are units in *every* such ring tableau; in particular \(y\ne1\) and \(b_3\ne0\) over the reals. Another useful identity, directly from the first of (1), is
\[
             1=(4P-1)(1-2x)-2(y+1-x)(y-1).                      \tag{5}
\]
These identities also cover repeated or zero clocks.

## 2. A real tableau belongs to the radix ring iff its subdiagonal is unit-valued

The chain product gives necessity. Conversely suppose \(x,u,v\) are units in \(R_B\) and \(6\mid B\), with the nominal tableau initially only assumed real. Then \(\beta=1/(24xuv)\) is a unit in \(R_B\). To see that \(y\) is rational, use (2) with \(z=1\): writing \(H=12\beta(1-x)\), it gives
\[
                  (H+6x-4)y=H-3+4x.
\]
If its rational coefficient on \(y\) is nonzero, \(y\) is rational. Otherwise the right side must also vanish, forcing \(x=1/2\); in that case (1) says \(y(y-1/2)=0\), so \(y=0\) or \(1/2\) over the reals. Thus in every case the rational \(y\) satisfies the monic quadratic
\[
                       y^2-xy-2ux(1-2x)=0
\]
over \(R_B\). Hence \(y\in R_B\): if a reduced denominator of \(y\) had a prime outside the radix primes, clearing this equation would leave its monic leading term nonzero modulo that prime, a contradiction. Equivalently, \(R_B\) is an integrally closed localization of \(\mathbb Z\).

By (4), \(b_3(y-1)\) is in the radix ring. The first identity of (2) with \(z=1\), divided by the unit \(2P\), also gives
\[
       b_3(1-2x)=\frac{(2-3x)/6-\beta(1-x)}{2P}\in R_B .
\]
Multiplying (5) by \(b_3\) expresses \(b_3\) as a sum of products of already ring-valued quantities. Hence \(b_3\in R_B\), without dividing by any possibly nonunit clock difference. Now
\[
\begin{split}
 w&=\frac{1/6-b_3P-\beta v y}{\beta x},\\
 b_2&=\frac{1/2-b_3y-\beta}{x},\qquad
 b_1=1-b_2-b_3-\beta .
\end{split}
\]
The denominators here are units, so all these quantities and the remaining row differences \(y-u,1-w-v\) belong to \(R_B\). This proves the claimed equivalence, including all degenerate real clocks. In particular the remaining coefficients cannot be irrational if the strict subdiagonal is radix-unit-valued.

For \(q\)-digit radix-\(B\) coefficients with no exponent clipping, the four mandatory chain factors of an exact four-stage method have fixed product \(1/24\). The fixed-product denominator lemma in the preceding order-three packet gives, in any fixed nearby magnitude box,
\[
 D_{\mathrm{red}}\le C Q_4(B)^q,\qquad
 Q_4(B)=\max_{I\subseteq S}\min\{B_I,(B/B_I)^3\}\le B^{3/4}<B ,
\]
where \(B=\prod_{\ell\in S}\ell^{\omega_\ell}\) and \(B_I=\prod_{\ell\in I}\ell^{\omega_\ell}\). A rational nominal nonunit factor must differ from every such unit by at least \(c Q_4(B)^{-q}\), by its fixed rational denominator. If the nominal exact tableau is rational and outside \(R_B\), one of \(x,u,v\) is such a rational nonunit factor by the theorem just proved. Thus every exact same-stage, same-format repair has distance
\[
                       \Omega(Q_4(B)^{-q})\gg B^{-q}.           \tag{6}
\]
This applies relative to the rounded nominal coefficients as well, because their ordinary conversion error is \(O(B^{-q})\). If no repair exists its distance is infinite. If the nominal is in \(R_B\), all its finitely many coefficients are representable for sufficiently large \(q\), so no repair is needed eventually. For radix six, \(Q_4(6)=3\). More generally (6) holds whenever at least one mandatory factor is a fixed rational nonunit; it is not a universal lower rate for arbitrary irrational nominal factors.

There is also the same precision-sparsity phenomenon as at order three. Once \(x,u\) are chosen, (1) gives at most two values of \(y\). By (4) \(y\ne1\); if \(x\ne1\), the second identity of (2) fixes \(\beta\), the chain fixes \(v\), and the other coefficients are now determined. If \(x=1\), the second identity of (2) forces \(y=1/2\) and (1) forces \(u=1/8\); only \(\beta,v\) in a fixed product can vary. The unit count from the preceding packet therefore bounds the number of exact \(q\)-digit four-stage order-four tableaux in any compact coefficient box with the mandatory factors away from zero by \(O(q^{2(|S|-1)})\). This is only a count bound, not a full-support density classification.

## 3. Complete sparse classification over radix six: \(a_{31}=0\)

Here \(y=u\) is a unit. The monic relation simplifies, by division by this unit, to
\[
              y=x(3-4x),\qquad
              r=4x/3,\qquad y=\tfrac94 r(1-r).                 \tag{7}
\]
Thus \(r,1-r\) are \(2,3\)-units; moreover \(y,1-y\) are both units by (4). The self-contained radix-six unit-equation classification in the preceding order-three packet gives exactly 21 possible \(r\): the signed-ratio orbits of \(1/2,1/3,1/4,1/9\) under \(r\leftrightarrow1-r\), \(r\leftrightarrow1/r\), and their compositions. Its proof clears denominators to the primitive smooth triples \((1,1,2),(1,2,3),(1,3,4),(1,8,9)\).

Substitute the 21 values in (7). The distinct resulting \(y\) values are
\[
 -162,\ -27,\ -27/2,\ -9/2,\ -27/16,\ -1,\ -81/256,\
 2/9,\ 27/64,\ 1/2,\ 9/16.
\]
Only \(-1,1/2\) have both \(y\) and \(1-y\) as units. Thus the only remaining \(x\) candidates are \(1, -1/4\) for \(y=-1\), and \(1/4,1/2\) for \(y=1/2\). If \(x=1\), the second identity of (2) with \(z=1\) would force \(y=1/2\), a contradiction. For every other candidate that identity fixes
\[
 \beta=\frac{3-4x-4y+6xy}{12(1-x)(1-y)}.                         \tag{8}
\]
At \(x=-1/4\) it is \(19/60\), not a unit of \(R_6\). At \(x=1/4\) and \(x=1/2\) it is \(1/6\). The other coefficients are uniquely determined by the chain, (4), and the formulas in §2. Both resulting tableaux satisfy all eight order equations and belong to \(R_6\):
\[
\begin{array}{c|rrrr|rrrr}
& a_{21}& a_{32}&a_{42}&a_{43}&b_1&b_2&b_3&b_4\\ \hline
\text{classical}&1/2&1/2&0&1&1/6&1/3&1/3&1/6\\
\text{other}&1/4&1/2&-2&2&1/6&0&2/3&1/6 .
\end{array}
\]
In both \(a_{31}=0\), and \(a_{41}=0,1\), respectively. This exhausts all real-sign radix-six tableaux with that zero, without a generic-clock exclusion. In particular the only all-nonnegative one is classical.

### An exact positive-distance witness

Set \(x=1/3\) in (7), so \(y=u=5/9\), and take
\[
 A=\begin{pmatrix}
 0&0&0&0\\
 1/3&0&0&0\\
 0&5/9&0&0\\
 14/25&-1&36/25&0
 \end{pmatrix},
 \qquad
 b=(3/20,\,3/16,\,81/160,\,5/32)^T .                            \tag{9}
\]
All output weights are positive and the clocks are \(0,1/3,5/9,1\). This tableau has exact order four, and its only zero strict entry is \(a_{31}\). Neither classified radix-six tableau has the same exact nonzero support: classical drops two fourth-row taps, and the other drops \(b_2\). Therefore an exact same-support radix-six repair is **impossible at every precision**, even without any bound on the adjustment.

If the condition instead only forbids activating the zero \(a_{31}\), allowing old nonzeros to become zero, the absolute maximum-coefficient displacement from (9) to either classified tableau is exactly one: the middle fourth-row tap changes from \(-1\) to \(0\) or \(-2\), and every other difference is smaller. Classical fits even one significant base-six digit, and the other fits two. Hence the exact zero-preserving finite-format nominal absolute minimum is one for every \(q\ge1\). In real arithmetic the original is of course an \(O(B^{-q})\) repair of its rounded coefficients; the separation is genuinely arithmetic.

## 4. A contrasting dense repeated-clock family

The fixed-support obstruction does not extend to all sparse four-stage families. If \(x=y=1/2\), equations (2)–(4) give \(z=1,\beta=b_1=1/6\), and the remaining coefficients are
\[
 \begin{split}
 &u\ne0,\quad v=1/(2u),\quad a_{31}=1/2-u,\quad
 a_{41}=0,\quad w=1-v,\\
 & b_3=v/3,\qquad b_2=2/3-v/3 .
 \end{split}                                                     \tag{10}
\]
Conversely these satisfy all eight order equations for every nonzero real \(u\). In \(R_B\) with \(6\mid B\) the necessary and sufficient condition for this chart is that \(u\) be a unit. The units are dense in both real half-lines, since the positive subgroup generated by \(2,3\) has irrational logarithm ratio. Thus every real method in this chart has arbitrarily close \(R_B\) methods in the *same* chart and with exactly the same zero support: the only extra zero values occur at \(u=1/2\) or \(1/4\), already units, and all other signs are locally fixed. Since each ring approximation has finitely many radix digits, the minimum same-format error tends to zero.

Within this repeated-clock chart, both stored entries \(u,v\) have fixed product \(1/2\). For a rational nonunit \(u\), the sharper two-factor lower bound \(\Omega(Q_2(B)^{-q})\) applies there (radix six: \(\Omega(2^{-q})\)); it is not a bound on repairs allowed to leave that chart. The general four-factor bound (6) still applies to arbitrary four-stage repairs. For example \(u=2/5\) and \(v=5/4\) give a bounded-clock positive-weight rational method with \(a_{41}=0\), all other strict entries and outputs nonzero, dense but nontrivial to store exactly in radix six. This contrasts with (9). No sharp convergence rate for a specific dense rational target or density theorem for the entire full-support order-four variety is asserted.

These results distinguish algebraic storage feasibility, fixed-format exact backward displacement, and actual numerical ODE accuracy. They do not by themselves rank cancellation, execution roundoff, or truncation of approximate stored tableaux.

## Exact replay

Materialize this addendum as `same-support-order4-radix/` beside the preceding order-three packet, under rounded-A output repair. The wrapper pins and reuses the preceding order-three verifier's rational arithmetic and 21-element unit-list helpers, without repeating its tests. Run `sha256sum -c INPUTS.sha256 && node verify.js > actual.json && cmp actual.json expected.json`. The supplement checks the two integer-polynomial identities used for (3) and (5), all 21 sparse candidates, both surviving tableaux, the nominal witness's exact distance and support, and the degenerate clock guards. It evaluates all eight paid equations on 461 rational tableaux (including 242 repeated-midpoint unit examples), makes 3,227 exact radix-membership comparisons in seven admissible radices, and checks all order conditions and mandatory unit identities in 2,523 compatible residue-ring reductions, including composite moduli. No floating arithmetic or numerical ODE solve is used. The exact classification and lower bounds are established by the proofs, not by this finite replay.
