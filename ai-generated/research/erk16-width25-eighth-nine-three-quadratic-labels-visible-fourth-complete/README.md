# Three quadratic clocks cannot have both visible forward defects at width 25

**Theorem.** Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the ordinary rooted order conditions through order sixteen. Use rooted grade equal to tree size minus one. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and that the original quadratic reverse seed has exactly three numerical clocks. Write \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) with \(\mathbf c=A\mathbf1\). Then the conjunction
\[
                         \mathbf b\odot\mathbf q\ne0,\qquad
                         \mathbf b\odot F_4=L_3
\]
is impossible. No ordinary weight, primitive component, or physical ordering hypothesis is added. The result does not exclude \(\mathbf b\odot\mathbf q=0\), or a fourth fit invisible outside the seed span.

The [visible triple exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md) leaves six physical quadratic-seed sites, with a nonzero pooled head. The [endpoint restrictions](../erk16-width25-eighth-nine-three-quadratic-labels-visible-pair-endpoints/README.md) and the [both-normalized exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-visible-pair-normalized-endpoints/README.md) leave \(b_t\ne1/72\) and no zero ordinary weight except possibly at the literal origin. We close this final visible-pair case by counting the clean scalar output sites and using genuine primitive tests at their two physical ends.

## 1. Earn an actual polynomial on the head support

Use \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), \(N=A^{\mathsf T}\), with literal origin \(o\) and terminal \(t\). As in the visible fit, the actual quadratic seed \(\mathbf d\) and normalized head \(\mathbf h\) have disjoint supports. Both literal endpoints are outside them. We have
\[
 \mathbf b\odot\mathbf q=\gamma\mathbf d,\quad \gamma\ne0,\qquad
 \mathbf b\odot\mathbf u=\mathbf h,\quad\mathbf u\in F_4,\qquad
 \mathbf b\odot W=U+\mathbf h\,\mathbb R[X]_{\le4}(\mathbf c),                 \tag{1}
\]
where \(U=\operatorname{span}(\mathbf d,Y\mathbf d,Y^2\mathbf d)\) and \(W=F_7+CF_7\), of rank eight by the endpoint proof. The ordinary \(b\)-pool over the physical seed sites at each label is zero. There are at least thirteen distinct nonzero head pools, and every head site is individually live.

The actual pure endpoint vector \(\mathbf e_t-b_t(\mathbf c\odot L'(\mathbf c))\in F_8\) has terminal value \(1-72b_t\ne0\), where \(L\) is the shifted Legendre polynomial of degree eight. Every column in \(W\) vanishes at the terminal, so by dimension \(W=\ker(\operatorname{ev}_t|F_8)\). Since \(b_t\ne0,\ h_t=0\), we have \(u_t=0\). It follows that \(\mathbf u^{\odot2}\in W\). Multiplying by \(\mathbf b\), its row is supported only on the head and therefore has no \(U\) part in (1). This gives
\[
                         u_i=R(c_i)\quad (h_i\ne0),\qquad \deg R\le4,          \tag{2}
\]
by \(\mathbf h\odot\mathbf u=\mathbf h\odot R(\mathbf c)\) with every indicated \(h_i\ne0\). The polynomial \(R\) is nonzero.

Call a live site outside both seed and head supports *clean*. The original scalar quadrature gives
\[
                  \int_0^1 R(X)f(X)\,dX
                        =\sum_{\text{clean }i} b_iR(c_i) f(c_i)
                           \qquad(\deg f\le11).                              \tag{3}
\]
Indeed the ordinary scalar precision applies as \(\deg R\le4\); the physical seed contributions cancel by clock, and at the head the contribution is the \(\mathbf h\)-moment, zero through degree eleven. This is a true scalar consequence of the original order, with no imposed weights on the other coordinates.

## 2. Four proper clean labels are the only remaining count

Let \(r=\deg R\). Count the distinct numerical proper clean values \(a\notin\{0,1\}\) at which a clean site has \(R(a)\ne0\), and let \(k\) be their number and \(T\) their monic vanishing polynomial. There are at most four: six physical seed sites, at least thirteen head sites, and the two literal endpoints are disjoint and distinct from such clean sites. In (3) use
\[
                   f(X)=X(1-X)R(X)T(X)^2 .
\]
If \(r+2k\le9\), it is paid and its quadrature sum is zero, but its integral against \(R(X)\,dX\) is strictly positive. Thus \(r+2k\ge10\). The only cases are \((r,k)=(4,3)\) and \(k=4,\ r=2,3,4\).

Let \(a\) be the clock of the last physical clean site with \((1-c_i)b_iR(c_i)\ne0\). It exists because proper clean labels have been earned. In the genuine reverse input \(\mathbf b\odot Y R(\mathbf c)-Y\mathbf h\), subtract its seed part in \(U\), which is possible by the ordinary-to-seed signed ratio on each original seed fibre. The resulting input is exactly the clean contribution and has no nonzero entries after the receiver. Its \(N\)-read is zero by strictness. The transpose of the seed correction belongs to \(L_4\), and \(N(Y\mathbf h)\in L_5\); all these rows vanish on the clean receiver. The reflected [paid reverse primitive](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) for \(Y R(1-Y)\) gives
\[
                             \int_a^1 (1-X)R(X)\,dX=0 .                       \tag{4}
\]
If \(a=0\) because of a late physical clean site at clock zero, the following boundary tests explicitly allow this.

Testing (3) by \(X(1-X)T X^j\) gives orthogonality of \(RT\) for the positive weight \(X(1-X)\), through degree \(9-k\). When \((r,k)=(4,3)\), its degree is seven and the moment window is through degree six. Thus \(RT\) is a nonzero multiple of the unique degree-seven shifted Jacobi polynomial, the derivative \(L'_8\) of the shifted Legendre polynomial of degree eight. When \((r,k)=(2,4)\) the analogous degree-six polynomial is \(L'_7\). After reflection, (4) is an integral of \(X\) times a four-root factor of the degree-seven interior grid or a two-root factor of the degree-six interior grid, to a complementary root or \(1\). The bundle verifies exactly 140 and 75 such cases, all nonzero. The good-place transfer at \(103\) uses the degree-four and degree-six splitting fields respectively, simple roots and nonzero endpoint values, and only paid primitive denominators. Thus neither boundary case is possible.

## 3. The saturated four proper sites earn the complete scalar obstruction

Suppose \(k=4,\ r\in\{3,4\}\). The count of physical roles is now \(6+13+2+4=25\). There are exactly four proper clean physical sites, one per numerical label, with nonzero \(R\), and no clean physical sites at clock zero or one other than the literal endpoints (the origin may be silent). Let \(u,z\) be the clocks at the first and last of these four proper clean sites in physical order.

For \(j=1,2\), the actual column \(C^j(R(\mathbf c)-\mathbf u)\) is zero on the head and at the literal origin. Clear the three seed fibres by subtracting their actual indicator columns in \(F_4\), obtained from \(\mathbf q\) by degree-two Lagrange clock marks and nonzero scalar normalization. They are literal indicators here: all nonorigin weights are live, and \(\mathbf q_o=0\) even if the origin is silent. The masked input now vanishes at all physical predecessors of the first proper clean receiver. Its \(A\)-advance is zero at that receiver by strictness. The subtracted pure terms are at most grade six, whose actual advances are at most grade seven. Such columns vanish at the clean receiver by \(\mathbf b\odot F_7\subseteq L_6\) and its live weight. The [paid forward primitive](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) for \(X^jR(X)\) has degree at most six and defect in \(F_7\), so similarly vanishes there. Thus
\[
                       \int_0^u X R(X)\,dX=\int_0^u X^2R(X)\,dX=0 .
\]
At the last proper clean receiver, repeat the earned reverse read for \(j=1,2\) using \(Y^j\mathbf b\odot R(\mathbf c)-Y^j\mathbf h\) with its seed part removed. The terminal clock one contributes zero, and the transpose of the genuine corrections and the scalar primitive defect are in \(L_6\) or earlier. This gives
\[
                       \int_z^1 (1-X)R(X)\,dX
                         =\int_z^1 (1-X)^2R(X)\,dX=0 .
\]
The four proper numerical labels are distinct and different from zero and one. The exact global equations already obtained are
\[
                       \int_0^1 X(1-X)R(X)T(X)X^j\,dX=0,\qquad 0\le j\le5 .
\]
Consequently the [complete characteristic-zero four-label scalar obstruction](../erk16-weak-five-quartic-split-projective/README.md) applies exactly with \(Q=R,\ Z=T\) and the two actual outer paired stops. It permits degrees at most four and needs neither an inner stop nor numerical ordering of the four clocks. This eliminates the last case.

The written proof uses exact arithmetic replays without any new unconditional width-25 exclusion or end-to-end Lean claim.
