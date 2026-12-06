# Full-eleven M3-double: the rank-two literal core is impossible

**Scoped theorem.** In the original real ordinary lower triangular width-twenty order-fourteen rank tuple
\[
              (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,18,20)
\]
with zero maximal reverse invariant core, consider the last \(C(2)\) live-pool case with two literal joint-zero mask axes \(K\), two nonterminal ordinary-weighted cleans, and maximal forward clock-invariant part \(U=K\) of \(F_6\). All three remaining profiles (constant, regular quadratic denominator, and proper opposite-pool pair) are impossible. Together with the [rank-three pure-indicator](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-pure-indicator-complete/README.md) and [missing-local-direction](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-missing-local-complete/README.md) results, this excludes the last two-mask allocations in the specified core-free rank tuple. The prior non-\(C(2)\), zero-pool, invariant-rank-four, and three/four-mask exclusions complete that rank tuple. No other rank tuple or unrestricted width-twenty floor is claimed.

## 1. True grade-five compensation and the physical prefix at the proper clean

Use §2 of the [remaining profile reduction](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-profile-reduction/README.md). The actual forward bands are
\[
 F_4=K,\qquad F_5=K+z\mathcal P_1,\quad
 F_6=K+h\mathcal P_3,\quad F_7=K+h\mathcal P_4 .
\]
The original proper weighted clean is at a fixed Lobatto root \(r\); the other nonterminal clean is the literal first origin. The terminal has \(c_s=1,b_s\ne0,Ae_s=0\). Put \(D=L_7'/56,\ P=D/(x-r)\), so \(P\) has degree five with simple proper roots, and \(P(0),P(r),P(1)\ne0\). The original \(h,z\) vanish at the cleans, terminal and cleared masks. The actual \(z,Cz\) and \(w=R(C)z\) are genuine \(F_5\) vectors, where \(R\) is either 1 or \(x-\rho\). On all physical dirty rows we have
\[
                         z=R(C)h,\qquad w=R(C)^2h=P(\mathbf c).
\tag{1}
\]
There are three alternatives:
* \(R=1\): fifteen singleton dirty labels.
* \(R=x-\rho\), \(P(\rho)\ne0\): fifteen singleton dirty labels, none at the pole \(\rho\).
* \(R=x-\rho\), \(P(\rho)=0\): fourteen dirty labels, with one pair at the proper fixed root \(\rho\ne r,0\) and thirteen other singleton dirty labels. The pair's two \(q\)-entries are opposite, both nonzero, while their actual \(h\)-values are unequal. Both actual \(z\)-values there are zero.

In the last case \(Z=P/R\) is a true polynomial of degree four with simple proper roots and \(Z(0),Z(r),Z(\rho)\ne0\). On the thirteen normal dirties away from the pair \(z=Z(\mathbf c)\), \(h=Z(\mathbf c)/R(\mathbf c)\). No division by the actual pole is made. The annihilator used in the original chart remains \(q\perp B_{11}=E_{10}+CE_{10}\), not \(q\perp E_{11}\).

Let \(T\) be the principal array retaining the two actual nonterminal cleans and every dirty row, deleting just the literal masks and terminal. The masks lie in \(F_4\), so all scalar/marked inputs below can be lifted with those entries cleared in their genuine grade, and the omitted correction for a marked intermediate input lies in its corresponding true advance. Write \(Jf(x)=\int_0^x f(t)\,dt\). Precisely, for \(f\in\mathcal P_5,L\in\mathcal P_1\) and \(p\in\mathcal P_6,Q\in\mathcal P_3\),
\[
 \begin{split}
 T(f+zL)-Jf&\in h\mathcal P_3,\\
 T(p+hQ)-Jp&\in h\mathcal P_4 .
 \end{split}
\tag{2}
\]
The clock multiplication of \(zL=hRL\) is genuine in \(F_6\), and the first primitive correction \(h\mathcal P_3\) is genuine in \(F_6\). Thus (2), the clock advance and \(xJf-J(xf)=J^2f\) give
\[
                     (CT-TC-T^2)(f+zL)\in h\mathcal P_4 .
\tag{3}
\]
These are actual numerical array laws, not a smaller RK tableau assertion. They give exact scalar primitive reads through degree six at both cleans, where all pure heads vanish.

The actual proper-clean axis has scalar profile \(H_r=xP/(rP(r))\) in \(E_6+\mathbb R e_s\). Its actual \(A\)-column has dirty profile \(JH_r+hQ_4\) with \(Q_4\in\mathcal P_4\), and its own diagonal is the nonzero \(\delta_r=JH_r(r)\). Use the [fixed diagonal guard](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md) and [ordered distinct proper-root primitive guard](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md). Every dirty predecessor of the proper clean is head-live: otherwise (1) forces its clock to be another proper root of \(P\), and the zero earlier column entry would contradict the nonzero \(JH_r\) there.

In the opposite-pool case the clean strictly splits the pair. Here is the precise local cardinal argument. The local pair indicator \(\eta=e_i+e_j\) is annihilated by the genuine \(M_7^0=q\mathcal P_5\), since \(q_i+q_j=0\), and so belongs to \(E_6+\mathbb R e_s\). Its scalar part is nonzero: otherwise its terminal-zero value would put \(\eta\) in \(F_6\), as an invariant direction outside \(K=U\). The genuine \((1-x)\)-weighted scalar Gram reproduces its scalar polynomial against evaluation at \(\rho\), since its actual support is at that clock. Explicitly if the scalar part is \(H\), then for \(\deg p\le6\),
\[
                  \int_0^1 (1-x)H(x)p(x)\,dx
                      =(b_i+b_j)(1-\rho)p(\rho).
\]
The pure \(F_6\) and terminal contributions disappear by the genuine grade-thirteen pairing. In particular \(H\ne0\) requires nonzero ordinary aggregate. The reproducing line is proportional to \(xD/(x-\rho)\), since its weighted pairing with all \(p=(x-\rho)Q,\ \deg Q\le5\) is zero by the ordinary Lobatto derivative orthogonality under \(x(1-x)\,dx\). Therefore \(A\eta\) at the proper clean is a nonzero scalar multiple of \(J[xD/(x-\rho)](r)\), using \(AF_6\subset F_7\), \(Ae_s=0\), and the same ordered proper-root guard with roots exchanged. At least one physical pair member is strictly earlier than the clean. If both were earlier, the two actual zero entries of the proper-clean column and the unequal heads would force \(Q_4(\rho)=0\) and then the forbidden \(JH_r(\rho)=0\). Thus exactly one member is earlier, and the other later. This proves distinctness of all dirty predecessor labels and the live first pole head also in the opposite-pool case.

For \(m\) the number of dirty predecessors of the proper clean, at least three distinct proper dirty labels other than \(r\) precede it. Otherwise \(x(x-r)\) times the square of their at-most-quadratic monic hull is a scalar input of degree at most six, zero on all accessible coordinates with nonzero oriented integral at \(r\), contradicting (2). Numeric zero or \(r\) can occur as distinct dirty labels even with the weighted clean rows at those clocks; these are retained faithfully.

For any \(p\in\mathcal P_5\), use the genuine compensated grade-five input
\[
            v=f(\mathbf c)+\mu w,\quad \mu=p(0)/P(0),\quad f=p-\mu P .
\tag{4}
\]
Its values are \(p\) at every dirty row (including both pole peers), zero at the literal origin and \(f(r)\) at the proper clean. If all strict predecessor values are zero, (3) at the zero-head proper clean equals \(-\delta_r^2 f(r)=0\). Hence \(f(r)=0\). For \(m\le4\) let \(V_m\) be the monic hull of its distinct dirty predecessors. Applying this to \(p=xV_m\) forces \(r\) among them, then \(p=V_m\) forces zero among them. Together with the three other proper labels this requires \(m\ge5\). Thus \(m\le4\) is impossible in every profile.

## 2. Six numerical degrees of freedom in the singleton case, and the independent pole value

For a singleton profile, any numerator polynomial \(p\in\mathcal P_6\) can be realized by a genuine grade-five input \(v=f+zL\), with
\[
                         R f+P L=p,\qquad f(0)=0,\qquad
                         \deg f\le5,\quad \deg L\le1 .
\tag{5}
\]
At dirty rows \(v=p/R\) by (1), and \(R\ne0\) at those actual rows. At the actual cleans its values are zero and \(f(r)\). To pay the existence in (5):
* For \(R=1\), let \(L(0)=p(0)/P(0)\) and the slope of \(L\) equal the degree-six coefficient of \(p\) divided by the leading coefficient of \(P\). Then \(f=p-PL\) has degree at most five and zero origin.
* For \(R=x-\rho\) and \(\rho\ne0\), interpolate \(L(0)=p(0)/P(0)\), \(L(\rho)=p(\rho)/P(\rho)\); the numerator \(p-PL\) is divisible by \(R\) and its quotient \(f\) vanishes at zero.
* For \(R=x,\rho=0\), take \(L(0)=(p/P)(0)\), \(L'(0)=(p/P)'(0)\). The numerator has a double root at zero. Dividing by \(R=x\) gives \(f(0)=0\).

All nonconstant denominators here are paid by the singleton profile's \(P(\rho)\ne0\). In particular if \(\rho=r\) no dirty-clock division there is asserted at the actual clean; \(f\) is already a polynomial by exact division and its value is used.

For the opposite-pool pair, use instead arbitrary \(p\in\mathcal P_5\), affine \(L\) with \(L(0)=p(0)/Z(0)\), and \(f=p-ZL\). This input \(v=f+zL\) has numerical value \(p\) at each normal dirty, zero at the literal clean origin, \(f(r)\) at the proper clean and the independent common value \(p(\rho)-Z(\rho)L(\rho)\) at both physical pole peers. In particular one may choose \(L(\rho)=p(\rho)/Z(\rho)\) to make the pair input zero, or any other value there. The two interpolation nodes zero and \(\rho\) are distinct and both denominators are nonzero. This is done within genuine grade five without any formal pole evaluation of \(h\) or \(z\).

## 3. Exactly five dirty predecessors give an oriented integral contradiction

In the singleton case suppose \(m=5\), with monic predecessor hull \(V_5\). The two numerators \(p=V_5,\ xV_5\) are allowed by (5), and both resulting inputs vanish in the strict proper-clean prefix. By (3) and the nonzero clean diagonal both scalar parts \(f(r)\) are zero. In each of the three denominator placements the corresponding scalar parts must be \(f,xf\), with \(\deg f\le4,\ f(0)=f(r)=0,\ f\ne0\). We verify this explicitly.

For \(R=1\), the affine compensators for the two numerators must respectively be a constant \(a=V_5(0)/P(0)\) and \(b x\), where \(b=1/\operatorname{lc}(P)\). Their scalar parts at \(r\) require \(V_5(r)=aP(r)=bP(r)\). Thus \(a=b\), the leading coefficient cancels in \(f=V_5-aP\), and the other scalar part is \(xf\).

For \(R=x-\rho\), put \(G=V_5/P\) at the nonzero-denominator nodes zero, \(\rho,r\). If \(\rho\ne0,r\), the compensator for \(V_5\) interpolates \(G(0),G(\rho)\); that for \(xV_5\) is \(xG(\rho)\). Requiring both scalar parts vanish at \(r\) gives \(G(r)=G(\rho)\), and the first interpolation forces \(G(0)=G(\rho)\) since \(r\ne\rho\). If \(\rho=0\), the first compensator is \(G(0)+xG'(0)\), the second \(xG(0)\); vanishing at \(r\ne0\) forces \(G'(0)=0\). If \(\rho=r\), the first compensator interpolates \(G(0),G(r)\), the second is \(xG(r)\); their scalar parts vanish at the pole \(r\) precisely when the derivatives of \(G\) and \(xG\) there equal the respective compensator slopes (division by a simple \(R\)). The second equation gives \(G'(r)=0\); the first then gives \(G(0)=G(r)\). Thus in every affine regular case the first compensator is a constant \(a\) and the second \(ax\). The scalar parts are \(f=(V_5-aP)/R,\ xf\), with degree at most four for \(f\). In either singleton case \(f\ne0\): otherwise the first five labels are all roots of \(P\), inconsistent with their live heads and the actual profile (1) with nonzero dirty denominator.

In the opposite-pool pair case for \(m=5\) there are four normal predecessor labels. Let their monic hull be \(V_4\). Take the two polynomial profiles \(p=V_4,\ xV_4\) and set the pole value zero using the independent affine compensation of §2. In each case the actual strict prefix inputs vanish, so the clean pivot forces the scalar part zero at \(r\). With \(G=V_4/Z\), the same interpolation at distinct zero, \(\rho,r\) gives \(G(0)=G(\rho)=G(r)=a\). The scalar parts are \(f=V_4-aZ,\ xf\), with degree at most four for \(f\), vanishing at zero and \(r\) (also at \(\rho\)). Again \(f\ne0\), since otherwise all four normal predecessor heads vanish.

The actual input zeros through the proper clean now give the exact scalar primitive identities
\[
                       Jf(r)=J(xf)(r)=J(x^2f)(r)=0
\]
by (2) on the two compensated inputs and their genuine clock multiples. Write \(f=x(x-r)Q_2\), \(\deg Q_2\le2,\ Q_2\ne0\). Pairing these three integrals with the coefficients of \(Q_2\) gives
\[
                        \int_0^r x(x-r) Q_2(x)^2\,dx=0 .
\]
This contradicts the strict sign of \(x(x-r)\) on the open oriented interval between zero and nonzero \(r\), since \(Q_2\) is a nonzero real polynomial. All \(m=5\) cases are excluded.

## 4. Exactly six dirty predecessors give incompatible endpoint multiplicities

Suppose \(m=6\). In a singleton case take numerator \(p=V_6\), the monic predecessor hull, and (5). In the opposite-pool case take \(p=V_5\), the hull of its five normal predecessors, and set its pole value zero via the affine compensation. Thus in each case \(v=f+zL\) is zero strictly before the proper clean. Its clean pivot also forces \(f(r)=0\) and \(f(0)=0\) holds by construction. In the pole case \(f(\rho)=0\) also holds. The scalar \(f\ne0\): otherwise the singleton \(V_6=PL\) puts the five proper roots of \(P\) among its live predecessors, or the pole case \(V_5=ZL\) does the same with the four normal roots of \(Z\). Both are impossible.

The commutator (3) is zero on the six distinct live predecessor heads by causality, so its quartic multiplier is zero identically. There is a seventh distinct dirty label \(t_7\) later in the tableau. The first numerical nonzero pivot after the clean is exactly that seventh distinct dirty debut: in the pole case, a possible second copy of the pole is still a zero input. At \(t_7\) the hull input is nonzero and the zero commutator forces the diagonal zero. Consequently both \(Tv\) and \(T(Cv)\) vanish through the actual seventh distinct dirty debut, including the clean and any earlier second pole copy.

Let \(H=J^2 f\). The nonzero polynomial \(H\) has triple roots at zero and \(r\), by the two exact clean primitive identities and \(f(0)=f(r)=0\); \(\deg H\le7\). A proposed zero seventh head would have a clock at another proper root of \(P\), not at zero or \(r\) (and if a pole exists, the pole is not a new label). Its two zero primitive reads would force a third double root of \(H\), impossible. Thus the seven distinct dirty heads are all live.

Write \(B=x(x-r)\), \(H=B^3T_1,\ H'=B^2Q_1,\ Q_1=3B'T_1+BT_1'\), with \(\deg T_1\le1\). The actual zero primitive images and (2) give, at these seven distinct labels,
\[
                       H'=-h F_3,\qquad H=-h F_4,\qquad
                   \deg F_3\le3,\quad\deg F_4\le4 .
\]
The second equation uses \(xJf-J(xf)=J^2 f\). By the live heads the polynomial \(BT_1F_3-Q_1F_4\), of degree at most six, vanishes at all seven. At an endpoint label this follows from both \(F_3,F_4\) being zero there, without division by \(B\). It is thus identically zero. At either endpoint the order of \(Q_1\) equals that of \(T_1\), because if \(T_1=(x-e)^k t\) then its leading term in \(Q_1\) has nonzero coefficient \((3+k)B'(e)t(e)\). The identity yields \(F_4=B L_2\), \(\deg L_2\le2\), and \(T_1 F_3=Q_1 L_2\). At every nonendpoint dirty label this gives \(B^2T_1+hL_2=0\) by the zero primitive value of \(H\). At an endpoint dirty label \(e\), \(F_3(e)=0\) by the live head, and the equal orders of \(T_1,Q_1\) in their last identity imply \(L_2(e)=0\). Thus
\[
                         R^2 B^2 T_1+P L_2
\tag{6}
\]
vanishes at all seven distinct labels, also at the actual pole where both \(R=0,P=0\). Its degree is at most seven.

For a singleton profile, (6) equals \(\gamma(x-t_7)V_6\). At zero and \(r\), \(V_6=P L\) by (5) and the scalar endpoint zeros, even when \(R\) vanishes there. Since \(P\ne0\) at either, \(L_2=\gamma(x-t_7)L+\kappa B\) for a constant \(\kappa\). Subtracting the common term in (6), and then dividing the polynomial identity by \(B\), gives
\[
                    R^2 B T_1+\kappa P=\gamma(x-t_7)R f/B .
\tag{7}
\]
Here \(f/B\) is a true polynomial. For \(R=1\), \(\kappa=0\) by degree: \(\deg P=5\), \(\deg BT_1\le3\), the right side has degree at most four. For regular \(R=x-\rho\), evaluation at \(\rho\) gives \(\kappa P(\rho)=0\), including the possible endpoint pole of this algebraic expression since \(f/B\) is polynomial. Thus \(\kappa=0\) there as well. Cancelling the nonzero polynomial \(R\) after undoing the division by \(B\) yields \(R B^2T_1=\gamma(x-t_7)f\).

For the opposite-pool pair, (6) equals \(\gamma(x-t_7)R V_5\). Divide by the nonzero polynomial \(R\), using \(P=R Z\). At the endpoints \(V_5=Z L\), \(Z\ne0\); the same interpolation gives \(L_2=\gamma(x-t_7)L+\kappa B\). After subtraction and division by \(B\) the identity is
\[
                       R B T_1+\kappa Z=\gamma(x-t_7)f/B .
\]
Evaluate at the proper pole \(\rho\ne0,r\): \(f(\rho)=0\) and \(Z(\rho)\ne0\), hence \(\kappa=0\). This again yields \(R B^2T_1=\gamma(x-t_7)f\).

The common left side is nonzero, with order at least \(2+\operatorname{ord}_e T_1\) at both endpoints \(e=0,r\). The right side has the factor \(f=H''\) of order exactly \(1+\operatorname{ord}_e T_1\) at each. Thus the linear polynomial \(x-t_7\) must vanish at both zero and \(r\), impossible. This excludes every \(m=6\) case.

## 5. The last proper-clean chronology: force the sixth and seventh explicit

Now \(m\ge7\); the first seven dirty predecessors have distinct labels and nonzero actual heads. In a singleton profile the numerator hulls \(V_5,V_6\) in (5) give two grade-five inputs vanishing through the first five and first six dirty rows respectively and the literal clean origin. Both commutators (3) vanish on at least five distinct earlier live heads, so the quartic multiplier is zero. Each input first pivots with nonzero value at the sixth or seventh, respectively, proving those diagonals zero. The first input's commutator at the seventh then reduces to
\[
                (t_7-t_6)T_{76}v_6 ,
\]
where indices here refer to the retained dirty chronology and the earlier fifth rows and origin have input and primitive zero. Since both relevant diagonals are zero, \(t_7\ne t_6\) and \(v_6\ne0\), the actual direct sixth-to-seventh tap is also zero. There is no other retained row strictly between these two dirty rows (the proper clean is later).

In the opposite-pool pair profile, suppose the first pole peer is among these first seven. The same two pivot tests are available using the independent pole value from §2. For a normal sixth or seventh pivot, take \(p\) as the hull of its earlier **normal** dirty labels, choose the pole value zero and origin zero. The degree is at most five: for seventh normal at least one of the first six is the pole, and for sixth there are at most five predecessors. The pivot value is nonzero. For a pole pivot choose \(p=0\) and an affine \(L\) with \(L(0)=0,L(\rho)\ne0\), giving a nonzero pole value and zero normal values. These grade-five inputs again have the zero commutator from five earlier live witnesses, force both diagonals zero and then the direct tap zero just as above.

It remains to exclude a first pole peer occurring after the seventh. All first seven dirty rows are then normal, with \(h=Z/R\) and \(z=Z\). The genuine grade-five input \(v=Cz-xZ(\mathbf c)\), with masks cleared, is numerically zero through all seven, including the literal origin. Its scalar polynomial is \(-xZ\); its clock multiple is genuine grade six with scalar polynomial \(-x^2Z\). The two actual zero primitive images in (2) show the polynomials
\[
                     H_1=R J(xZ)+Z F_3,\qquad
                     H_2=R J(x^2Z)+Z F_4,\qquad
                     \deg F_3\le3,\quad\deg F_4\le4
\]
vanish at seven distinct normal labels; their degrees are at most seven and eight. The polynomial \(H_1\ne0\): if zero, \(Z\mid R J(xZ)\); the simple-root property of \(P=RZ\) gives \(\gcd(R,Z)=1\), hence \(Z\mid J(xZ)\). Since the derivative is \(xZ\), this would give four double roots in degree six. Therefore \(H_2=L_*H_1\) for an affine \(L_*\). Modulo \(Z\), cancelling the coprime \(R\) gives \(J(x^2Z)\equiv L_*J(xZ)\pmod Z\). But the exact [fixed complementary-quartic rank obstruction](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-missing-local-complete/README.md#32-the-exceptional-earliest-supporting-value) gives nonzero coefficient minor in rows \(0,1,2\) of the columns \(\operatorname{rem}_Z J(xZ),\operatorname{rem}_Z(xJ(xZ)),\operatorname{rem}_Z J(x^2Z)\) at every ordered proper-root pair \(r,\rho\), with exact all-role products 702 and 956 at the two split primes. This arithmetic concerns precisely the same fixed polynomial \(Z=D/[(x-r)(x-\rho)]\); it does not require the rank-three hypotheses under which it was discovered. Thus no such late first pole is possible.

## 6. The common seven-node rank constraint contradicts the fixed head

In every remaining case the first seven distinct dirty rows precede the proper clean, with sixth and seventh diagonals zero and their direct tap zero. Choose the genuine grade-six principal inputs \(p+hQ,\ p\in x\mathcal P_5,\ Q\in\mathcal P_3\) matching zero at the first five dirty rows. The literal clean origin has input zero. There are ten coefficients and at most five homogeneous constraints, leaving dimension at least five. Projection to the scalar polynomial \(p\) is injective: for \(p=0\) the cubic \(Q\) vanishes at all five distinct live heads, so it is zero. All seven actual primitive outputs vanish by the two explicit diagonals and zero tap. Thus, on these seven distinct dirty labels, \(Jp\) belongs to the quintuple-dimensional \(h\mathcal P_4\) band by (2).

If one of those labels is numeric zero, primitive evaluation at the other six distinct nonzero labels is injective on \(p\in x\mathcal P_5\): the kernel would give a polynomial \(Jp\) of degree at most seven with a double zero at zero and six further distinct roots. So the scalar rank is at least five. But the head at the dirty zero is nonzero, and \(Jp(0)=0\) forces every actual quartic output multiplier to vanish at zero. Its rank is at most four, contradiction.

Otherwise all seven labels \(x_1,\ldots,x_7\) are nonzero and distinct, with \(h_i\ne0\), and primitive evaluation is again injective. Its restriction to our input space has rank at least five; contained in the rank-five \(h\mathcal P_4\) values, it therefore equals that entire band. In particular, for every quartic polynomial \(Q\) there exists a polynomial \(G=Jp\) of degree at most seven with a double root at zero and values \(h_i Q(x_i)\) at all seven nodes.

Let \(V=\prod_{i=1}^7 (x-x_i)\). Ordinary interpolation gives
\[
                   \frac{G(x)}{V(x)}
                     =a+\sum_i\frac{h_i Q(x_i)}{(x-x_i)V'(x_i)}
\]
with a scalar \(a\), since the degree-at-most-six interpolant differs from \(G\) by a multiple of \(V\). At zero, \(V(0)\ne0\), and \(G/V\) has a double root. Differentiation there yields
\[
                     \sum_i\frac{h_i Q(x_i)}{x_i^2 V'(x_i)}=0
                          \qquad(\deg Q\le4).
\tag{8}
\]
The nullspace of the five-row Vandermonde moment map at seven distinct labels has dimension two. The vectors with entries \(1/V'(x_i)\) and \(x_i/V'(x_i)\) belong to it by the elementary Lagrange highest-coefficient identity in degrees at most five, and are independent. Thus (8) gives a genuine affine polynomial \(L_1\) with \(h_i=x_i^2 L_1(x_i)\) at all seven labels. Combining with (1), the scalar polynomial
\[
                           P(x)-x^2R(x)^2 L_1(x)
\]
vanishes at seven distinct points and has degree at most five. This includes a possible actual pole peer: its \(R,P\) factors vanish, so no denominator inversion is used. The polynomial is identically zero, contrary to \(P(0)\ne0\).

This contradiction completes the last literal rank-two core. The forward rank-three and all higher invariant/count cases have already been excluded in the specified reverse-core-free M3-double rank tuple; nothing here classifies other rank tuples or improves the unrestricted real stage-count interval.

## Verification

The shared verifier pins the original two-mask profile reduction, ordered proper-cardinal and diagonal guards, both rank-three completions and the exact complementary-quartic rank endpoint (contained in the missing-local completion). No new arithmetic certificate or native Lean theorem is needed for this mathematical rank and chronology closure; in particular no duplicate modular script has been added.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
