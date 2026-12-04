# Three original reverse stops leave only two all-distinct sixteen-seed charts

Take an original real strictly explicit width-26 order-16 tableau with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=7\), and seed-supported \(P=E_8^\perp\) on sixteen physical quadratic seed sites with at least fifteen numerical labels. Use the [quadratic residue](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md): \(f_5=5,f_6=6\), actual fifth seed trace rank two, and \(h\in\{6,7\}\) physically living offseed stages. The [seven-live rank-two exclusion](../erk16-real-rank-seven-sixteen-seven-live-rank-two-excluded/README.md) already excludes \(h=7,f_7=8\). Here the remaining possibilities narrow to
\[
 \begin{array}{c|c|c}
 f_7 & h & \text{literal origin}\\ \hline
 7 & 6 & \text{silent offseed}\\
 7 & 7 & \text{onseed or living offseed}.
 \end{array}
\]
All living offseed clocks are distinct in either row. Neither row is excluded here, and no unrestricted width bound is claimed.

## 1. The third reflected primitive is paid on an original row

There is a monic \(J\), \(\deg J\le4\), with actual first two pure seed traces \(T_5=J\mathbb R[X]_{\le1}\) and \(T_6=J\mathbb R[X]_{\le2}\), and \(J\mathbb R[X]_{\le3}\subseteq T_7\). The three-band comparison gives the ordinary fit of \(J\) signed polynomial degree at most three in the polynomial/divided bands, or at most two plus the local row in the localized band. In particular the scalar moment formula for \(J\) applies through multipliers of degree eleven. For each of the three scalar inputs
\[
                  (1-X)J,\qquad X(1-X)J,\qquad (1-X)(X-\beta)J
\tag{1}
\]
the ordinary seeded fit lies in the actual \(L_5\): the respective multipliers have degree at most two, within the degree-five or degree-four-plus-local caps. The scalar inputs have degree at most six and vanish at one. Thus their seeded transpose advances and reverse primitive errors belong to \(P=L_6\) and are zero at every original offseed coordinate.

Choose \(\beta\) at the last physically living offseed stage of clock other than one **with \(J(\beta)\ne0\)**. Its actual right tests from the first two inputs are
\[
               \int_\beta^1(1-X)J=0,\qquad
               \int_\beta^1X(1-X)J=0 .
\tag{2}
\]
Units and any later living clock at a zero of \(J\) are masked. Choose \(\gamma\) at the last physically living stage with \(J(\gamma)\ne0\) and clock outside \(\{1,\beta\}\). All later living inputs are either dormant for \(J\), unit, or of clock \(\beta\), so the third input gives
\[
                           \int_\gamma^1(1-X)(X-\beta)J=0 .
\tag{3}
\]
The endpoint Gram on the true four-dimensional \(J\mathbb R[X]_{\le3}\) guarantees at least four effective nonunit clocks with \(J\ne0\), so both original stages exist. The clocks \(\gamma,\beta\) are numerically distinct by selection; they are not declared the numerical last two abscissae.

## 2. Nonsilent origin and five or six numerical clocks

Write \(H\) for the numerical living hull. The endpoint Gram gives at least five distinct living clocks counting the literal terminal; \(H\) has factor \(X-1\). With nonsilent literal origin \(JH(0)=0\), by the actual seed anchor \(J(0)=0\) or the living origin at zero. If \(H\) has degree five, the paid formula through degree eleven gives orthogonality of \(JH\) against all polynomials through degree six. Divide by \(X(X-1)\) and use positivity to force the degree-seven Lobatto interior polynomial. In particular \(J\) is the quartic complement of the five numerical Lobatto nodes. The original first right stop (2) is impossible by the [245 proper and 35 zero checks](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md) for degree four.

If \(H\) has degree six, put \(G=JH/[X(X-1)]\). It is orthogonal to degrees through five for \(X(1-X)\). When the true \(\beta,\gamma\) in (2)–(3) are outside \(\{0,1\}\), reflect \(X=1-T\) and put \(a=1-\beta,\ b=1-\gamma\). The exact reflected inputs give
\[
     \int_0^a T\widetilde J(T)\,dT=0,\quad
     \int_0^a T^2\widetilde J(T)\,dT=0,\quad
     \int_0^b T(T-a)\widetilde J(T)\,dT=0 ,
\]
with \(\widetilde J\) the monic reflected \(J\). Both \(a,b\) are distinct proper hull factors after removing \(0,1\). The reflection of \(G\) has the same weighted orthogonality and includes those factors, counting multiplicities. If \(\deg J\le1\) positivity already contradicts the first two moments. Degree two gives the fixed eight-point Lobatto primitive; degree three gives the two-left one-parameter cubic. Their exact exclusions are the [earlier hull arithmetic](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md#2-reduction-in-rank-qge2), with no forward-stage premise now needed for the actual reflected moments. Degree four gives exactly the [three-port quartic pencil](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quartic/README.md#2-linearize-the-remaining-moment-system). Its exceptional \(b/a=3/4\) and all generic cases are covered by the same rational gcds. No numerical ordering or sign of the first two actual receivers is used.

The excluded endpoint possibilities in that transfer are earned as follows.
* At a literal seed origin \(J(0)=0\), so the last two selected nonunit clocks with \(J\ne0\) outside each other's numerical fibre cannot be zero.
* At a literal living origin, if numerical zero is not repeated among the living stages, it is the literal first stage; there are at least three nonzero effective nonunit clocks, so the last two distinct unmasked clocks are not zero.
* The only remaining repeat needed here is \(h=7\), exactly six numerical clocks, literal living origin repeated at zero. Then the single repeated group is zero, and the unit is the unique literal terminal. At these seven physical offseed living sites the actual rank-three silent kernel of \(F_6\) is their entire three-dimensional silent complement. Use the **forward** three stops instead, at the first two distinct physical nonzero clocks \(a,b\). They are not one, since the true terminal is last and enough proper living clocks occur. The masked inputs are \(XJ,X^2J\) and \(X(X-a)J\), all actually lifted in \(F_6\); silent advances are quiet in \(F_7\). Preceding living inputs at either occurrence of zero, and at all earlier copies of \(a\) when reading \(b\), are masked. Thus the original (unreflected) exact cubic/quartic transfers apply, with the same earned proper distinct inputs.

This excludes nonsilent \(h=6\) for either fifth/seventh flag still present, and every repeated \(h=7\) case. At \(h=7\) the origin is nonsilent because the full silent span lies in \(F_6\). At actual \(h=6,f_7=8\) the origin is nonsilent by the [saturation result](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md), so it is excluded as well.

## 3. Literal silent origin with one repeated numerical clock

We are left to consider \(h=6,f_7=7\) and literal silent origin. Suppose there are five numerical living clocks; thus exactly one numerical group repeats. All four nonunit numerical pools have nonzero ordinary weights, since their endpoint evaluations must pay rank four. Separate the two unit-pool cases.

* **Nonzero unit pool.** The true four-dimensional uniform seventh trace \(J\mathbb R[X]_{\le3}\) is on the five numerically distinct effective sites. Apply the reproducing hyperplane calculation of the [saturated packet](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md#1-at-equality-the-true-trace-is-a-single-polynomial-ideal-segment) to those five pooled weights. Its scalar statement gives the fixed \(K_7\) or moving \(K_8+\eta K_7\) right hull and its monic complementary factor, which is \(J\) by the actual trace. The two genuine right moments (2) occur at the original unmasked row regardless of the physical placement of a duplicate. The fixed right cubic computation and moving quartic two-moment norms from that packet exclude this scalar hull. This transfer uses the right ports only, not the prior distinct-physical-stage definition.
* **Zero unit pool.** The duplicated group must be at unit. On the four nonzero effective nonunit pools the actual weighted trace evaluations fill four dimensions. Testing the eighth shifted Legendre polynomial against every evaluation proves that all four numerical clocks are Gaussian roots. The full eight-node Gaussian rule and degree-seven cardinal probes then force every actual uniform trace to vanish on the other four Gaussian nodes. By dimension it is exactly those four omitted nodes' hull times the polynomials of degree at most three. This monic hull is \(J\), since the trace already equals \(J\mathbb R[X]_{\le3}\). Its true right stop (2), at the last effective nonunit original stage, is impossible by the new fixed Gaussian calculation. It checks each of \(\binom84\cdot4=280\) choices in the finite splitting field at 4001; the product is 1549. The degree-eight Legendre polynomial has unit leading coefficient and eight distinct roots avoiding zero and one in this reduction, and all integral denominators are units. Thus a characteristic-zero vanishing would give a tested modular zero.

The two remaining rows in the stated census both have distinct living clocks.
