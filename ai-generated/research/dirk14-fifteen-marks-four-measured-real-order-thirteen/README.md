# Fifteen marked sites, four measured sites, and a real twenty-stage DIRK tableau of order thirteen

The [sixteen-mark, three-measured-site obstruction](../dirk14-sixteen-mark-three-measured-causal-obstruction/README.md) makes a fourth unmarked measured site useful: it can carry a primitive that need not vanish when the first six physical coordinates do. We construct an actual real twenty-stage DIRK method on this different support. All the size-seven inputs obey the seven scalar and four marked primitive requirements used in the order-fourteen search. The method has **exactly order thirteen**, not fourteen. It does not change an unrestricted bound.

## A scalar quadrature with four measured sites

Keep the single-defect six-row inlet, with scale \(s=3/4\), available size-seven column \(C^3\mathbf f\), and normalized split \(u=(5-\sqrt5)/10\). The physical support is one hidden stage of weight zero, fifteen **distinct** sites with \(b_i f_i\ne0\), and four unmarked measured sites \(0,s,m,1\). In particular there is both a marked and an unmarked physical row at \(s\).

We seek a monic quintic \(P\), linear denominator \(Q\), and
\[
 M(X)\coloneqq X(X-s)(X-m)(X-1),\qquad T\coloneqq MP,\qquad T\perp P_4[0,1]. \tag{1}
\]
Here \(P_j[0,1]\) denotes the scalar polynomials of degree at most \(j\), with the uniform integral. Require \(P/Q\) to equal the three prescribed nonzero inlet marks at \((1-u)s, us,s\). One can recover this system by linear equations followed by a single univariate root: use \((X-m)P\) monic of degree six and \((X-m)Q\) quadratic with arbitrary leading coefficient. The five orthogonalities and three mark equations make both polynomials affine in that one coefficient. Eliminate it by requiring a common root \(m\), excluding the three already prescribed sites. The chosen simple real zero is \(m=.0632279326197\ldots\); \(P\) has five distinct real zeros \(\zeta\), disjoint from the four measured sites. The code uses sign-changing brackets, counts five disjoint roots of the quintic, and checks the requisite denominators.

Write \(H(z)\coloneqq\int_0^1 [T(x)-T(z)]/(x-z)\,dx\). The nine nodes of \(T\) with weights \(w_z=H(z)/T'(z)\) integrate through degree thirteen by (1). Prescribe ten distinct marked clocks with monic product \(B_{10}\). On the five zeros of \(P\), interpolate a quartic \(D\) by
\[
 D(\zeta)\coloneqq-\frac{Q(\zeta)^3}{w_\zeta P'(\zeta) B_{10}(\zeta)},\qquad
 G\coloneqq B_{10}(P+\kappa D).                                               \tag{2}
\]
The fifteen simple real zeros \(c_i\) of \(G\) carry
\[
 f_i\coloneqq P(c_i)/Q(c_i),\qquad
 b_i\coloneqq\frac{\kappa Q(c_i)^3}{P(c_i)G'(c_i)}.                          \tag{3}
\]
Retain the four actual measured weights \(w_0,w_s,w_m,w_1\). Summing the residues of \(\kappa Q^3 K/(PG)\), with \(\deg K\le13\), gives the five virtual \(P\)-node contributions to scalar quadrature at the fifteen rough sites, by (2). The four remaining measured contributions are unchanged. For the first, second and third powers of \(f\), the marked sums have cardinal numerators \(\kappa Q^2,\kappa PQ,\kappa P^2\). Thus the corresponding zero moments hold through degrees eleven, seven and three, respectively.

## A formula for the primitive independent of the remaining clock choices

Stages seven and eight satisfy the physical [known through-six trace](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md) on the new mark curve. Take \(c_7/s=.12\) and \(c_8/s=.768773991953\ldots\), a bracketed real zero of the actual eighth-stage determinant. The two cubic corrections are nonzero. Stage nine is determined below. The actual through-seven space is then
\[
 V_7=P_6(\mathbf c)+\mathbf f\odot P_3(\mathbf c)+\mathbb R\mathbf h.
\]
Here \(\mathbf h\) is the hidden singleton. The nine physical low-column actions give inclusion, the nonzero cubic correction gives \(C^3\mathbf f\), and a checked size-twelve minor gives equality exactly as in the linked construction.

Let \(B_6\) be the monic product of the six marked clocks among stages 1–9. The three missing inputs of \(V_7\) that vanish on the first nine rows have an especially simple parameter, an arbitrary quadratic \(R\). Interpolate a polynomial \(p\) of degree at most six, with values zero at \(0,s\) and \(B_6(\zeta)R(\zeta)/Q(\zeta)\) at the five zeros of \(P\). Then
\[
 q\coloneqq (B_6R-Qp)/P,\qquad
 E_R\coloneqq p(\mathbf c)+q(C)\mathbf f+a\mathbf h.                         \tag{4}
\]
The quotient is a polynomial of degree at most three, and \(a\) cancels coordinate two. On rough sites \(E_R=B_6R/Q\); at the measured sites it equals \(p\). Thus the first nine coordinates are zero. The three choices \(R=1,X,X^2\) give the entire kernel.

Define \(\chi(z)\coloneqq z H(s)/(s H(z))\) at the nine virtual nodes, and interpolate a quartic \(U_R\) on the five \(P\)-roots by
\[
 U_R(\zeta)\coloneqq
 \frac{Q(\zeta)^2}{B_6(\zeta)}
 \left[(Jp)(\zeta)-\chi(\zeta)(Jp)(s)\right],\qquad
 (Jp)(x)\coloneqq\int_0^x p(t)\,dt .                                       \tag{5}
\]
The necessary primitive is attained with the following physical values. On every rough site take \(W_R=B_6U_R/Q^2\), at each measured site take \(W_R=(Jp)(c)-\chi(c)(Jp)(s)\), and at the hidden coordinate take zero. In particular it vanishes at both \(0,s\), but it need not equal \(Jp\) at the additional measured site.

To verify all eleven moments, test against \(K(c)+fS(c)\) with \(\deg K\le6,\deg S\le3\). On the nine late rough sites, cancellation in (3) leaves the residues of
\[
 \frac{\kappa U_R(QK+PS)}{P(G/B_6)}.
\]
There is no residue at infinity. At each \(P\)-root the negative residue is \(w_\zeta K(\zeta)[(Jp)(\zeta)-\chi(\zeta)(Jp)(s)]\), by (2) and (5). Adding the four true measured values completes the virtual quadrature. The correction disappears because \(w_z\chi(z)=zH(s)/(sT'(z))\) and \(\deg(XK)\le7\) on nine nodes. Therefore the scalar answer is \(\int KJp\), and all four marked answers are zero. This proves exact equality before any numerical tableau replay.

The remaining issue is lower triangularity. At stage ten the output triple must be proportional to the input triple; at eleven it must lie in the span of the first two input triples. At a later rough site, the input triple has direction \((1,x,x^2)\); the output components are the three quartics (5), up to a common nonzero factor. To solve the two stage-ten equations stably, put \(B_5=B_6/(X-c_9)\) and use the coefficients of \((X-c_9)(X-c_{10})\) as two unknowns. For the two inputs \(R=(X-c_{10})L\), \(L=1,X\), the scalar interpolation uses \(B_5(X)(X-c_9)(X-c_{10})L/Q\). Evaluating the quartic at \(c_{10}\) by the five-point cardinal formula divides by the very same quadratic at each \(\zeta\), up to the nonzero common factor \(-P(c_{10})\). The resulting two equations are symmetric in the two new clocks. In a box of radius \(10^{-145}\) the preconditioned center displacement is \(<6.81\cdot10^{-259}\), the derivative norm is \(<1.37\cdot10^{-137}\), and the center Jacobian determinant exceeds \(8.33\cdot10^{10}\). Its real solution yields \(c_9=.250399425861\ldots, c_{10}=.406998568047\ldots\). A simple real root of
\[
 U_{X^2}(x)-(x+c_{10})U_X(x)+x c_{10}U_1(x)=0
\]
gives \(c_{11}=.455491422201\ldots\). The subsequent third input becomes available at twelve; the indicated literal row minors are invertible. This realizes \(AE_R=W_R\) simultaneously for all three inputs.

## The remaining order-thirteen condition only involves five terminal rough sites

Use the last physical site at 1, measured and unmarked; the additional measured site \(m\) is at stage twelve. Preserve \(A|_{V_7}\) and impose the same five complete rows as in the [previous five-row repair](../dirk14-unmarked-terminal-seven-scalar-four-marked-primitive-lift/README.md):
\[
  d_0=d_1=0,\qquad d_2=\gamma\ell,\qquad d_3,\ell A\in\operatorname{span}(\ell,\ell(I-C)).
\]
Here \(d_i=\mathbf b^\top(I-C)^iA-\mathbf b^\top(I-C)^{i+1}/(i+1)\) and \(\ell=\mathbf b^\top\operatorname{diag}(\mathbf f)\). The only compatibility needed for these five rows is the familiar last-three-rough-site cubic: at stages 17–19 interpolate \(f\) by a cubic \(D_3(y)\) with zero constant in \(y=1-c\); require \((JD_3)(y_i)/f_i\) affine in the three \(y_i\). The physical lower-triangular lift is also checked directly.

For order thirteen it remains to set \(d_4,\ell(I-C)A\) to zero on \(V_8\). All entries of those two identities on \(V_7\) are already paid by the eleven moments above and the known old low actions. At size eight the known \(P_7+fP_4+\mathbb R h\) and two of the \(W_R\) span sixteen dimensions, checked on physical coordinates 1–15 and 20. Conversely all four \(\ell C^j\), \(0\le j\le3\), annihilate \(V_8\) by the eleven moments and the elementary products. Thus \(V_8\) is exactly their common kernel. In particular \(e_{20}\in V_8\); the terminal diagonal and all target entries on that coordinate are zero. There are fifteen effective nonterminal inputs.

Let \(H_5\) be the monic polynomial of the five final rough clocks \(c_{15},\ldots,c_{19}\), and \(H_{10}=G/H_5\). A nonzero input \(E\) in \(V_8\) with its first fourteen and terminal coordinates zero has values \(H_{10}(c)/Q(c)^2\) at those five stages. Indeed all four marked moments on these values vanish by the top-coefficient identity for five nodes, so the vector belongs to \(V_8\). The invertible physical minor proves this leaves just one direction after ignoring \(e_{20}\).

On \(AE\), the seven target moments have rows \(1,c,\ldots,c^4,f,fc\); the scalar target for \(K\in P_4\) is \(\int K Jp_E\), and the two marked targets are zero. On the last six physical sites the unique relation among the rows is given by a nonzero \(K\in P_4\) with \(K(1)=0\), for which \(K(c)/f(c)\) is affine on the five rough sites. To evaluate the scalar target in this relation set \(I_K(x)\coloneqq\int_x^1K(t)\,dt\). The size-eight scalar moments already established give \(\int K Jp_E=\int I_K p_E=\mathbf b^\top I_K(C)E\). Substitution of (3) shows the necessary and sufficient remaining condition is
\[
                  \sum_{H_5(c)=0}\frac{I_K(c)}{f(c)H_5'(c)}=0.             \tag{6}
\]
In particular it is independent of the first fourteen weights. For sufficiency, the seven moment rows on stages 14–20 are invertible. Solve for the two restricted rows while preserving the five complete rows on fifteen independent inputs over the first fifteen coordinates. Only the correction at row 14, column 15 could violate causality. Equation (6) says the target for \(E\) can already be met using only rows 15–20, so precisely that correction vanishes. All preceding twelve column actions remain unchanged.

## Certify and check the physical tableau

Set \(c_{17}\) to the largest \(P\)-root minus .009. Take stages 18 and 19 as the last two anchors of \(B_{10}\), after the six early marks and the two marks at 10 and 11; fix \(\kappa=-P(c_{17})/D(c_{17})\). Solve the reverse cubic, (6), and two degree-five root equations for the remaining clocks at stages 15,16,18,19. The explicit real box of radius \(10^{-82}\) gives preconditioned center displacement \(<1.62\cdot10^{-110}\), derivative norm \(<2.76\cdot10^{-70}\), and center Jacobian determinant in \((-13.770,-13.768)\). The other two fresh roots are isolated by opposite endpoint signs. All fifteen marked clocks are separated by more than .00809, all individual marked masses have magnitude \(>1.427\cdot10^{-12}\), and fourteen output weights are positive and five negative. These conditions and both contraction arguments refer to actual real zeros.

The scalar/marked moment budgets, fixed low actions, five complete adjoints, two restrictions on \(V_8\), and \(d_5,\ell(I-C)^2 A\) vanishing on \(V_7\) are exactly the hypotheses of the [ordinary order-thirteen product/extension proof](../dirk14-unmarked-terminal-real-twenty-stage-order-thirteen/README.md). That proof applies here without any support-count assumption. All of its required denominators and rank conditions in the present reconstruction are checked afresh. Independently, all 20,299 original rooted-tree scalar defects through thirteen enclose zero with absolute bound \(6.82\cdot10^{-29}\). At size fourteen,
\[
            \mathbf b^\top C^5 A\mathbf c^{\odot7}-1/112\in(3.35591,3.35592)\cdot10^{-9}.
\]
Thus the constructed method does **not** yet have order fourteen. Run `python -B replay.py` with python-flint and the hash-pinned predecessor beside this packet; `tableau15.tableau()` returns the physical clocks, weights, marks, hidden singleton and complete matrix first. The result is mathematical with exact arithmetic and real isolation, not Lean native.
