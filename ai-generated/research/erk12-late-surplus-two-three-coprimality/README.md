# The affine marker is coprime to the fixed polynomial on the entire \((2,3)\) chart

**Theorem.** For every real nineteen-stage order-twelve ERK tableau in the late-surplus, full-spread, one-adjoint-escape chart with head lengths \((2,3)\), its calibrated nonconstant affine marker \(Q\) and the fixed polynomial
\[
 F(X)\coloneqq XD_5(X),\qquad D_5(X)\coloneqq
 (2X-1)(66X^4-132X^3+84X^2-18X+1)                                    \tag{1}
\]
are coprime. No inactivity, clean-placement, singular-fit, nonvanishing-determinant or orientation hypothesis is appended. In particular the coprime-case conclusions in the earlier rooted-tree analyses apply without a sharing proviso on this chart. The **coprime chart itself is not excluded**; this does not give a new unrestricted stage bound.

The [origin theorem](../erk12-late-surplus-two-three-shared-origin-complete/README.md) excludes \(\xi=0\) without any activity assumption. The [anchor theorem](../erk12-late-surplus-two-three-no-active-shared-calibration-anchor/README.md) excludes the two nonzero physical calibration abscissae \(2t,zt\), where \(t=c_3\) and \(z=c_6/t\). Every remaining possible shared root \(\xi\) is one of the five roots of \(D_5\). Write \(r=c_8/t,\ x=c_{10}/t\). By the [seven-label theorem](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md) and [shared-root census](../erk12-late-surplus-two-three-shared-clean-pools/README.md), \(\xi\) has an early clean representative. Its only possible locations now are \(rt,xt,c_{11},c_{12}\). We rule them out without presuming that two coincident **residues** are equal physical clocks.

## 1. Twelve exact number fields exhaust the remaining scales

The original affine calibration, after canceling only the physically nonzero \(2t-\xi,\ zt-\xi,\ z-2\), gives
\[
 S_\xi(z,t)\coloneqq
 \frac{z^2 P_z D_{5,\xi}(2t)-8D_{5,\xi}(zt)}{z-2}=0,\qquad
 P_z\coloneqq3z^2-15z+20,\quad D_{5,\xi}(X)\coloneqq D_5(X)/(X-\xi).
                                                                         \tag{2}
\]
For exact calculation before fixing a root, use the polynomial divided difference \([D_5(X)-D_5(E)]/(X-E)\) with a formal \(E\). The numerator in (2) is exactly divisible by \(z-2\) already in the polynomial ring. Eliminate \(E\) with either \(2E-1\) or \(66E^4-132E^3+84E^2-18E+1\), and remove the integer content to obtain a necessary bivariate \(S\) of bidegree \((3,4)\) or \((12,16)\) in \((z,t)\). This norm may enlarge the candidate set; it cannot omit a conjugate or require choosing an embedding.

Use the [original inlet projection](../erk12-late-surplus-two-three-shared-origin-complete/README.md#1-only-four-scale-fields-need-examination)
\[
 N(z,t)\coloneqq
 \frac{\operatorname{prim}\operatorname{Res}_r(f_r,R_3)}
      {z^{29}(z-2)^{17}} .                                               \tag{3}
\]
Its pure \(z\)-factors \(z-3,3z-5,9z^2-46z+60\) are excluded by the [two earlier real fibre exclusions](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) and the negative discriminant. Eliminate \(z\) between \(S\) and each remaining irreducible mixed factor \(N_i\). The complete characteristic-zero factorizations, given by the degrees of primitive irreducibles in \(t\) with positive leading coefficients, are:

| fixed root | bidegree \((3,5)\) | bidegree \((26,10)\) | bidegree \((81,85)\) |
|---|---|---|---|
| midpoint | \(t^3 H_{16}\) | \(H_{36}H_{84}\) | \(t^{18}H_{113}H_{121}H_{183}\) |
| any quartic root | \(t^{12} H_{64}\) | \(H_{144}H_{336}\) | \(t^{72} H_{452}H_{484}H_{732}\) |

Here \(H_n\) denotes the factor of degree \(n\) in that cell. The displayed products are the positive primitive parts; the replay verifies **exact equality** with each original resultant after restoring its signed, nonzero integer content. The only discarded root is \(t=0\), forbidden for this physical inlet.

**Why the large interpolation is an exact certificate.** For the last cell, bihomogeneity of the Sylvester determinant gives the a priori degree bound
\[
 \deg_t\operatorname{Res}_z(S,N_i)
 \le (\deg_z S)(\deg_t N_i)+(\deg_z N_i)(\deg_t S)
 =12\cdot85+81\cdot16=2316 .                                          \tag{4}
\]
The replay evaluates the **fixed-degree** integer determinant at \(t=0,1,\ldots,2316\). If a specialization lowers just the second \(z\)-degree by \(k\), multiply its ordinary resultant by \(\operatorname{lc}_z(S)^k\); a drop of \(k\) only in the first degree supplies \([(-1)^{81}\operatorname{lc}_z(N_i)]^k\). If both degrees drop, the fixed-degree determinant is zero. Thus all 2,317 values are exactly evaluations of the *same* polynomial. The coefficients of its falling-factorial expansion are \(\Delta^k f(0)/k!\); the replay checks each division exactly, converts this expansion to powers of \(t\), and checks the spare evaluation \(t=2317\). The bound (4), not the spare evaluation, proves uniqueness. The reconstructed polynomial has degree 1,740. No rational content, zero power or leading factor is inferred from finite-field samples. As a second check, a direct multivariate Sylvester-resultant calculation and factorization took 667.4 seconds on the research executor and produced the identical normalized integer coefficient lists for all three nontrivial factors.

For each irreducible \(H_n\) pick the explicit simple residue factor of \(H_n\) in the replay at 109, except for degree 16 at 107. Every reduced \(H_n\) retains full degree. The bivariate \(S\) in \(z\) retains its original degree three or twelve, so \(z\) is integral; its gcd with \(N\) is linear. Recover the normalized marker root \(e\) from the *actual* affine calibration, with \(\xi=te\) and its slope \(\lambda\) a unit at the chosen place. The fixed root and nonanchor conditions are checked there. Thus all lifts of the quartic root over this scale are included; a separate root residue was not prescribed.

The [mandatory surviving component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) \(M_{135}(z,r)\), together with \(f_r,R_3\), forces \(r\) integral. In the six fields from the first two mixed factors the three-way \(r\)-gcd is one. The original \(r\)-degrees are \(3,16,85\) after reduction in degrees 16 and 64: the third leader remains a unit even when the first two drop. In the other four cases they are \(4,18,85\). On the six remaining fields the \(r\)-gcd and the \(x\)-gcd of \(A_2,Z_q\) are linear and a unit leader is retained at each stage. Thus the reconstructed inlet residues in the following argument are forced by the original tableau equations.

## 2. A genuine old reading must be distinguished from continuation across the pole

In normalized units set
\[
 \overline W(Y)\coloneqq
 \frac{-2Y D_5(tY)}{3\lambda(Y-e)},\qquad
 W_r=-JE(r)/D(r),\quad W_x=-JE(x)/D(x),                               \tag{5}
\]
where \(E(Y)=(Y-r)(Y-1)Y(Y-2)(Y-z)\), and \(J,D\) are those of the [original regular scalar fits](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md). The first expression is a **polynomial** by \(D_5(te)=0\); the latter two are the true measured readings. All the denominators are units at the chosen places. Form \(C_*,\tau,\delta,\Psi,K,B_r,B_*\) from that original charge construction, using the true \(M_r=W_r-5B_r(r)\) and \(M_x=W_x-5B_r(x)\). Its true grade-five input is zero through stage 10. On every nonshared clean, its normalized advance is therefore the polynomial
\[
 U(Y)\coloneqq
 \Psi(Y)[\overline W(Y)-5B_r(Y)]-K(Y)^2/2-\delta B_*(Y).               \tag{6}
\]
At a shared clean the same formula instead uses its **actual** \(W\). The highest possible degree of \(U\) is six; the replay checks the units \(M_r,E(x),D(r),D(x)\) before using them.

In fields 113 and 452 the residue \(e=x\); in 121 and 484 it is \(e=r\). This observation alone does not establish equality before reduction. Test the two alternatives:

* **If the indicated clock is actually shared**, use its true \(W_j\) from (5). The four other old normalized cleans are nonshared, so divide (6) by their monic hull. The result is a unit-leading quadratic in \(y=c_{11}/t\), since strictness makes the true advance zero through physical 11. With \(B_4\) the physical hull of the same four nonshared labels and \(B_y=B_4(X)(X-ty)\), use the [corrected anchor moments](../erk12-late-surplus-two-three-no-active-shared-calibration-anchor/README.md#2-compare-the-physical-stage-11-advance-with-the-corrected-moment-line)
\[
 s_j(y)=\kappa m_j(B_y)+\omega_\xi F'(\xi)B_y(\xi)(1-\xi)^j,\qquad
 \kappa=-3\lambda W_j/2-F'(\xi).                                      \tag{7}
\]
The line through the scaled rows of these moments must meet \((1,d,d^2,d^3)\); its determinant in \(y\) has gcd one with the quadratic in every field. The actual \(y\) is integral by the quadratic's unit leader. The *other* old clock has a distinct residue and cannot be the shared one.
* **If neither old clock is actually shared**, then necessarily \(\overline W(r)=W_r,\ \overline W(x)=W_x\) at the actual inlet. These are regular polynomial identities after (5), and still must hold after reduction even if \(e\) becomes equal to an old reading there. At least one fails in each of these four fields. This separate test closes the possible collision on reduction without guessing whether it lifts.

The last two fields, degrees 183 and 732, have \(e\) distinct even in residue from all five old clean labels. Thus their shared site is at 11 or 12. Both reduced old reading equalities in (5) are retained on these fields.

## 3. Exclude both orders of a genuinely new shared clean

Let \(B(X)=X(X-2t)(X-zt)(X-rt)(X-xt)\). Write \(m_j(V)=\int_0^1(1-X)^j V(X)\,dX\) and \(P_\xi(X)=F(X)/(X-\xi)\). For \(2\le j\le5\),
\(m_j(P_\xi)=\omega_\xi F'(\xi)(1-\xi)^j\) by Lobatto quadrature. We obtain two different lines of four moments, each of which must contain the primary moment vector up to scale. In every use below, divide successive entries of a row indexed \(2,3,4,5\) by \(1,3,8,20\) before applying the [three-by-three line/cubic determinant](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md#a-sixth-clean-abscissa-would-force-a-line-to-meet-a-cubic). Its vanishing follows from the [primary Hermite theorem](../erk12-late-surplus-two-three-primary-clock-recovery/README.md); it requires no assumption about the rank of the two rows.

**Stage 11 at the shared root.** Its true advance is zero, so
\(\Psi(e)[W_{11}-5B_r(e)]=K(e)^2/2+\delta B_*(e)\).
Set \(\kappa=-3\lambda W_{11}/2-F'(\xi)\). The product, not an undetermined reading, is fixed:
\[
 \Psi(e)\kappa=
 -\tfrac32\lambda[\,5B_r(e)\Psi(e)+K(e)^2/2+\delta B_*(e)\,]
 -\Psi(e)F'(\xi).                                                      \tag{8}
\]
With the other new clean unknown, use (7) with \(B\) in place of \(B_y\), and multiply every entry by \(\Psi(e)\). Equation (8) makes the two moment rows known without division by \(\Psi(e)\) or any assumption that \(W_{11}\) is integral. If \(\Psi(e)=0\) at the actual inlet the scaled determinant would be zero as well. The necessary determinant is **nonzero** at both places, excluding stage 11.

**Stage 12 at the shared root.** Stage 11 is a new nonshared \(ty\). The polynomial \(U\) vanishes at the five old normalized labels and at \(y\). After division by the monic hull of all five old labels its degree is at most one, and at both chosen places it is exactly one with unit leader. Thus \(y\) is integral and its residue fixed; the possible identically-zero advance is excluded by the same calculation. Six nonshared physical clean values are now known, including \(ty\). Let \(B_6(X)=B(X)(X-ty)\). The degree-at-most-six primary polynomial agrees with \(P_\xi\) at all six, so it belongs to the two-dimensional span of \(P_\xi,B_6\) irrespective of the **unknown** true reading at stage 12. The two corresponding scaled moment rows give a second necessary determinant. It too is nonzero at both places.

For example, at the degree-732 place over 109 the genuine values are \((t,z,r,x,e)=(24,84,59,53,97)\). The stage-12 alternative forces the nonshared \(y=7\); the two determinants for the stage-11 and stage-12 alternatives are respectively \(17\) and \(13\). They test different orders and are not choices of a free tableau coefficient. The degree-183 test takes place in a residue extension of degree four.

This rules out every positive off-anchor shared root. Together with the independently verified origin and anchor exclusions it proves coprimality on the entire chart. It is an exact written and computational result; no Lean theorem check or unrestricted nineteen-stage exclusion is claimed.

Run `python3 check.py` with Python-FLINT and SymPy, and compare with `check.expected.txt`. A timed cold run, from the pinned original sources with no saved factor files, took 147.731 seconds on the research executor.
