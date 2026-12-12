# Zero-pool active pair: an exact third proper debut condition

**Exact hypotheses.** Take real ordinary DIRK14 width twenty with true ranks
\[
(e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=0,\quad f_5=3.
\]
Use the hidden cubic and zero-\(\xi\)-pool active double of the [active multiplicity theorem, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#1-protected-local-square-and-the-two-exact-raw-counts). Thus \(R=\operatorname{supp}\xi\) contains fourteen distinct singleton off-pole raws and precisely two actual pole raws at \(\rho\) with opposite signed \(\xi\). Assume the four exterior raws are the literal unweighted first ghost, the one nonfirst unweighted pure coordinate \(s\), and two ordinary weighted cleans at labels \(a,t\).

**Conclusion.** The nominal labels \(\rho,a,t\) are distinct proper Gauss roots of shifted \(L_7\). After dropping \(s\) as a principal scalar/head array, the earliest actual pole raw cannot occur before the third distinct nonzero retained debut. If it is exactly third, let \(U_1x+V_1\) be the remainder of
\[
 P_4=L_7/[(x-\rho)(x-a)(x-t)]
 \quad\text{modulo}\quad x^2-\frac65\rho x+\frac3{10}\rho^2.
\]
Then a necessary exact condition is \(9\rho U_1+16 V_1=0\). No finite-role evaluation is performed here; this is not yet an exclusion of third, any later placement, or a zero-pool double with three exterior cleans.

## 1. The actual grade-five stage exactness and the Gauss profile

The [common fifth-three forward proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds) and the active multiplicity theorem give \(Z=K_0=\mathbb R e_s=\mathbb Rg\), with \(F_4=K_0+\mathbb Rv,\ F_5=K_0+v\mathcal P_1,\ F_6=K_0+w\mathcal P_3,\ F_7=K_0+w\mathcal P_4\). After clearing \(K_0\) and scaling \(w\), \(v=(C-\rho I)w\), as actual vectors; the two pole \(w\) entries are unequal and the two \(v\) entries are zero. Off the pole on \(R\), \(v\) equals a genuine scalar polynomial \(P_4\) of degree at most four with \(P_4(\rho)\ne0\). The original \(b\odot v=\xi T_3(C)\in M_4\), \(\deg T_3\le3\), has \(T_3(\rho)=0\). Consequently the whole contrast gives
\[
 \int_0^1 P_4p=\sum_{\rm two\ cleans} b_iP_4(c_i)p(c_i)
           +(b_{p}+b_{q})P_4(\rho)p(\rho),\qquad\deg p\le9,
\tag{1}
\]
where \(p,q\) here denote the physical pole raws when used as subscripts. On the pole the contrast really is \(b_iP_4(\rho)\), with no assumption on either ordinary raw weight. The signed budget is \(3+9=12\), ordinary \(4+9=13\).

If the pole contributes zero to (1), or has the same clock as a clean, the contrast has at most two nominal supported labels. Their hull squared times \(P_4\) gives \(\int (B P_4)^2=0\) at test degree at most eight, impossible. Hence the ordinary pole pool is nonzero and the pole and two cleans are distinct. Their hull \(B=(x-\rho)(x-a)(x-t)\) puts \(B P_4\) in the \(L_7\) line by orthogonality to \(\mathcal P_6\). Scale \(P_4\) and \(v,w\) consistently to the displayed quotient. All three labels are proper Gauss roots (shifted Legendre orthogonality gives seven distinct roots in \((0,1)\)). In particular \(P_4(0)\ne0\). No physical order by numerical size is imposed.

The first actual nonzero clock \(d\) must be on \(s\): original \(C(2)\) makes its diagonal \(d/2\), hence the actual cubic there is \(d^3/6\ne0\). Form the principal lower triangular array \(T\) removing only \(s\), retaining original clocks. This is not a smaller order-fourteen tableau. The deleted-column trace \(\nu=(A e_s)|_{\rm retained}\) is a multiple of \(v|_{\rm retained}\) by \(e_s\in F_3\) and \(A e_s\in F_4\). At the first proper retained row \(r\), original \(Ac=c^2/2\) and \(Ac^2=c^3/3\) there give
\[
                         d(d-r)\nu_r=-r^3/6.
\tag{2}
\]
Indeed the only other possible nonzero scalar clock input before self is from \(s\). Thus \(d,r\ne0,\ d\ne r,\ \nu_r\ne0\), and \(\nu\) is a nonzero scale of \(v\). In particular the deleted tap is zero at both pole raws. All true \(F_5\) entries at either pole are zero, so \(T P(c)=JP(c)\) there for all polynomials \(P\) of degree at most four: the true original primitive error is in \(F_5\) and the deleted tap is zero.

An earliest pole raw with no earlier distinct proper retained clock could not integrate \(x(x-\rho)\) exactly, as every available input is zero but the integral on \([0,\rho]\) is nonzero. With exactly one earlier proper retained clock \(r\), the same argument uses \(x(x-\rho)(x-r)^2\) of degree four. This integral is strictly negative since \(\rho>0\) and the integrand is nonpositive and not identically zero. This rules out a first or second proper debut at the pole, even when an earlier numerical clock is physically repeated.

## 2. First two heads, actual chronological control, and the third diagonal

Suppose now that the earliest pole raw is at third distinct proper retained debut. Write \(r,e\) for the first two such labels. Before this pole raw all heads at nonzero retained labels are off-pole, so \(\nu_i=0\) exactly when \(w_i=0\). Any first earlier proper head-dead row is impossible: the true \(T(w\mathcal P_3)\subset w\mathcal P_4\) gives four zero marked reads there, so Vandermonde eliminates every tap from earlier live heads. There are at most the two earlier proper labels and one earlier live origin, and at most one off-pole live raw per label. There is no earlier proper head-dead row by the choice of the first; the omitted tap from \(s\) is its zero \(\nu_i\). Then its own diagonal and earlier zero-clock reads cannot satisfy both original \(C(2)\) and its zero cubic at a nonzero clock. That contradiction proves the first two proper heads live and rules out any proper repeat before third, because a proper repeat off the pole could only add an exterior clean, which is head-dead. This does not assume that \(w\) or \(v\) at the first pole raw is live. Apart from the literal first ghost, any possible extra retained zero is an off-pole singleton in \(R\), and is live by \(P_4(0)\ne0\).

For \(p\in x\mathcal P_2\) (degree at most three), \(Tp-Jp\in\mathbb R\nu\); the original \(C(2)\), cubic supported on \(s\), quartic defect in \(F_4\), and omission of the scalar entry \(p(d)\nu\) give it. For \(p\in x\mathcal P_3\) the error is in \(\nu\mathcal P_1\) by the true \(F_5\). Also \(T\nu\in\nu\mathcal P_1\): clear \(e_s\) from the actual \(Ae_s\in F_4\) to produce the full pure representative of \(\nu\) before applying \(A\). These are actual laws for the principal array.

Put \(p_0=x(x-r)(x-e)\). The commutator \(CT-TC-T^2\) sends \(p_0(c)\) to \(\nu\mathcal P_1\). Indeed \(Tp_0-Jp_0\) is a constant multiple of \(\nu\), the scalar inputs \(xp_0,Jp_0\) have degree at most four and zero constant, and the scalar terms cancel by \(xJp_0-J(xp_0)=J^2p_0\). The commutator is zero by physical causality at the first two proper witnesses \(r,e\), since the input is zero throughout those prefixes. Their actual nonzero \(\nu\) makes its affine multiplier identically zero. At the first pole row, \(p_0(\rho)\ne0\) is the first nonzero scalar input, and the commutator is \(-\delta_\rho^2 p_0(\rho)\). Thus the actual first pole diagonal is zero. An interposed zero clock contributes nothing to this commutator argument; no third-head division was used.

Now \(Tp_0\) and \(T(xp_0)\) are zero at the first pole raw, so exact stage-five integration there pays \(Jp_0(\rho)=J(xp_0)(\rho)=0\). Writing \(S=r+e,\ P=re\), the two equations after extracting the nonzero powers of \(\rho\) are
\[
 \rho^2/4-\rho S/3+P/2=0,\qquad
 \rho^2/5-\rho S/4+P/3=0 .
\]
They give \(S=6\rho/5,\ P=3\rho^2/10\) with no division by head or weight at the pole.

## 3. No interposed zero and the division-free symmetric test

Use input \(Q(c)-\nu k\) with \(Q\in x\mathcal P_3\), \(k\) constant, and match it to zero at the actual \(r,e\) witnesses. If an extra live origin precedes the pole, also impose \(k=0\). Proper repeats before it have already been ruled out, so the input is zero throughout the strict prefix and its image zero through the explicit first pole raw. By the paid grade-five primitive and mark laws, \(JQ\) evaluated on these three labels lies in the affine head image (dimension at most two). An extra live origin forces the affine multiplier zero at zero since \(JQ(0)=0\), reducing the image rank to at most one. The domain dimension is at least three, or two with the extra-origin condition, and it projects injectively to \(Q\) because \(\nu_r\ne0\). A nonzero member with vanishing primitive on \(r,e,\rho\) must have \(JQ\) proportional to \(x^2(x-r)(x-e)(x-\rho)\) by its double initial root and degree at most five. Its \(Q(r),Q(e)\) are nonzero. This rules out \(k=0\), so there is no interposed extra origin. The derivative matches, using just the two donor heads, yield
\[
 r^2(r-\rho)\nu_e+e^2(e-\rho)\nu_r=0.
\tag{3}
\]
Neither this rank argument nor (3) presumed a nonzero third head; in fact \(\nu\) is zero at the pole.

At \(r,e\), these heads are a common nonzero multiple of the actual scalar value \(P_4\). Replace \(P_4\) in (3) by its linear remainder \(U_1 x+V_1\) under the monic quadratic with roots \(r,e\). The two symmetric moments in (3) are exactly
\[
 re\bigl(r^2+e^2-\rho(r+e)\bigr)=-27\rho^4/250,\qquad
 r^3+e^3-\rho(r^2+e^2)=-24\rho^3/125 .
\]
Thus (3) gives \(9\rho U_1+16V_1=0\) after removing \(-3\rho^3/250\ne0\). The orientation of \(r,e\) is immaterial. Evaluating \(P_4\) as the quotient polynomial uses no division by \(r-a\), \(e-a\), or any other clock difference from the exterior labels. A future exact test needs only the 105 roles (one pole and an unordered pair of remaining Gauss labels), not any actual order or sign convention on field reductions.

This packet is a source proof and stops at the necessary condition. All later physical pole placements remain open here.
