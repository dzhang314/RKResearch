# A finite necessary parameter spectrum for the eight-weight literal-origin chart

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart of ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), suppose there are eight ordinary weights and the literal first class is weighted. The ordinary parameter \(\theta\) of the [one-parameter weighted hull](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md) satisfies a nonzero polynomial equation
\[
                              \Delta(\theta)=0,\qquad \Delta\in\mathbb Q[X].
\]
The elimination-ideal definition of \(\Delta\) below is exact, but its expanded coefficients and its admissible roots are not computed here. In particular there are only finitely many possible ordinary weighted grids in this chart, and all their clocks and ordinary weights are algebraic. This is stronger than only asserting that \(\theta\) is algebraic with no common finite list. It says nothing comparable about unweighted clocks or the complete tableau coefficients.

This spectrum is separate from the finite **comparison** exceptional locus: the chronology product need not vanish when the spectrum equation does, and no containment relation between those two zero sets is asserted. No assumption of positive ordinary weights, nodes confined to \([0,1]\), a fixed terminal clock, or the all-seven-debut chronology is made here.

## 1. The characteristic-zero statements that will be specialized

Let \(W_\theta=J_7+\theta J_6\) be the seven nonzero weighted-node hull, with \(J_n=(L_{n+1}+L_n)/(2x)\) as in the chronology reduction. There are seven distinct nonzero roots and an actual weighted literal first row at zero. The mask \(K\) contains the indicators of actual unweighted classes (singleton raw or dirty pair), and \(U=F_6^0=\ker_K\alpha\) has rank four. Use the usual earliest-raw projection on each masked class, keeping its later peer as a head-only coordinate. Every weighted raw is zero on \(F_7\): a pure vector vanishes on the literal first stage, and seven ordinary moments separate the other seven actual nonzero weighted clocks. This argument drops the identically zero first-stage contribution; it does not divide by its weight. The true \(F_7\) head band is \(h\mathcal P_1(C)\) after masking.

For \(F_8\), first subtract the \(h,Ch,C^2h\) profile (the true \(M_5=q\mathcal P_3(C)\) annihilates \(E_8\)); the remainder agrees on each dirty pair. Across the seven nonzero weighted classes ordinary moments through degree five then give the line \(v_r=\mu_r/B_r\), with zero remainder at the origin class and on masked later peers. By the kernel calculation in the chronology packet we may use
\[
                                 v_r=rJ_6(r)
\tag{1}
\]
as its fixed spanning vector, since the difference is a common nonzero constant. This choice uses no division by any ordinary weight in the ensuing equations. Thus the pure grade-eight trace is contained in \(h\mathcal P_2(C)+\mathbb R v\). An actual pure value at a head-only masked later peer has no \(v\) component.

Let \(a_1,a_2,a_3,d,e\) be the first five distinct nonzero base-live debuts. The parent three-root, one-cut primitive argument gives no pair completion strictly before \(d\) and at least two live heads among the first three. The proof only uses the double-root count for the three primitive evaluations at distinct nonzero clocks. If one of the first three is dead at \(t\), its \(A\)-tap functional on the true \(K\) is \(\kappa\alpha\). It is nonzero: otherwise the scalar polynomial \(x(t-x)\prod_s(x-s)^2\), on the at most two prior nonzero retained clocks \(s\), has zero compensated inputs but a nonzero exact primitive at \(t\). This is true for \(t<0\) too, since the integrand is positive off its finite roots on \((t,0)\) and the integral is oriented. Thus the true early marked cut is \(Jp(t)=0\). No scalar sign is used for the subsequent eliminations.

With three live heads the actual parent first-three pairing gives the degree-six scalar probes \(\phi,\psi\) and marked probe \(p_0(c)+h\), with projected negative affine discrepancy multipliers \(1,x,0\). Their fourth actual equations hold with no completion before \(d\), and the scalar \(F\psi-\psi(d)\phi\), \(F=\phi(d)\), forbids two distinct completed clocks strictly before the fifth. If \(F=\psi(d)=0\), use \(\phi\) alone with multiplier \(1\), forbidding all such completions. If \(F=0,\ \psi(d)\ne0\), the displayed multiplier is already a nonzero constant. Thus any completion strictly before \(e\) obeys \(F\sigma=\psi(d)\) with \(F\ne0\), and it is one actual pair since dirty labels are distinct.

The two scalar fifth probes \(P=x\prod_{r\in\{a_1,a_2,a_3,d,e\}}(x-r)\) and \(xP\) vanish on their full compensated prefixes, including arbitrary masked classes or repeated retained peers. Hence their primitive columns are in the grade-eight band on the five proper firsts. These are true scalar equations of **the characteristic-zero tableau**; no mod-\(p\) rank of an RK tableau will be presumed.

## 2. The finite equation systems defining \(\Delta\)

We specify finite necessary polynomial systems. Use variables for \(\theta\) and the seven ordered roots, imposing \(\prod_i(x-r_i)=W_\theta(x)/\operatorname{lc}(J_7)\) by coefficient equations. The first five role labels are selected from the tuple in physical order, with the order of the first three immaterial for the all-live equations. Require that their roots are distinct and nonzero. Whenever an inverse is needed, adjoining a variable \(u\) with \(ug=1\) converts the nonzero denominator \(g\) into an equation. In particular the Lagrange and Hermite denominators are products of nonzero node differences and node values. The full \(p_h\) used below interpolates \(p_h(0)=0,\ p_h(r)=-h_r\) on the five role labels. Everything is rational polynomial arithmetic after these conventions. Use (1) for \(v\).

**Early dead branch.** Name the two live clocks \(a,u\), the dead clock \(t\), and normalize \(h_a=1,z=h_u\ne0\). Use the explicitly calibrated polynomials and cubic \(R_4(z)\) of the [early-dead packet](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-first-three-live/README.md#3-the-first-three-calibration), with the current node roles. These formulas only use \(Jp(t)=0\) and the rank-two actual first-three band. They imply \(D h_d=zN\) and \(R_4(z)=0\) even if \(D=0\), by multiplying the genuine fourth marked equation by \(D^2\) and using the two scalar equations. In the fifth scalar determinants multiply the fourth row by \(D\) and replace \(D h_d\) with \(zN\). Eliminating the unknown fifth head yields the old polynomial \(R_5(z)=(T_0B_1-T_1B_0)/z^3\). This is a polynomial by the determinant column factors and is zero since \(z\ne0\). Thus impose \(R_4=R_5=0\) in this branch. No physical completion placement is additionally assumed.

**All-live common equations.** Require the three first heads nonzero and let \(\chi=\psi-d\phi,\ L=\chi(d),\ I=J\chi(d),\ F=\phi(d)\). Use the [actual three-live calibration](../dirk14-width-twenty-low-fifteen-nineteen-five-clock-gauss-complete/README.md#1-the-three-actual-live-heads-determine-the-mask-cut-on-their-prefix); equivalently its basis \(f_i,m_i\) is obtained by the degree-at-most-seven Hermite primitives on \(0,a_1,a_2,a_3\). Thus \(\phi=\sum h_i f_i,\ \psi=\sum a_i h_i f_i,\ p_0=\sum h_i m_i\). The shared equations are
\[
       \delta_d F=J\phi(d)-h_d,\quad
       \delta_d L=I,\quad
       \delta_d[p_0(d)+h_d]=Jp_0(d),
\tag{2}
\]
and the vanishing of both five-row determinants with columns \(h,Ch,C^2h,v,JP_j\), \(P_0=P,\ P_1=xP\). Call their linear forms in the fifth head \(T_j\eta+B_j'\). In particular \(R_5=T_0B_1'-T_1B_0'=0\) here without any condition on \(\eta\). Include a branch \(L=0\) with these shared equations alone.

In the other all-live branches scale the actual head so \(L=1\), let \(Y=p_0(d)+h_d\), define \(\Xi=\phi-F\chi,\ \widetilde p=p_0-Y\chi,\ W(x)=1-F(x-d)\), and write \(R_4=IY-Jp_0(d)\). The shared equations give \(h_d=J\phi(d)-IF\) and \(R_4=0\).
* **No completion.** Add the genuine fifth equations \(\delta_e\Xi(e)=J\Xi(e)-\eta W(e)\) and \(\delta_e[\widetilde p(e)+\eta]=J\widetilde p(e)+\eta Y(e-d)\). They express zero physical strict prefixes before \(e\).
* **Unmasked completion.** For each possible \(r\in\{0,a_1,a_2,a_3,d\}\), add \(1-F(r-d)=0\). This is the scalar affine-multiplier root condition. No additional fifth marked equation is needed in this branch.
* **Masked completion.** Write \(\sigma\) for its actual free clock, and impose \(F\sigma=dF+1\). Add the following necessary equations. For \(p_h\) as above let \(D_0(\eta),D_1(\eta)\) be the full-mark determinants using \(Jp_h,J(xp_h)\); they are at most quadratic in \(\eta\).
    1. Impose \(D_1-\sigma D_0=0\), from the compensated \((C-\sigma I)(p_h(c)+h)\) mark, and the five-row rank-three minors for \((C-\sigma I)h,C(C-\sigma I)h,v,JP\) (the scalar \(P\) multiplier has the same true mask root).
    2. Let \(C_e(\eta)\) be the quadratic from eliminating \(\delta_e\) between the two no-completion fifth equations. The actual single masked tap \(\tau=A_{em}\Delta h\) instead gives \(\Xi(e)\tau=-C_e(\eta)\). The first mark determinant with its actual output corrected is \(D_0-\Lambda\tau\), where \(\Lambda=\det[h,Ch,C^2h,v]_{\rm first\ four}\). Hence impose \(\Xi(e)D_0+\Lambda C_e=0\).
    3. At the physical masked second raw \(m\), the compensated grade-six \(\widetilde p+h\) input has only its own nonzero head difference so that \(\delta_m=Y/F\), from its affine discrepancy. Thus for the full marks append the head-only row \((1,\sigma,\sigma^2,0,-\sigma^k\delta_m)\), \(k=0,1\), to the first four proper rows. Clearing by \(F^2\) and \(F\sigma=dF+1\) yields the rows \((F^2,F(dF+1),(dF+1)^2,0,-FY)\) and with last entry \(-Y(dF+1)\), respectively. Their two determinants must vanish.
  These are [actual fifth-stage masked feedback](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-lobatto-two-exterior-complete/README.md#3-the-actual-variable-masked-completion-before-the-fifth) equations. Their derivation uses the single pre-fifth completion, not the shape of the Lobatto grid. In particular they allow any real \(\sigma\), even a clock coinciding numerically with another effective class.

These systems are necessary in the indicated branches; they are not presented as sufficient tableau conditions.

## 3. Specialization without a residue hypothesis on the origin weight

Work first over \(\mathbb Q(\theta)\) with \(\theta\) transcendental. Suppose one of the preceding finite systems has a solution over its algebraic closure. Choose the \(6709\)-adic Gauss valuation on \(\mathbb Q(u)\), \(u=(\theta-7/8)/6709\), so \(\theta\) is integral and reduces to \(7/8\). Extend it to the field of the solution. Equivalently in the real-transcendental case one can first extend by the Gauss valuation on an additional transcendence basis and then across a finite algebraic extension. These are ordinary extensions of a field valuation, not an assumption that any coefficient of an actual tableau is integral.

The monic node hull then reduces to the seven simple nonzero Gauss roots at \(6709\), so all node variables are integral and pair differences, node values, and the fixed Hermite denominators are units. The finite check verifies that (1) has the same unit common scaling as the Gauss band used in the pinned arithmetic. It does **not** reduce a whole tableau and recover grade spaces in residue.

In particular the formal ordinary origin weight becomes zero at \(7/8\). The weighted origin and all grading/masking statements above are used **before** reduction, to derive polynomial fifth equations in characteristic zero. No equation takes \(B_0^{-1}\), and no test needs \(B_0\) to remain a unit, nor assumes the residue tableau still has eight nonzero weights. Even (1) trades the surviving nonzero-node weights for a polynomial in the clock. At the selected residue place every reduction below is of a necessary polynomial identity, not of an asserted ordinary support count.

* In the early-dead branch, \(R_4\) has its full cubic degree with unit leading coefficient in all reduced roles, hence \(z\) is integral (otherwise divide by its cube). The coprimality of \(R_4,R_5\) at \(6709\) in the pinned early-dead replay excludes it, independently of the fifth head and any completion.
* In all-live branches scale the common head by the inverse of a least-valuation first-three coordinate, keeping a nonzero residue vector there. Equation (2) gives
  \[
       [J\phi(d)-h_d][p_0(d)+h_d]-Jp_0(d)F=0 ,
  \]
  monic up to sign in \(h_d\), so \(h_d\) is integral. If \(\delta_d\) is nonintegral, (2) forces \(\bar F=\bar L=\overline{p_0(d)+h_d}=0\), fixing the projective triple and the fourth head in residue. The pinned Gauss fifth scalar eliminant is nonzero at this pole. If \(\delta_d\) is integral but \(\bar L=0\), then \(\bar I=0\), again fixing the projective triple. In that case the original monic quadratic in the reduced fourth head is coprime to the fifth scalar eliminant in all roles. These two checks use only the scalar probes, so they apply equally with hidden masked completions. This proves that \(L\) is a valuation unit after the least-head normalization. It excludes the \(L=0\) branch and makes all the \(L=1\) normalized head coordinates through the fourth integral.
* In that regular branch, the pinned all-live replay excludes the no-completion case by the two scalar and fifth marked eliminants, and the fixed unmasked completions by the affine root line and its coprime scalar/cubic tests. For the masked completion, eliminate \(\eta\) with \(T_0\eta+B_0'=0\), using polynomial cross-products or homogeneous quadratic substitution, and eliminate \(\sigma\) by multiplying with \(F\sigma=dF+1\). The reduced necessary equations \(R_4,R_5\) and the resulting masked mark, scalar-rank, feedback, and diagonal-row eliminants generate the unit ideal for all 420 roles at \(6709\). These new exact checks do not require integrality of either \(\eta\) or \(\sigma\).

Thus each branch has empty generic fiber over \(\overline{\mathbb Q(\theta)}\). Even for algebraic \(\theta\), the same contradiction applies at any place where it is integral and reduces to \(7/8\) above \(6709\).

## 4. The finite spectrum, versus just algebraicity

For every branch let \(\mathcal I\) be the ideal over \(\mathbb Q\) generated by the specified cleared equations and nonzero-denominator inverses. An empty generic geometric fiber gives \(1\in\mathcal I\,\mathbb Q(\theta)[\text{other variables}]\) by the Nullstellensatz (extending coefficients to an algebraic closure cannot turn a proper ideal over the coefficient field into the unit ideal). Clearing the finitely many parameter denominators shows that \(\mathcal I\cap\mathbb Q[\theta]\) contains a nonzero polynomial. One exact definition of \(\Delta\) is the product of the monic generators of these elimination ideals, with generator \(1\) for a branch eliminated at all parameters. In principle they can be computed by an elimination order keeping \(\theta\) last. Every real candidate supplies a solution of one necessary branch system, hence is a root of that nonzero \(\Delta\). This proves a **common finite necessary locus**, not merely an algebraicity statement for each separate candidate. Expanding or factoring \(\Delta\), and deciding which of its roots also lie on the separate chronology-exception locus, are still open here.

The ordinary grid and weights over a candidate parameter are algebraic by the monic hull and cardinal quadrature formula. No statement is made about the unweighted raw clocks.

## Replay

The pinned first-three and all-live Gauss packets supply the early-dead, fourth valuation, and fixed/uncompleted fifth residue checks at \(6709\). The new replay audits only the regular **variable masked completion** fifth equations and the unit common \(v\)-scale at that place. It uses the pinned Lobatto replay source through a checksum-verified patch, avoiding a copy of its finite-polynomial and row-space code. Both modes require SymPy and python-flint; the direct mode uses the inherited bounded Macaulay procedure. This is a written necessary spectrum theorem, not an expanded polynomial certificate, a Lean-native result or an unrestricted DIRK14 improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
