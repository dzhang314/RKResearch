# Real DIRK14 width 19: no nonzero-multiplier invariant overlap with just the common origin

Use the [saturated invariant invisible one-repeat chart](../dirk14-m5-invariant-invisible-common-root-cost/README.md) of real terminal-one C(2), full-\(E_{11}\) \(M_5\), \(k=1,z=2,F_4=U_f,f_5=4,0\ne d\in U_r\), nonzero pooled \(q\). Assume a genuine mask **overlaps** \(w\), the actual ordinary multiplier \(B\) in \(bw\in U_r+qB\) is nonzero, and \(J=\gcd(G,S)\) has degree **one**. Then no such tableau exists. This is a scoped exclusion of the whole \(j=1\) saturation, not of \(j=2,3\), the invariant chart as a whole, or an unrestricted new stage bound.

We use only the genuine masked forward primitive and commutator bank and a transferable *scalar* computation from the [all-active seventh packet](../dirk14-m4-all-active-seventh-exclusion/README.md). In particular no numerical \(E_9\) assumption from \(M_4\), no visible reverse defect, and no degree-five clean remainder from the escaping chart is required.

## 1. All retained preterminal classes are active, with at most two scalar-silent sites

The sharp class count gives \(S(0)=0\), \(J=x\), \(m=14\), \(G_0=D\), \(\deg S_0\le2\) for \(S_0=S/x\), \(B\propto x-\tau\) at the genuine overlap clock \(\tau\ne0\), and exactly eighteen literal classes with one excess physical copy. The common-root cost is spent on the actual clean origin. No proper clean class exists: the other six \(G\)-roots lie in \(G_0\), and the class count has no slack for a clean \(G_0\)-class. At zero there is that clean origin and possibly **one** unmasked head class; at the noncommon overlap clock \(\tau\) there are just the two unequal nonzero mask amplitudes, and the literal terminal separately if \(\tau=1\). The other literal mask does not overlap. In particular \(\tau\) is not a root of \(G\) and \(S_0(\tau)=0\), since \(S(\tau)=0\) and \(\tau\ne0\).

At every unmasked proper head before the literal terminal,
\[
                             D(x)+S_0(x)w=0.                       \tag{1}
\]
Indeed its original terminal relation is \(G+wS=0\); cancel the nonzero \(x\). If \(S(x)=0\) at a nonzero nonterminal unmasked class then \(G(x)=0\), contradicting \(J=x\). Thus the nonzero unmasked clocks are distinct except for a possible prior head at the literal terminal's clock, never a collision within the first seven. A distinct unmasked class at a given nonzero reference clock would otherwise have exactly the same \(w\) and mask coordinates by the terminal relation. The size count ensures far more than seven retained head labels.

Use the **same actual compensated bank** as in the [fourth-mask proof](../dirk14-m5-invariant-invisible-overlap-fourth/README.md), §1. Its construction and grade ledger do not require coprimality or \(B=0\). Specifically each literal class can be represented by its earliest original representative for tested stage values through grade eight, which are class-constant. The removed classes are the earlier amplitude \(w_0\) of the overlapped mask \(H\) and the unoverlapped mask. That earlier amplitude first occurs before the first unmasked proper row: both masks appear early by the invariant donor lemma, and two different \(w\) values cannot occur earlier, by the actual C(2)/cubic total-tap argument into \(E_5\). Retain the **other** amplitude class, called *marked*, at the same clock \(\tau\). The genuine head array
\[
                  w'=w-w_0 H,\quad w',\,Cw'\in F_5
\]
vanishes on all removed masks and remains nonzero at the marked class. A scalar input \(\widetilde p=p(c)-\sum_i p(t_i)H_i\) vanishes on both whole masks. Each output is compensated to vanish on the two removed classes by subtracting the two actual \(F_4\) indicators times the respective output values. Its scalar model stays unchanged; on the retained marked site its scalar **evaluation is zero**, and the head discrepancy is \(w'P(\tau)\). At an unmasked site the scalar ideal is \(p(c)\). Because the same compensation is applied before the second primitive, the actual principal retained matrix \(N\) and its \(C\) commutator have precisely these paid caps:
* on scalar \(\widetilde{x^j}\) (\(j=1,\ldots,6\)), the primitive error is \(w'P\) with degree cap \(1\) through \(j=4\), \(2\) at \(j=5\), and \(3\) at \(j=6\);
* \(N(w' x^j)\) has head cap \(2,2,3\) for \(j=0,1,2\);
* the true commutator \(CN-NC-N^2\) has head cap two on grade-four anchored scalar inputs and three on grade-five scalar/head inputs; at grade six its pure \(F_8\) output additionally allows the scalar line \(\widetilde H_8\), \(H_8=L_6+L_7\), and head cap four;
* a degree-seven anchored scalar primitive similarly has model \(\widetilde{Jp}\), plus one \(\widetilde H_8\) scalar line and \(w'\mathcal P_4\), by the genuine \(F_8\) band. Here \(Jp(x)=\int_0^x p\).

For that last grade, the same literal compensation applies: the scalar leak at the marked mask is removed together with the value at its earlier amplitude, so also \(\widetilde H_8\) is zero there. The two-step commutator respects compensation since \(C\) commutes with the claimed scalar clearing and the removed class values are zero before the next multiplication by \(N\). There is no claim that \(A\) preserves the full class subspace at all grades or the projected method has order fourteen.

Remove \(x=w'=0\) from this anchored bank; all tested values are identically zero there. Before the literal terminal every retained class is active. The first seven clocks are distinct, and there are at most two sites where all anchored scalar values vanish: the marked \(\tau\), and a possible active unmasked zero \(0\). Call them *silent* in this forward scalar sense, not in the reverse ordinary or \(q\) sense. Their genuine \(w'\)'s are nonzero. Every other row has nonzero numeric clock and usual scalar evaluation.

## 2. Exactly one silent site occurs in the first five, and is fourth

Normalize the first active rows by their nonzero \(w'\), a diagonal similarity. Define \(\rho_i=x_i/w'_i\) at ordinary active rows and \(\rho_i=0\) at a silent row. Thus the normalized reads of \(\widetilde{x^{j+1}}\) and its numerical ideal primitive are \(x_i^j\rho_i,\ x_i^{j+1}\rho_i/(j+2)\) at **every** retained row. No sign of any individual weight is used.

The actual fifth diagonal is always zero. At a nonsilent fifth use the degree-five scalar \(x\) times the hull of the first four numeric clocks, whose first nonzero input is precisely at fifth, so its pure \(w'\mathcal P_3\) commutator must vanish after four distinct earlier active zeros. At a silent fifth, take a true degree-five head input \(w'\phi(x)\), where \(\phi=1\) if there was no earlier silent row, or \(\phi=x-\xi\) for the sole earlier silent clock \(\xi\). Match its values at the preceding ordinary proper clocks by a scalar polynomial \(p\) anchored at zero of degree at most four, using distinct nonzero interpolation sites; the earlier silent row also matches zero. Then \(\widetilde p-w'\phi\) is zero through fourth and nonzero at fifth. The same triangular commutator square gives its actual zero diagonal. This pays the second silent site if it is fifth, without treating its scalar evaluation as a nonzero pivot.

Let \(\delta_n\) be the highest divided difference on the first \(n\) retained clocks, and \(t=x_5\). Since the fifth diagonal is zero, \(\delta_5 N_{\rm norm}\) is supported on first four; its head tests kill \(1,x,x^2\), so it is \(k_5\delta_4\). For the functional \(\mathcal M(f)=\delta_5(\rho f)\) and \(M_j=\mathcal M(x^j)\), all six true scalar degrees give
\[
              k_5(M_{j+1}-t M_j)=M_{j+1}/(j+2),\qquad 0\le j\le5 .
\]
The top \(j=5\) is paid: the actual input is degree six and its normalized error has degree at most three, killed by \(\delta_5\). If \(k_5=0\) the moments \(M_1,\ldots,M_6\) are all zero, which is impossible by Vandermonde on the at least three distinct nonzero ordinary nodes with \(\rho_i\ne0\). Let \(s=1/k_5\). The identities are equivalent to
\[
             \mathcal M\big((x-t)(x f'+2f)-s x f\big)=0
                          \quad(\deg f\le5).                       \tag{2}
\]
If both silent rows were in first five, the actual scalar support would consist of exactly three ordinary proper nodes. Let \(T\) be their cubic hull and take \(f=T R\) for every \(R\) of degree at most two in (2). On the support, the only remaining evaluation is \(x(x-t)T'(x)R(x)\). The independent three-node cardinal tests force its nonzero scalar coefficient at any ordinary \(x\ne t\) to vanish. Such a node exists; all its factors and the \(\mathcal M\) entry there are nonzero. Thus **both silent rows cannot be in first five**. This is a real finite support argument, not a positivity assertion about \(\mathcal M\).

If the fourth row is ordinary, the analogous degree-four anchored scalar hull gives its zero diagonal, via the previous three head zeros and head cap two. Then \(\delta_4 N_{\rm norm}=k_4\delta_3\) on first three. Put \(B_j=\delta_4(x^j\rho)\), \(u=x_4\ne0\). For \(0\le j\le3\),
\[
                  ((j+2)k_4-1)B_{j+1}=(j+2)k_4 u B_j .
\]
Together with \(B_j=M_{j+1}-tM_j=s M_{j+1}/(j+2)\), this excludes a nonzero fresh fifth, including a marked fifth: if \(t\ne0\), reverse recurrence gives \(M_5\ne0\), so \(B_4\ne0,\ k_4\ne0\). As in the [basic nested proof](../dirk14-m5-invariant-invisible-overlap-fourth/README.md), the factor
\[
        \big[((j+2)k_4-1)t-(j+3-s)k_4 u\big]M_{j+2}=0
\]
has a bracket with nonzero slope \(k_4(t-u)\) and zero at \(j=3\); hence \(M_2,M_3,M_4=0\) and then \(M_1,M_0=0\), impossible. If \(t=0\), it is the only silent in first five, so the first four are ordinary proper. Equation (2) on monomials implies at most one of \(M_1,\ldots,M_6\), hence of \(B_0,\ldots,B_5\), is nonzero. The four-node moment rank with all sites nonzero rules out the cases where the only possible entry is \(B_0,B_4\), or \(B_5\): use \(B_1,\ldots,B_4\) or \(B_0,\ldots,B_3\), respectively. For a remaining possible index \(i=1,2,3\), the two consecutive four recurrences at \(i,i-1\) give \(k_4=0\) then \(B_i=0\). Thus fourth cannot be ordinary. We have proved **exactly one silent site among the first five, in position four**, and the fifth is proper ordinary with the true zero diagonal.

## 3. The common active-seventh reduction works with either first silent clock

Let \(\xi_0\) be the fourth (silent) clock, either 0 or \(\tau\); let \(t\ne0\) be the fifth proper clock, and \(V_3\) the monic hull of the first three proper clocks. The two actual inputs \(\widetilde{x V_3},\widetilde{x^2 V_3}\) and both numerical primitive outputs are zero through fifth (at the fifth use its zero diagonal). At \(\xi_0\) the ideal primitive values are zero also, because it is either an actual zero or the compensated marked class. Since \(w'\ne0\) there, both head error polynomials have a true factor \(x-\xi_0\). At the four ordinary proper rows this gives
\[
            J[xV_3]=\gamma (x-\xi_0) w,\qquad
                    J[x^2 V_3]=(l x+m) J[xV_3]
\]
at those rows, with \(\gamma\ne0\). If \(\gamma=0\), the degree-five first primitive has its double zero at zero and four further distinct proper zeros. The **second** displayed relation is exactly the one used in the [fixed first-five calculation](../dirk14-m4-corefree-first-five-exclusion/README.md), §1, with the same nonzero head values paid in the ratio. It gives the same normalized cubic \(C_3\) at dimensionless \(X=x/t\), same quartic \(C_4=(X-1)C_3\), and same real shape parameter \(L=6l_{\rm normalized}-5\) and separately verified pivots \(L,L+1,3L+5,4L+5\ne0\), \(L>-5/4,\ L\ne5,\ 2L-5\ne0\). Here \(L\) in the inherited scalar calculation is **not** the physical grade-four reverse polynomial; only the scalar notation is reused. The reality and last pivot checks use the actual four distinct proper labels and \(J[xV_3]\ne0\) at them, just as in that proof.

At every ordinary proper unmasked head define an **effective scalar head**
\[
                   \widehat w(X)=\text{same nonzero scale}\,
                             \frac{(x-\xi_0)w(x)}{x},\qquad X=x/t.
\]
This is only an evaluated scalar comparison at those nodes, not a claimed global grade-five vector. Choose its common scale to make it the literal \(Q=J[X C_3]/X\) at the four proper first-five rows. The true terminal fit (1) at all ordinary proper rows reads
\[
                            D(tX)=\Sigma(X)\widehat w(X),
                                       \quad \deg\Sigma\le2.        \tag{3}
\]
If \(\xi_0=0\), \(\Sigma\) is proportional to \(S_0(tX)\). If \(\xi_0=\tau\), it is proportional to \(tX\,S_0(tX)/(tX-\tau)\), an exact polynomial since \(S_0(\tau)=0\). In either case \(\Sigma\) vanishes at the **other** silent clock in dimensionless coordinates, if that row exists. No effective value of \(\widehat w\) is assigned at either silent clock.

For the sixth use scalar anchors \(x C_4(x/t)\) and \(x^2 C_4(x/t)\), degrees five and six. Their seen inputs before sixth are all zero. If the sixth is ordinary it is proper fresh, and the first anchor's true grade-seven commutator refunds its diagonal (five previous distinct active zeros, head cap three), so both actual primitive outputs are zero there. If it is the second silent row both numerical inputs vanish there too. Thus the actual primitive errors have the factor \(x-\xi_0\) and, at the four earlier ordinary heads, their remaining coefficients after that factor are the **same** \(A_1(X),A_2(X)\) of the [old active-sixth calculation](../dirk14-m4-all-active-seventh-exclusion/README.md), §2. This follows directly from its polynomial identities for \(J[X C_4]\) and \(J[X^2 C_4]\) and \((x-\xi_0)w\propto X\widehat w\) at those four knots; the residual caps are affine and quadratic. Both unseen numerical input and scalar ideal vanish at a second silent sixth, so its nonzero \(w'\) would require \(A_1=A_2=0\) at its dimensionless clock. Their explicit formulas with \(l=(L+5)/6,\ m=-L/15\) give, after \(A_1=0\), \(A_2=-(3L-5)^2/[35(L-5)(L+5)]\). Hence \(L=5/3\), both roots at \(X=1\), impossible since the new silent clock is not the actual fifth ordinary \(t\). Thus sixth is ordinary proper fresh. It obeys the same \(u(L)\), same early head fit \(Q_1(u)/A_1(u)\), and same terminal equations \(E(L,Lt)=F(L,Lt)=0\) in the [old packet](../dirk14-m4-all-active-seventh-exclusion/README.md), §§2–3, by (3). All hypotheses of those scalar formulas and their fixed pivots have now been checked.

For the seventh the five ordinary proper data already match the full old scalar chart. Put \(C_5=(X-u)C_4\). The earlier replay establishes at exactly this characteristic-zero chart the nonzero coefficient of \(X^4\) in the remainder of \(H_8(tX)/(X W(X))\) on those five ordinary nodes, where \(W\) is the polynomial interpolant of the same effective \(\widehat w\). This is the old grade-eight leakage guard. It also gives a nonzero degree \(3,4\) formal Sylvester determinant of the two quotients described below, using its exact degree-38 resultant and its three certified residue fields. Its arithmetic depends only on \(D(tX)=\Sigma(X)\widehat w\), \(\deg\Sigma\le2\), the same \(L,t\) equations and genuine fixed scalar identities.

If seventh is proper ordinary, the commutator on \(x C_5(x/t)\) has true compensated leak \(\epsilon\widetilde H_8+w'\mathcal P_4\) and is zero at the six older rows. At the first silent site the compensated \(H_8\) evaluation is zero (cleared at a marked site; \(H_8(0)=0\) at an active zero), so the head polynomial has factor \(x-\xi_0\). At the five ordinary earlier rows the same old scalar leak guard applies, since \((x-\xi_0)w\propto X W\) there. Hence \(\epsilon=0\), then the head polynomial is zero, and the ordinary seventh diagonal is zero by the real commutator square at its first nonzero input. If seventh is the other silent row, no diagonal refund is needed: both actual scalar inputs \(x C_5(x/t),x^2 C_5(x/t)\) vanish there already.

Thus both primitive outputs are zero through seventh. The degree-six primitive and the degree-seven primitive with its compensated \(H_8\) scalar error have head factors \(x-\xi_0\), from the earlier silent row. On the earlier five ordinary head values, the residual quadratic and cubic are exactly the old \(B_2,B_3\) (the latter's scalar correction \(\eta\) is uniquely fixed by the same nonzero leak guard). In the normalized variable the two real polynomial eliminants are precisely
\[
 \Sigma\,J[X C_5]/X-D(tX) B_2,\qquad
 \Sigma\big(J[X^2 C_5]+\eta H_8(tX)\big)/X-D(tX) B_3 .
\]
Both have the old monic divisor \(C_5\). At a proper ordinary seventh they vanish by the true scalar reads and (3). At a second silent seventh they also vanish: both actual ideal and compensated leak evaluations are zero at that row, \(w'\ne0\), and the first factor \(x-\xi_0\) is nonzero there, so \(B_2=B_3=0\); also \(\Sigma=0\) there by the construction in (3). The displayed symbolic divisions by \(X\) are polynomial, since all primitives and \(H_8(tX)\) vanish at zero. We never divide a marked or active-zero value of \(\widehat w\) by its clock. The seventh is distinct from all roots of \(C_5\), regardless of its type, so its clock would be a common root of the **two old quotients**, contradicting the exact transferred Sylvester guard. This excludes the final \(j=1\) overlap.

## Replay

Run `bash replay.sh`, `lean -j1 SilentActiveSeventh.lean` and `sha256sum -c SHA256SUMS`. The shell replay checks and reruns the independently frozen all-active-seventh scalar certificate with its exact integer resultant and three residue field witnesses. The new module-style Lean lemmas check the nodal derivative factor in (2) and the denominator-free \(A_1,A_2\) common-root limit. The physical compensated bank, support counts, and scalar-interface transfer are established in the manuscript, not asserted as a native full RK theorem.
