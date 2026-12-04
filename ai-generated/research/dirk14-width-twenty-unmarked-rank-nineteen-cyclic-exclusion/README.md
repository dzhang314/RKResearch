# Rank nineteen in the (13,14) window needs a genuine invariant adjoint core

**Statement.** If a real ordinary physically lower triangular 20-stage order-14 tableau has original \((e_6,e_7,e_{11})=(13,14,19)\), then its actual adjoint space \(M_6=\operatorname{Ann}E_7\) contains a nonzero clock-invariant subspace. More precisely we exclude the full cyclic case of the genuine last adjoint exit, including both terminal choices, both possible pure fifth ranks, and actual support at the affine pole. This is an internal rank necessity, not a new unrestricted stage floor.

Grade is tree size minus one, with \(E_j,F_j\) its true numerical and pure spaces, \(C\) the physical diagonal clock, and \(M_j=\operatorname{Ann}E_{13-j}\). Use the original \(D_1=0\), which holds by the [full grade-twelve theorem in this rank window](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md). The rank and positivity inputs give \(f_6=6,f_7=7,L_7(c)\in F_7\), \(F_7=F_6+CF_6\), \(f_5\in\{4,5\}\), and \(f_4=3\) if \(f_5=4\). The unit \(M_6\to M_7\) makes \(M_6\) noninvariant by outgoing signed detectors. The same is true of \(M_7\): invariance would imply invariance of \(E_6\), and the true scalar pairings at total grade thirteen would then force \(CF_6\subset F_6\) by the positive scalar Gram, contrary to the unit pure gain.

## 1. The cyclic branch gives one affine denominator and genuine clean axes

Assume \(M_6\) contains no nonzero clock-invariant subspace. Its one-dimensional clock exit gives
\[
                         M_6=\eta\mathcal P_5(c),\qquad M_7=\eta\mathcal P_6(c) .
\]
For clarity, requiring the first five clock multiples of a vector in \(M_6\) to stay in \(M_6\) costs at most one dimension at each step (each next image must kill the single exit map). A nonzero vector surviving these conditions has six independent powers: an earlier first dependence would already generate a nonzero invariant subspace. They fill \(M_6\), and the genuine unit step gives the second band. The band \(M_7\) noninvariance ensures at least eight numerical \(\eta\)-support labels. It has **no** nonzero member supported at a single numerical clock, since a degree-six multiplier cannot vanish on seven other support labels.

Let \(d\ne0\) span the actual one-dimensional \(M_2\). Its first four clock multiples belong to \(M_6\), so \(d=\eta L(c)\) with \(\deg L\le1\). Otherwise the first multiple of a degree-at-most-five profile that reaches degree six would already not belong to \(M_6\), by evaluating on at least eight distinct labels. No choice of defect or first physical coefficient of \(d\) is required. From the genuine grade-eleven annihilation by \(d\) we have \(dE_5\subset M_7\).

Let \(R\) be the actual support of \(\eta\), \(n=|R|\). Every complementary clean coordinate axis is in \(E_6\). The actual restrictions of \(E_6\) on all of \(R\) have dimension \(n-7\). On weighted clean rows \(F_6,F_7\) vanish by \(bF_6\subset M_6,bF_7\subset M_7\); these clocks are roots of \(L_7\), and their actual normalized grade-six scalar lift is the corresponding Gaussian cardinal. At most one such weighted clean axis can occur, by the [fixed 42-role Gauss primitive gate](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md#3-a-nonlocal-generator-forces-too-many-joint-ghosts): a later column would have nonzero primitive at the earlier proper root. The other clean axes are pure and span an actual invariant subspace \(K\). Thus \(\dim K\ge19-n\), while the outgoing grade-six Hermite cut gives the cap four for **any** invariant pure subspace. In particular \(n\ge15\). The pure kernel on all of \(R\) is exactly \(K\), since pure evaluations vanish at any weighted clean row.

If \(f_5=5\), its outgoing unit gain gives \(F_6=F_5+CF_5\), \(E_6=E_5+CE_5\). If \(f_5=4\), the incoming unit gain from \(f_4=3\) excludes invariance of \(F_5\), so at most one extra true pure direction is needed beyond \(F_5+CF_5\) to obtain \(F_6\). Equivalently at most one such direction is needed beyond the \(E_5\) clock step to obtain \(E_6\).

## 2. No actual eta row at the pole of L

This includes constant \(L\). On \(R\) the grade-five profiles are rational functions in \(L^{-1}\mathcal P_6\) by \(d E_5\subset M_7\). That space contains scalar \(\mathcal P_5\) with codimension one, so the genuine numerical trace at grade five is either \(\mathcal P_5\) or the whole \(L^{-1}\mathcal P_6\). On either space, a nonzero pure trace grows under a clock step, by multiplying its highest-degree numerator and evaluating injectively (at least eight labels, numerator degree at most seven). These statements treat only actual values, so repeated physical clocks do not need to be excluded.

If \(f_5=5\), grade six is clock-generated from grade five and has trace rank at most eight. Thus \(n=15,K\) has dimension four and the pure grade-six trace has dimension two. The grade-five pure trace is exactly one-dimensional (it is nonzero by dimension and cannot be invariant). Thus \(F_5=K+\mathbb Rw,F_6=K+w\mathcal P_1,F_7=K+w\mathcal P_2\), contradicting the [invariant-core refunded fifth-debut theorem](../dirk14-weighted-fifth-debut-invariant-core/README.md).

If \(f_5=4\) and the grade-five trace is scalar \(\mathcal P_5\), the grade-six trace has rank at most eight. Therefore \(n=15\), and the required rank eight includes an extra pure direction beyond the degree-six scalar clock step. A nonzero grade-five pure trace would grow under clock and imply at least three grade-six pure directions off \(K\), whereas only two are possible. Thus \(F_5=K\) invariant, contrary to its incoming unit gain.

If \(f_5=4\) and grade-five trace is the larger rational space, the grade-six trace has rank at most nine, giving \(n=15\) or sixteen. The pure grade-five trace is nonzero, as the extra rational direction is not supplied by scalar \(\mathcal P_5\). At \(n=15\) the grade-six pure trace has dimension two; at \(n=16\) it has dimension at most three but includes one genuine extra direction outside the entire clock step. Thus in either case the grade-five pure trace is one-dimensional and noninvariant. From \(CF_4\subset F_5\) it follows that \(F_4\) has zero trace and is precisely the dimension-three clean kernel of \(F_5\). That kernel is invariant (its clock multiple stays clean in \(F_5\)), contradicting the outgoing unit step from \(F_4\).

## 3. An actual eta-live pole of L

Now \(L\) is affine nonconstant and some \(\eta\)-live row has its root \(\rho\). Use \(R_o=\{i\in R:c_i\ne\rho\}\), \(n_o=|R_o|\), and let \(p=|R\setminus R_o|\ge1\) be the number of live pole rows. The polynomial numerator in \(dE_5\subset\eta\mathcal P_6\) vanishes at that actual pole, so all grade-five traces on \(R_o\) are scalar \(\mathcal P_5\). There are at least seven distinct off-pole labels.

The exact grade-six trace rank on \(R_o\) is \(n_o-6\). To see this, its annihilator consists of the actual six independent conditions with \(\eta L\mathcal P_5\): they are necessary by the full \(\eta\mathcal P_6\) relation; conversely any off-pole data satisfying them leave only the scalar constraint on the pole's pooled \(\eta\) value, which can be met using any actual nonzero \(\eta\) entry there. Scalar degree six already has rank seven. Under the grade-five clock step and at most one extra direction, \(n_o=13\) or fourteen; if \(f_5=5\) only thirteen is possible.

The true pure kernel for restriction to \(R_o\) consists of \(K\) and the pure vectors supported only on the live pole. The latter are exactly the pole kernel of the two original covectors \(\eta,b\): the \(\eta\) condition puts the vector in \(E_6\) and the zero ordinary weight total at its one clock makes its scalar profile zero by the Gram. Indeed a pure vector vanishing off the pole on \(R\) can have support outside \(R\) only in the pure axes of \(K\), since it vanishes at any weighted clean row. Hence the full pure kernel \(U\) is invariant and
\[
                  17-n_o\le\dim U=\dim K+\dimker(\eta,b)|_{\text{live pole}}\le4 .
\]
For the lower bound use \(\dim K\ge19-(n_o+p)\) and the pole kernel dimension at least \(p-2\). The upper bound is the actual outgoing Hermite cap, not a pole-sign argument.

If \(f_5=5\) then \(n_o=13\) and \(\dim U=4\). The pure grade-six trace off the pole has dimension two and is obtained by clock enlargement of the grade-five trace, so the latter is a line of scalar polynomials and \(U\subset F_5\). This produces \(F_5=U+w,F_6=U+w\mathcal P_1,F_7=U+w\mathcal P_2\), excluded by the generalized invariant-core fifth-debut theorem. The pole kernel here need not have any pure indicator basis.

If \(f_5=4,n_o=13\), again \(\dim U=4\) and the off-pole trace of \(F_6\) has dimension two. Any nonzero grade-five trace grows under clock, so that trace has dimension at most one. If it is zero, \(F_5=U\) invariant. If it is a line, any nonzero \(F_4\) trace would force it invariant by \(CF_4\subset F_5\), impossible for a scalar polynomial line on the at least seven distinct labels. Thus \(F_4=F_5\cap U\) is invariant, also impossible.

If \(f_5=4,n_o=14\), the exact off-pole numerical rank eight needs a genuinely new pure profile beyond the scalar \(\mathcal P_6\) clock enlargement. If \(\dim U=4\), the pure trace has dimension two and any nonzero grade-five trace would grow under clock and claim at least three with that new direction; hence \(F_5=U\) invariant. If \(\dim U=3\), the pure trace has dimension three, so the same count gives at most a line at grade five; dimension of \(F_5\) makes it nonzero. As above \(F_4=F_5\cap U\) invariant, contradiction. These cases exhaust live affine poles without ever deleting physical rows.

## Replay

The exact scripts independently check the degree and trace-rank allocations and pin the separate Gauss and generalized fifth-debut inputs. They do not replace the written genuine-rank and invariant-core arguments. No whole-tableau Lean theorem is claimed. The real interval remains \(20\) to \(21\).
