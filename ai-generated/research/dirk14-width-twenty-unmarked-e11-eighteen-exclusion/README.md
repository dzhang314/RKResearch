# The real width-twenty rank (13,14,18) is impossible

**Statement.** For any original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen,
\[
                 (e_6,e_7)=(13,14)\quad\Longrightarrow\quad e_{11}\ge19.
\]
The result has no assumption on the original terminal clock, positivity of individual weights, distinct physical clocks, or nonzero diagonal entries. The [deficient grade-twelve theorem](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md) already gives full \(E_{12}\) and original \(D_1=0\) here. We now exclude the entire lowest \(E_{11}\) rank even when that grade-twelve space is full. This is not an unrestricted new stage floor.

Use grade equal to tree size minus one, \(E_j,F_j\) for the true numerical and pure spaces, and \(C\) for the diagonal matrix of actual abscissae. In reversed physical chronology use \(Y=I-C\), \(N=A^{\mathsf T}\) (with indices reversed), and \(M_j=\operatorname{Ann} E_{13-j}\). All ranks are physical, with no stage collapse. The rank relation \(e_7=f_7+8-\delta\), the paid pure growth and \(f_6=6\) force \(f_7=7,\delta=1\), hence \(L_7(c)\in F_7\) for the shifted Legendre polynomial. Since \(C(2)\) would give \(\delta=0\), the candidate has nonzero ordinary quadratic defect, so \(f_3=2\) by the grade-six bound \(f_6\ge f_3+4\). In particular \(f_5=4\) or 5. The unit grade-seven pure gain is clock-generated, \(F_7=F_6+CF_6\), by the outgoing Hermite test.

## 1. The complete two-dimensional adjoint split

Assume \(e_{11}=18\). Four strict gains from \(E_7\) to \(E_{11}\) are all single. Thus the actual reflected ranks are \(\dim M_j=j\) for \(2\le j\le7\). The [single-exit adjoint tests](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md#1-an-invariant-adjoint-space-cannot-have-the-following-single-exit), with the actual scalar moments, genuine primitive defects and original \(D_1=0\), forbid clock invariance of every \(M_2,\ldots,M_6\). Also \(M_7\) is not invariant: otherwise \(E_6\) is invariant; for \(f\in F_6\), the true pairing of \(Cf\) against \(b\mathcal P_6(c)\) is zero by grade \(6+7=13\), so real scalar separation would make \(F_6\) invariant, impossible at its unit outgoing gain. These exclusions prove both the adjoint clock steps through grade seven and the actual forward identity
\[
                E_{11}=E_6+CE_6+\cdots+C^5E_6 .
\]
Thus every physical stage relation confined to one clock and killing \(E_6\) already belongs to \(M_2\).

There are two possibilities for the actual two-dimensional \(M_2\). If it has no invariant line, a nonzero vector \(\eta\) in the kernel of its one-dimensional clock exit has \(Y\eta\) independent of it. If it has an invariant line, write that line as \(\mathbb R q\) at its single clock, and choose a complementary \(\eta\) orthogonal to \(q\) in the ordinary Euclidean dot product. The true clock steps give, respectively,
\[
      M_j=\eta\mathcal P_{j-1}(Y),\qquad\text{or}\qquad
      M_j=\mathbb Rq+\eta\mathcal P_{j-2}(Y),\qquad 2\le j\le7.
\]
In the first case \(\eta\) has at least eight numerical support labels: the seven-dimensional band and its noninvariance require that many. In the second it has at least seven; otherwise degree five on its support would exhaust an invariant band. The local line \(\mathbb Rq\) is unique in the second case, because two invariant lines would make all of \(M_2\) invariant.

Write \(R\) for the physical support of \(M_7\), \(n=|R|\), and \(U_j,T_j\) for the restrictions of \(E_j,F_j\) on these actual rows. Then \(\dim U_6=n-7\). Every coordinate axis off \(R\) belongs to \(E_6\). At a weighted such axis, \(F_6,F_7\) vanish by the true \(bF_6\subset M_6,bF_7\subset M_7\). Its clock is thus a root of the original \(L_7\); its true scalar profile of degree at most six, normalized to one at its own clock, is the corresponding Gaussian cardinal by the real scalar pairing. Two weighted axes cannot share a clock (each scalar profile vanishes at the other row), and at distinct roots their actual earlier-later zero for an \(A\)-column contradicts the [fixed 42-role Gauss primitive gate](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md#3-a-nonlocal-generator-forces-too-many-joint-ghosts). This uses just their true grade-six lifts, not the terminal-one hypothesis of that earlier rank theorem.

Consequently at most one row off \(R\) has nonzero ordinary weight. The kernel \(K\) of the restriction of \(F_6\) to \(R\) is precisely the span of the coordinate axes off \(R\) of zero ordinary weight: inclusion in both directions follows from \(bF_6\subset M_6\) and the positive ordinary scalar Gram. In particular
\[
                 19-n\le\dim K\le4 .
\]
The upper bound is the outgoing three-detector Hermite bound \(\dim K\le f_7-3=4\) for this actual invariant subspace. Thus \(n\ge15\).

## 2. The true grade-five restriction

If \(M_2\) is cyclic, multiplying any \(E_5\) vector by \(\eta\) produces a member of \(M_7\), since \(\eta\) annihilates grade eleven. Thus \(U_5\) is either scalar \(\mathcal P_5\) or scalar \(\mathcal P_6\) on \(R\), with degrees read in either forward or reflected clock.

In the local-line case, multiplying an \(E_5\) vector by \(q\) yields a member of \(M_7\) supported only at the \(q\)-clock. The \(\eta\)-polynomial part vanishes because \(\eta\) has at least six distinct labels away from that clock, while its degree is at most five. Thus \(qE_5\subset\mathbb Rq\): all actual \(E_5\) profiles are constant over the physical support of \(q\). For an \(E_5\) vector \(v\), write \(\eta v=\alpha q+\eta p(Y)\) with \(\deg p\le5\). Taking the ordinary Euclidean product with \(q\) now gives \(\alpha=0\), since \(v\) is constant on its support and \(q\perp\eta\). Thus the \(\eta\)-live restriction is scalar of degree at most five even at the clock of \(q\). If the two supports overlap, the value of \(v\) is the same scalar evaluation at every \(q\)-entry (it agrees there on the overlap). If they are disjoint, the one extra constant on the \(q\)-support may be independent. The actual restrictions contain all scalar \(\mathcal P_5\) anyway. Therefore the only two possibilities are scalar \(\mathcal P_5\) on \(R\), or
\[
                   U_5=\mathcal P_5(c) +\mathbb R\mathbf1_{\operatorname{supp}q}
]
on \(R\) with disjoint supports, the latter sum direct.

These descriptions are of genuine restrictions. In particular an invariant subspace of any of the listed \(U_5\) lies entirely in the optional pole line. Indeed on the live \(\eta\)-clocks a nonzero polynomial subspace necessarily grows under clock multiplication by considering its highest-degree member. Evaluation through the needed next degree is injective there (at least eight labels in the cyclic case, at least seven in the local-line case). The optional line is a real physical single-clock constant slot, not an assumption on the layout of its rows.

## 3. The case f5=5 is excluded by the refunded single-head theorem

If \(f_5=5\), the true outgoing unit gain forces \(F_6=F_5+CF_5\) by Hermite, and \(E_6=E_5+CE_5\). In each of the descriptions in §2, the resulting \(U_6\) has dimension at most eight (one extra from clock multiplication). Thus \(n\le15\), hence \(n=15,\dim K=4,\dim T_6=2\). Since \(T_6=T_5+CT_5\) and \(f_5=5\), the dimension of \(T_5\) is one: dimension two would make it invariant, which is impossible by the same trace-rank identity and §2. It follows that \(K\subset F_5\), so
\[
          F_5=K+\mathbb Rw,qquad F_6=K+w\mathcal P_1(c),\qquad
          F_7=K+w\mathcal P_2(c).
\]
Subtract the values of \(w\) at the actual clean pure axes in \(K\) to make it vanish there. They are genuine grade-five single-row masks. This is precisely the [refunded grade-five single-head obstruction](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md) on the original physical chronology. Its scalar accuracy budget is available; there is no endpoint hypothesis. Contradiction.

## 4. The case f5=4, cyclic adjoint

Here \(f_4=3\), \(F_5=F_4+CF_4\), and \(F_5\) is noninvariant by its incoming unit gain, since the incoming grade-five Hermite requirement is two. Therefore \(E_6\) has at most one direction beyond \(E_5+CE_5\): the latter already has \(\mathcal P_6\) and at least five independent pure directions, against \(e_6=13\). The same bound holds for the extra pure direction beyond \(F_5+CF_5\).

If \(U_5=\mathcal P_5\), then \(U_6\) has dimension at most eight, so \(n=15\) and its dimension eight requires an extra direction outside the scalar \(\mathcal P_6\) on \(R\). The extra direction can be chosen pure since all of the grade-six scalar space is already in the clock step. If \(T_5\ne0\), its polynomial trace grows under clock, and the independent extra pure direction gives \(\dim T_6\ge3\); but \(n=15\) forces \(\dim K=4\) and \(\dim T_6=2\). Hence \(F_5=K\), invariant despite its incoming unit gain.

If \(U_5=\mathcal P_6\), then \(U_6\) has dimension at most nine and \(n=15\) or sixteen. The pure \(T_5\) includes a degree-six polynomial (the scalar part of \(E_5\) reaches only five). Its clock exit contributes at least one to \(T_6\). At \(n=15\), \(T_6\) has dimension two as above. At \(n=16\), an additional direction outside scalar \(\mathcal P_7\) is required in \(U_6\), and is pure; thus \(\dim T_6\ge\dim T_5+2\), while \(K\) has dimension at least three and \(\dim T_6\le3\). In both cases \(T_5\) is exactly a degree-six line. Any nonzero \(F_4\) restriction in this line would multiply out of it, contradicting \(CF_4\subset F_5\). Thus \(F_4\) is precisely the three-dimensional clean kernel of \(F_5\). Its clock multiple is still clean in \(F_5\), so it is invariant. This contradicts its outgoing unit gain. This completes the cyclic branch.

## 5. The case f5=4, local adjoint line

The same one-extra-direction bound from §4 applies. If \(U_5\) is scalar \(\mathcal P_5\) on \(R\), then the first paragraph of the cyclic elimination applies without change: \(n=15\) needs a new direction outside scalar \(\mathcal P_6\), and this forces \(F_5=K\) invariant. Thus the only remaining case has disjoint \(q,\eta\) support and a genuine independent pole slot in \(U_5\). Its clock enlargement has dimension eight. Therefore \(n=15\) or sixteen.

At \(n=16\) the extra pure direction in \(U_6\) is genuinely outside the clock enlargement, so \(\dim T_6\ge\dim(T_5+CT_5)+1\). The trace \(T_5\ne0\) because the pole slot is present in \(U_5\) and is not supplied by scalar \(\mathcal P_5\). The dimension \(\dim T_6\le3\) then forces \(\dim T_5=1\): if it were two, it would have to be invariant, but every invariant trace lies in the single pole line.
* If \(\dim K=3\), then \(\dim T_6=3\). The actual \(F_4\) cannot have zero trace, or else \(F_4=K\) contradicts its outgoing unit gain. Thus its trace spans the \(T_5\) line and \(CF_4\subset F_5\) makes that line invariant. This leaves at most two trace directions in \(F_6\), since even after the clock step there is only one extra pure direction. Contradiction.
* If \(\dim K=4\), then \(\dim T_6=2\), so the \(T_5\) line is invariant by the extra-direction inequality. It is the pole line itself. Subtracting the clean pure axes in \(K\) from an actual pure lift of this line gives the literal indicator of the physical \(q\)-support in \(F_6\). Together with \(K\) this is an invariant five-dimensional subspace, exceeding the Hermite cap.

At \(n=15\), \(\dim K=4,\dim T_6=2\). Again \(T_5\ne0\) from the pole slot; if it had dimension two it would be invariant, impossible. If \(F_4\) had zero trace it would equal the dimension-three clean kernel of \(F_5\), which would be invariant since \(CF_4\subset F_5\). Thus a nonzero trace of \(F_4\) makes the \(T_5\) line invariant, forcing the same pole indicator. Its invariant span with the four clean axes contradicts the cap. This exhausts the local-line case and proves the theorem.

## Replay

The exact modes check the finite clean rank allocations and trace budget. They pin the separate Gauss primitive and chronological obstructions rather than treating a rank count as a proof of those inputs. The argument is mathematical; there is no new whole-tableau Lean theorem. The unrestricted real interval is still \(20\) to \(21\).
