# A terminal-one rank-nineteen candidate cannot have its terminal axis at grade eleven

**Necessary condition.** In an original real ordinary lower triangular 20-stage order-14 tableau with
\[
                   (e_6,e_7,e_{11})=(13,14,19),\qquad c_s=1 ,
\]
the physical terminal axis does not belong to \(E_{11}\). The original leading defects \(D_1,D_2\) are both zero: \(D_1\) because the ordinary grade-twelve space is full by the [previous theorem](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md), and \(D_2\) because the sole missing grade-eleven adjoint has a nonzero terminal coefficient while the actual \(D_2\) has terminal zero. This rules out the terminal-marked family in these ranks, not the remaining unmarked family or width twenty in general.

Use grade equal to tree order minus one, the actual numerical and pure spaces \(E_j,F_j\), and \(C\) for the physical clock. The original real scalar and pure rank argument gives \(f_6=6,f_7=7\) and \(L_7(c)\in F_7\), with the shifted Legendre polynomial \(L_7(1)=1\). Outgoing Hermite and the unit gain give \(F_7=F_6+CF_6\), so some true \(F_6\) value at the terminal is nonzero. Therefore \(\mathbf e_s\notin E_7\) by the paid \(6+7=13\) pairings and the nonzero terminal weight. In particular \(\mathbf e_s\notin E_6\). The same pure rank argument gives \(f_5=4\) or 5, and in the first case \(f_4=3\).

## 1. The actual terminal-zero adjoint flag

For contradiction suppose \(\mathbf e_s\in E_{11}\). Use the [terminal-one second-defect normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) if needed. It preserves the original grades through twelve and the full order, gives \(D_1=D_2=0\) and \(A\mathbf e_s=0\), and keeps the abscissae and ordinary weights. The terminal co-mark is not assumed for any grade below eleven.

Write \(M_j^0=(\operatorname{Ann}E_{13-j})\cap\{z_s=0\}\). Its true clock and adjoint advances preserve the terminal zero, and all actual scalar defects are terminal-zero in this representative. The earned perpendicularity of the one-dimensional \(M_2\) to the terminal, and the absence of that terminal axis in \(E_7,E_6\), give
\[
                        \dim M_2^0=1,\quad\dim M_6^0=5,\quad\dim M_7^0=6 .
\]
With \(D_2=0\) but \(D_3\ne0\) genuinely in \(M_3^0\), no step from \(M_2^0\) to \(M_7^0\) can stall: exactly as in the [original no-plateau argument](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md), an equal step would give an invariant signed space containing both defects and killing summation, making the causal proper diagonal both half and one third of its clock in the same-clock quotient. Thus every intervening gain is one. The [single-exit noninvariance tests](../dirk14-width-twenty-deficient-twelfth-forces-c2/README.md#1-an-invariant-adjoint-space-cannot-have-the-following-single-exit) apply to these terminal-zero spaces. The inputs still are the exact scalar moments, actual clock/adjoint advances, and genuine defects in the stated spaces. In fact the original terminal coordinate is preserved in any causal projection within those terminal-zero arguments. With a nonzero generator \(q\) of \(M_2^0\), this yields
\[
                   M_j^0=q\mathcal P_{j-2}(1-c),\qquad 2\le j\le7,
qquad #\{c_i:q_i\ne0\}\ge6.
\]
The generator is not the normalized zero \(D_2\). In particular \(q\) kills \(E_{11}\). From true products of grades five and six, \(qE_5\subset M_7^0\). Thus on the actual \(q\)-live rows all \(E_5\) profiles are scalar of degree at most five.

Let \(P\) remove the actual terminal coordinate as a linear test only. The annihilators of \(P E_7,\ldots,P E_{11}\) are exactly the indicated terminal-zero spaces without their terminal coordinate. Their dimensions prove that each projected gain is one; their noninvariance gives
\[
                P E_{j+1}=P E_j+CP E_j,\qquad 7\le j\le10 ,
\]
with \(C\) on the retained rows in that display. At the step from grade six to seven this equality already follows from the actual \(E_7=E_6+CE_6\). Thus a stage relation supported on a single clock and killing \(P E_6\) would be in \(M_2^0=\mathbb Rq\), impossible unless zero. This is a statement about restrictions, not a claim to physical trimming.

## 2. Every clean lift except possibly one gives an invariant pure direction

Put \(S=\{i<s:q_i\ne0\}\), \(n=|S|\). By \(\operatorname{Ann}P E_6=q\mathcal P_5(1-c)\), every other nonterminal coordinate axis in the projected space has a unique actual lift
\[
                      v_i=\mathbf e_i+\gamma_i\mathbf e_s\in E_6 ,
                         \qquad i\notin S,\ i<s ,
\]
unique because \(\mathbf e_s\notin E_6\). The two true pairings of \(b f\) and \(b C f\) against this lift, \(f\in F_6\), give
\[
       b_i f_i+\gamma_i b_s f_s=0,qquad
       c_i b_i f_i+\gamma_i b_s f_s=0 .
\]
Some \(f_s\) is nonzero. Hence \(\gamma_i=0\) if \(b_i=0\) or \(c_i\ne1\). A weight-zero axis is pure by the ordinary scalar Gram. If \(c_i=1\), test the actual scalar lift of \(v_i\) against \(b(1-c)\mathcal P_6(c)\). Both nonzero coordinates of the lift have clock one and the pure part has its weighted tests by total grade thirteen, so the positive \((1-x)\)-Gram forces its scalar polynomial zero. This lift is itself pure, with \(\gamma_i=-b_i/b_s\). In both cases the pure lift is supported at a single clock and is an invariant direction.

Every remaining lift (with \(b_i\ne0\) and \(c_i\ne1\)) is a true coordinate axis in \(E_6\). The actual pure pairings give zero \(F_6,F_7\) values there, and \(L_7(c_i)=0\). Its scalar lift is the fixed Gauss cardinal, as in the [previous 42-role primitive check](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md#3-a-nonlocal-generator-forces-too-many-joint-ghosts). In particular two different such axes cannot share their clock or have distinct clocks with a forbidden earlier-later primitive. There is at most one such index.

There are consequently at least \(18-n\) independent invariant pure directions, with independence visible on the retained axes. The outgoing three-detector cap is \(f_7-3=4\). Hence \(n\ge14\).

## 3. The fifth pure rank cannot supply this many live rows

The rank of the restriction of \(P E_6\) on \(S\) is \(n-6\), since its annihilator is the genuine six-dimensional flag supported just there.

If \(f_5=5\), then \(F_6=F_5+CF_5\) by the unit outgoing rank and Hermite. Thus \(E_6=E_5+CE_5\). Its restricted rank is at most seven on \(S\), for all grade-five profiles there are scalar of degree at most five. This forces \(n\le13\), impossible.

If \(f_5=4\), the incoming Hermite test at its unit gain from \(f_4=3\) rules out invariance of \(F_5\). Hence \(E_6\) has at most one direction in addition to \(E_5+CE_5\). This bounds the restricted rank by eight and forces \(n=14\), with a genuinely independent pure profile outside scalar degree six. Each clock on \(S\) has at most two physical live rows: its possible restricted profiles on that clock are constant plus the single extra direction, and a local relation beyond them would be in \(M_2^0\), forbidden. Thus there are at least seven numerical live clocks. Any nonzero scalar polynomial trace of \(F_5\) on \(S\) would increase by at least one under clock multiplication, injective through degree six on those labels. Adding the genuinely new pure profile would then give at least three independent \(F_6\) traces. But among the five clean nonterminal coordinates there are at least four independent invariant pure lifts, so the pure trace rank is at most two. Hence \(F_5\) has zero trace on \(S\).

In fact the kernel of this pure grade-six trace is exactly the span of the four invariant clean lifts: there is exactly one remaining proper weighted clean axis by the dimension cap, and every \(f\in F_6\) vanishes at that axis by its actual pure pairing with the axis. Thus \(F_5\) equals that invariant four-dimensional space, contradicting its incoming unit Hermite gain. Both values of \(f_5\) are impossible.

The normalized proof preserves the actual marked premise before and after the optional correction. The surviving original case therefore has \(\mathbf e_s\notin E_{11}\); its actual original \(M_2\) line has nonzero terminal value. The original \(D_1=0\) gives \(A\mathbf e_s=0\) because \(c_s=1,b_s\ne0\); hence \(D_2\) has terminal zero and is itself zero. This last conclusion is an original identity, not just the chosen representative.

## Replay

Both exact modes pin the lower-grade obstructions and check the rank allocations/clean-lift implications. The written mathematical argument supplies the true grades, the support of the lifted axes, and the positivity. No Lean-native whole-tableau theorem or new unrestricted stage floor is claimed.
