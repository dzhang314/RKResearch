# M4-double live core-free: complete forward invariant rank-two exclusion

**Scoped theorem.** There is no real ordinary lower-triangular width-twenty order-fourteen tableau in the original rank tuple
\[
                       (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, and maximal forward invariant rank two.

The [full-refund completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-full-refund-complete/README.md) and [missing-refund fifth-rank-four completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-missing-refund-fifth-rank-four-complete/README.md) leave only a genuine visible fourth with \(f_5=3,\ U\not\subset F_5\) and two nonterminal weighted cleans. The [complete predecessor cap](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-visible-clean-five-six/README.md) and the [regular five-predecessor](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-complete/README.md) and [singular five-predecessor](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-singular-clean-five-complete/README.md) exclusions leave exactly six earlier retained dirties at the proper clean. We now exclude that last predecessor count for every regular and singular profile.

The additional observation is simple: six live dirty predecessors followed by a live-base, zero-head, nonzero-diagonal proper clean cannot have the sixth dirty explicit. Its one-row barycentric recurrence is incompatible with the affine reweight supplied by the actual clean's exact scalar primitive row, including all possible resonances. It follows that a genuine compensated cut input zero at the first five dirties is zero also at sixth; that final matching input gives the short downstream contradiction in every role.

Other forward invariant ranks, zero-pool cases, different reverse cores and rank tuples remain separate. No unrestricted stage-count increase is asserted.

## 1. The six-predecessor exact reweight lemma

Use the true numerical causal projection \(T=\pi AE,\ \beta=\pi\mathbf1,\ g=\pi h,\ C\) of the original chart. Nonzero bases are normalized one, with a possible zero-base residual retaining nonzero head. The genuine full numerical laws in the remaining rank-two bank are
\[
       T(\beta p)-\beta Jp\in g\mathcal P_4\quad(\deg p\le6),
               \qquad T(g\mathcal P_3)\subset g\mathcal P_4,
                         \qquad Jp(x)=\int_0^x p(t)\,dt .
\tag{1}
\]
These hold even without a cubic full grade-five law, by original \(U\subset F_6\) and \(AU\subset F_7\). The literal first origin has scalar base one, head zero and clock zero. The complete predecessor cap ensures that the next six retained dirty rows preceding the proper clean have distinct clocks, all live heads. At the actual proper clean its scalar base is one, head zero, clock \(r\ne0\), and diagonal
\(\delta=J(xP)(r)/(rP(r))\ne0\), by the undivided true grade-six localized clean vector and exact role guards. There is no other retained nonterminal clean before it besides literal origin. Some earlier dirty slots may share a clock with a clean, but their six dirty clocks are pairwise distinct and their actual physical rows are kept separate.

Suppose the actual sixth retained dirty row is explicit, with its clock denoted \(d\), and the preceding five dirty clocks \(t_1,\ldots,t_5\). Write \(V_6=(x-d)V_5\), where \(V_5\) is the monic hull of those first five, and include \(t_6=d\). Use the actual unnormalized moments
\[
                       n_k=\sum_{i=1}^6
                               \frac{\beta_i t_i^{k+1}}{g_i V_6'(t_i)} .
\tag{2}
\]
A head-only selected row contributes zero scalar weight, and a numeric-zero dirty clock also contributes zero; all other base-live clocks give nonzero weights. In every stipulated regular/singular role at least four selected dirty clocks carry nonzero such weights (at most one head-only and at most one numeric zero). Thus \(n_1,\ldots,n_6\) cannot all vanish by Vandermonde on these distinct nonzero support nodes; multiplying their nonzero weights once by the nonzero clocks does not destroy the support.

The true barycentric row \(\ell_6(v)=\sum_i v_i/[g_i V_6'(t_i)]\) annihilates \(g\mathcal P_4\). Because the sixth dirty is **before** the proper clean and actual explicit, the row \(\ell_6T\) is supported only on the first five dirty slots and the earlier literal origin. Its restriction to those first five dirties annihilates \(g\mathcal P_3\) by (1), hence equals \(\vartheta\ell_5\) on them by the one-dimensional marked Vandermonde nullspace. Here \(\ell_5\) is their own true barycentric row. The literal origin term is immaterial on positive scalar powers. Test the full scalar primitive law in (1) on \(x^k,\ 1\le k\le6\). The hull relation between \(V_5,V_6\) gives
\[
                  n_k/(k+1)=\vartheta(n_k-d n_{k-1}),
                                      \qquad 1\le k\le6 .
\tag{3}
\]
This is a one-row recurrence with no proper-clean term, precisely because the proper clean is later than all six selected dirties. If \(\vartheta=0\), all \(n_1,\ldots,n_6\) are zero, contradicting the support guard above. Thus \(\vartheta\ne0\).

Next use the actual proper-clean row, which follows these six live dirty inputs. Its annihilation of \(g\mathcal P_3\) by (1) and zero head gives, with its six actual dirty tap coefficients \(a_i\),
\[
                            a_i g_i=\frac{\alpha+\xi t_i}{V_6'(t_i)}
\tag{4}
\]
for a genuine affine polynomial \(\alpha+\xi x\), by the two-dimensional marked Vandermonde nullspace. The clean row is exact on \(\beta p\) for scalar \(\deg p\le6\), by its zero head. Test \(p=x^{k+1},\ 0\le k\le5\). The literal origin contributes zero, its actual own diagonal contributes \(\delta r^{k+1}\), and the earlier actual scalar bases are as in (2). Thus (4) gives
\[
                \alpha n_k+\xi n_{k+1}
                          =\frac{r^{k+2}}{k+2}-\delta r^{k+1},
                                       \qquad 0\le k\le5 .
\tag{5}
\]
This is a genuine affine reweight of the six selected-head moment sequence. It includes a zero scalar contribution at any actual head-only dirty, and does not assign an ordinary weight to such a row.

We show (3),(5) are incompatible, without any nonresonance or nonzero dirty-clock scaling assumption. Divide by powers of the nonzero clean clock \(r\), put
\[
     m_k=n_k/r^k,\quad s=1/\vartheta,\quad z=d/r,\quad q=\delta/r,\quad
                          a=\alpha/r^2,\quad b=\xi/r .
\]
Thus \(s,q\ne0\), but \(z\) is unrestricted. The equations become
\[
 \begin{aligned}
       (k+1-s)m_k&=(k+1)z m_{k-1},&&1\le k\le6,\\
           a m_k+b m_{k+1}&=1/(k+2)-q,&&0\le k\le5 .
 \end{aligned}
\tag{6}
\]
Let \(u=k+2\) in the second row and \(F(u)=(a+bz)u-as\). Multiplying that row by \(u-s\) and using the applicable first-row equation gives the exact identity at those six indices
\[
                     (u-s)\left(\frac1u-q\right)=F(u)m_{u-2},
                                            \qquad u=2,\ldots,7 .
\tag{7}
\]
The polynomial \(F\) is not identically zero: otherwise (7) would force \((u-s)(1/u-q)=0\) at all six distinct indices, impossible since each factor has at most one zero there. Its degree is either zero or one.

Combine consecutive equations of (7) for \(u,u+1\) (for \(u=2,\ldots,6\)), using \((u-s)m_{u-1}=u z m_{u-2}\) from (6). At every such \(u\) other than a possible single resonance \(u=s\), cancellation of \(u-s\) gives
\[
       (u+1-s)(1-q(u+1))F(u)
                        = z (u+1)(1-qu)F(u+1).
\tag{8}
\]
There are at least four distinct paid values \(u\), and both sides are polynomials of degree at most three. Hence (8) is a polynomial identity. There is no division by a possibly vanishing \(1/u-q\) or value of \(F\), and the possible resonance did not exceed the root budget.

Since \(q\ne0\) and \(F\ne0\), compare the highest degree coefficients in (8). The left leading coefficient is nonzero and equals the right without its factor \(z\), so \(z=1\). In particular a numerical-zero \(d\) was not implicitly excluded before the comparison.

Write \(c=1/q\ne0\). If \(F\) is affine nonconstant, let its unique root be \(v\). The multisets of roots of the two sides of (8), with \(z=1\), are now
\[
                  \{s-1,c-1,v\}\quad\text{and}\quad\{-1,c,v-1\}.
\]
Equality of the sums gives \(s=0\), contradiction. This coefficient comparison includes multiple or coincident roots. If \(F\) is a nonzero constant, the root multisets are \(\{s-1,c-1\}\) and \(\{-1,c\}\); their sums give \(s=1\), and their products then give \(0=-c\), contradiction again. These are all possibilities for \(F\).

This proves that the sixth earlier retained dirty **cannot be explicit**. The lemma used only full quartic scalar/marked laws, actual causal six-head prefix, and exact scalar row at the following zero-head nonzero-diagonal clean. It covers simultaneously every regular and singular profile, arbitrary scalar moment resonances and a head-only selected row.

## 2. A true cut matching all six earlier dirty rows

In the remaining \(f_5=3\) chart, genuine visible \(f\in F_4\) has projected image \(gR(C)\), \(R\in\mathcal P_1\setminus0\), and \(F_5=\operatorname{span}(u_0,f,Cf)\) with \(F_3=\mathbb R u_0\subset U\). Here \(R\) is proportional to \(L\) in the regular profile (normalize \(g\) so \(R=L\)); the singular roles are those of the complete predecessor cap. For actual grade-five compensated parameters \(p\in x\mathcal P_4,\ A_1\in\mathcal P_1\), its true numerical input
\[
                              Y=\beta p+gR(C)A_1(C)
\]
has a first primitive discrepancy cubic on the true combined linear cut \(\ell(p,A_1)=0\) (the quartic coefficient of its full primitive image). On the cut \(DY=(CT-TC-T^2)Y\in g\mathcal P_4\), by (1) and \(xJ-Jx=J^2\).

There are seven compensated parameters. Imposing zero input values on the first five retained dirty rows and the actual one linear cut leaves a nonzero pair. Its scalar \(p\ne0\): among these first five dirty labels there are at least three normal live dirty heads (at most two anomalous peers in the full preceding dispatch), with nonzero \(g_iR(c_i)\) there by their true normal profile. If \(p=0\), their zero inputs force the affine \(A_1=0\). The literal origin input is zero. The actual zero inputs/outputs on the first five distinct live heads make the quartic commutator \(DY\) zero identically.

If \(Y\) were nonzero at the sixth dirty, it would be its first nonzero retained input, so its zero commutator would force its actual diagonal zero. That is impossible by §1. Hence this nonzero true cut pair must match **all six** earlier dirty heads.

At the ensuing proper clean, \(DY\) is zero and the literal first-current expression is \(-\delta^2p(r)\). Thus \(p(r)=0\) since \(\delta\ne0\), and the actual zero inputs/outputs through clean give exact scalar primitives
\[
                              Jp(r)=J(xp)(r)=0.
\]
As before, \(H=J^2p=xJp-J(xp)\) is nonzero of degree at most seven with triple roots at both distinct zero and \(r\); write
\[
                             H=B^3T_1,\qquad B=x(x-r),\quad \deg T_1\le1 .
\tag{9}
\]
This is a genuine matching cut with actual scalar clean zeros; it has been earned by the impossibility of sixth's explicitness, not by guessing a matched missing clock.

## 3. Regular profile: seven-label endpoint contradiction

In the regular reflected factor case the actual dirty head is \(g=P/L^2\) and \(R=L\) by normalization, with \(P=D/(x-r)\). The true compensated numerator \(N=Lp+P A_1\) is polynomial of degree at most six; it is nonzero by regular coprimality and anchored scalar degree (if \(L\) affine, zero \(N\) would force \(A_1\) proportional \(L\) and scalar \(p\) proportional to \(P\) vanishing at zero; if \(L\) constant, \(A_1(0)=0\) would make nonzero scalar degree six). Its six distinct earlier dirty roots then make \(N\) proportional to their monic hull \(V_6\). All fifteen retained dirties are distinct and base-live by the true regular census, so the next ensuing actual new dirty label \(t\) has nonzero \(Y=N(t)/L(t)\); its actual diagonal is zero by the previously earned \(DY=0\). Actual \(TY,T(CY)\) outputs vanish through all seven dirty labels and proper clean.

All seven heads are live: if the new head were dead, its clock would be a complementary root of \(P\) away from zero and \(r\); the actual two scalar primitive zeros would give an extra double root of the nonzero \(H\) in (9), impossible. The same seven-label endpoint argument of the earlier paid-cut proof applies, now with its true monic-hull numerator earned by §2. We give the short polynomial finish together with the singular zero-total role in §5 below. No matched form of \(\ell\) is needed, so this includes arbitrary literal missing-mask cuts.

## 4. Singular nonzero-total triple: too many roots of the normal numerator

The complete singular pole census and subsequent first-primitive comparison exclude exact physical quartic profile \(f=Z\) for both mask counts, as well as all pure pole discrepancy. Here \(L=x-\rho,\ Z=P/L\) of degree four, with \(Z(0),Z(r)\ne0\). The remaining singular nonzero-total triple at \(\rho\) has its ordinary-weighted dead peer after the proper clean, and both physical ordinary-zero pair members before. Their retained pole coordinate is live, head-only if their pair signed pool \(\alpha=0\), otherwise base-live with visible pooled mean \((\omega/\alpha)Z(\rho)\), where total signed pool \(\omega\ne0\). The true projected mark \(R(\rho)\ne0\).

The actual cut on \(p,A_1\) has equation \(p(\rho)+f_{\rm omitted} A_1(\rho)=0\): the missing invariant direction at \(\rho\), earliest omitted physical member, and \(Q\)-commutation pay this evaluation form exactly, as in the earlier singular five-predecessor proof, §2. Its scalar coefficient is nonzero because the omitted coordinate of \(Q\mathbf1\) is one and the one-dimensional missing invariant direction is detected by the nonzero quartic functional. The actual zero input at the earlier retained pole then gives
\[
                              p(\rho)=A_1(\rho)=0.
\tag{10}
\]
If head-only, the zero input makes \(A_1(\rho)=0\) directly, since \(g_\rho R(\rho)\ne0\), and the cut makes \(p(\rho)=0\). If base-live, its zero input uses the signed pooled mean of the two original physical \(f\)-values. Those values differ by the true variance identity in this nonzero-total role; neither signed weight is zero and their pool is nonzero, so the mean differs from the omitted first value. Subtracting the actual input equation from the true cut gives \(A_1(\rho)=0\), then \(p(\rho)=0\). No division by the singular \(L(\rho)\) is used.

On every normal dirty label, its true input is
\[
                               N=p+Z A_1,\qquad \deg N\le5 .
\tag{11}
\]
If \(R\) is coprime to \(P\), the six retained predecessors comprise the earlier pole coordinate and five distinct normal dirties. Thus \(N\) already has five distinct normal roots, and (10) gives the sixth distinct root at \(\rho\). If \(R\) shares a root \(\eta\ne\rho\) of \(P\), the six earlier retained dirties comprise four normal labels, the earlier pole, and the earlier base-live anomalous peer at \(\eta\) from the shared-root cap. By (10), \(N(\rho)=0\); at \(\eta\) its actual mark \(gR\) is zero, so its actual input zero implies \(p(\eta)=0\), and \(Z(\eta)=0\) gives \(N(\eta)=0\). Thus again \(N\) has six distinct roots.

Both cases force \(N=0\) identically by degree at most five. Then \(p=-Z A_1\), and \(p(0)=p(r)=0\) with \(Z(0),Z(r)\ne0\) force the affine \(A_1=0\), hence \(p=0\), contradiction to the original nonzero pair. Every remaining nonzero-total singular triple is impossible at six retained predecessors.

## 5. Singular zero-total split pole and the common seven-label endpoint

The only other singular roles are the outside-kernel opposite-pool pair and the zero-total-pool triple with nonzero ordinary-zero-pair signed pool. Their actual pole \(\rho\) has zero visible \(f\)-values, with \(R=L=x-\rho\). The two retained pole peers are base-live and strictly split the proper clean; the earlier one has live head. The six earlier retained dirty rows thus comprise five distinct normal labels and one earlier actual pole peer. All normal heads are \(g=Z/L\), all base-live; no other head-only residual or same-clock dirty pair occurs off the pole, as paid in the common cap.

The actual matching cut of §2 is zero at the earlier pole, whose mark vanishes because \(R(\rho)=0\), so
\[
                                    p(\rho)=0 .
\tag{12}
\]
Its actual normal numerator \(N=p+Z A_1\) is nonzero of degree at most five, for otherwise its endpoint zeros would force both \(p,A_1=0\). Its five distinct earlier normal zero inputs make it proportional to their monic hull \(V_5\). After the proper clean the later anomalous pole peer cannot intervene before the first nonzero normal: its actual input is also zero by (12), and if all preceding inputs are zero the two actual primitive outputs at this peer vanish. Together with their earlier same-clock zero outputs and full local trace, this forces \(Jp(\rho)=J(xp)(\rho)=0\), giving an extra double root of \(H\) in (9) at a third distinct proper label, impossible. Therefore the first ensuing retained dirty is a new distinct normal label \(t\). Its numerator \(N(t)\ne0\), so the actual diagonal is zero by the zero commutator. This pays zero actual \(TY,T(CY)\) outputs through all seven selected dirty labels, namely six normal dirty labels and the earlier pole. All normal heads are live (a new dead normal head would give the same extra double root as above); at the earlier selected pole its head was already live and base one.

We can now use a single elementary endpoint calculation for this singular role and the regular case of §3. At all seven selected dirty labels in either role, the actual scalar/marked primitive equations give
\[
                            H'=-gQ_3,\qquad H=-gQ_4,
                             \quad \deg Q_3\le3,\ \deg Q_4\le4 .
\]
The cubic first multiplier is paid by the actual cut, and the quartic for \(H=xJp-J(xp)\) by the full clocked law. All selected dirty bases are one, and all heads live. Write \(H=B^3 T_1,\ H'=B^2 Q_*,\ Q_*=3B'T_1+BT_1'\) as in (9). The polynomial \(BT_1 Q_3-Q_* Q_4\) of degree at most six vanishes at all seven selected dirty labels by these actual zero outputs, including the singular earlier pole without normal division. At an endpoint label even both multipliers vanish, because its actual scalar primitives are zero and its head live. Thus the polynomial is identically zero. At either endpoint \(e=0,r\), \(Q_*\) has the same vanishing order as \(T_1\): if \(T_1=(x-e)^k u(x)\), its leading local term is \((3+k)B'(e)u(e)\) times that power, nonzero. The identity therefore earns
\[
              Q_4=B L_2,\qquad \deg L_2\le2,\qquad T_1 Q_3=Q_* L_2 .
\]
At any head-live endpoint dirty label, \(Q_3(e)=0\) and equal orders also give \(L_2(e)=0\). At every nonendpoint label use the actual \(H=-gQ_4\) to get \(B^2T_1+gL_2=0\).

In the regular case, all seven are normal with \(g=P/L^2\); the resulting polynomial \(L^2 B^2T_1+P L_2\), degree at most seven, vanishes at all seven distinct labels, and hence
\[
                         L^2 B^2T_1+P L_2=\gamma(x-t)N ,
           \qquad N=Lp+P A_1\ \text{proportional to the six-zero hull}.
\]
Here the actual first nonzero dirty is \(t\) after six earlier zeros. At endpoints \(0,r\) the original numerator relation gives \(N=P A_1\) since \(p=0\) there; both \(P\)-values are nonzero. Thus \(L_2=\gamma(x-t)A_1+\eta B\). Substitute, cancel the common term and divide by \(B\) (with true \(p/B\)):
\[
                         L^2 B T_1+\eta P=\gamma(x-t)Lp/B .
\]
If \(L\) is constant, degree gives \(\eta=0\) because the first term has degree at most three, the right side at most four, and \(\deg P=5\). If \(L\) is affine, evaluate at its regular root (where \(P\ne0\)) to get \(\eta=0\) again, including possible endpoint roots because \(p/B\) is polynomial. Undo division and cancel the nonzero polynomial \(L\). The result is
\[
                              L B^2 T_1=\gamma(x-t)p .
\tag{13}
\]

In the singular zero-total pole case there are six **normal** selected labels and one earlier pole. At the six normal labels \(g=Z/L\), paying the polynomial \(L B^2 T_1+Z L_2=0\). This normal polynomial has degree at most six and its six distinct normal roots are the five earlier roots of \(N=p+Z A_1\) and the last actual explicit normal \(t\). Thus
\[
                             L B^2 T_1+Z L_2=\gamma(x-t)N .
\]
No false seventh normal zero at the pole is used. At endpoints \(N=Z A_1\), \(Z(0),Z(r)\ne0\), so again \(L_2=\gamma(x-t)A_1+\eta B\). Substitution and division by \(B\) give
\[
                           L B T_1+\eta Z=\gamma(x-t)p/B .
\]
Evaluate at the **actual earlier pole** \(\rho\), with \(L(\rho)=0,\ Z(\rho)\ne0,\ B(\rho)\ne0\) and the true zero \(p(\rho)=0\) from (12). Thus \(\eta=0\). Undo division to obtain the same identity (13).

In either role the left side of (13) is nonzero, with order at least \(2+\operatorname{ord}_e T_1\) at both distinct endpoints \(e=0,r\) (additional zeros of \(L\) do not hurt). Its factor \(p=H''\) on the right has order exactly \(1+\operatorname{ord}_e T_1\) at those endpoints, by the genuine \(H=B^3T_1\). Therefore the extra affine factor \(x-t\) would have to vanish at both zero and \(r\), impossible. This closes the regular and singular zero-total roles.

## 6. Complete rank-two dispatch

By §1 the actual six earlier dirty heads at the proper clean cannot have sixth explicit, so §2 earns a genuine degree-five cut input matching all six, without any hypothesis that the missing scalar cut clock appears early or that the full cubic law holds. Sections 3–5 exclude that input in every remaining regular/singular physical profile.

The previously excluded viable predecessor counts five and the cap five-to-six ensure that the remaining \(f_5=3,\ U\not\subset F_5\) visible-fourth chart is now entirely impossible. The prior missing-refund fifth-rank-four result covers the only other missing-refund rank (since \(F_5\cap U=F_3\) and \(\pi F_5\subset g\mathcal P_2\)), and the prior full-refund proof covers \(U\subset F_5\). This exhausts all forward invariant rank two under the present original \(C(2)\) live/core-free M4-double tuple. No claim is made about rank zero/one, zero-pools, non-\(C(2)\), other reverse invariant cores or unrestricted width-twenty lower bounds.

## Replay

The new six-predecessor reweight lemma and its chronological implications are elementary exact polynomial/linear-algebra deductions, with all resonances handled without unguarded divisions. The previous complete predecessor, finite-role five-predecessor and physical profile calculations are pinned by the directly complete missing-rank and singular-five parent manifests. The shared verifier checks the direct endpoint manifests and all entries; their full transitive exact arithmetic may be replayed independently. No duplicate arithmetic script or new Lean-native whole-tableau certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
