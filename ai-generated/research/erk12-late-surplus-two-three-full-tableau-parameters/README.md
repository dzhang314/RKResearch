# The whole aligned two/three tableau has at most three residual parameters

**Theorem.** Consider a real nineteen-stage order-twelve explicit tableau in the [aligned, late-surplus, full-spread one-adjoint-escape case with head lengths \((2,3)\)](../erk12-late-surplus-two-three-no-early-clean-terminal/README.md#which-tableau-hypotheses-are-used). Fix \(c_2\ne0\). Choose one of the finitely many candidate ordered abscissa strings through 17 and specify the clean or dirty status of the remaining nonterminal stages. There are only finitely many choices for \(c_{18}\), and \(c_{19}=1\). On each resulting discrete layout all the coefficients of the **original** \(A,\mathbf b\) are rational functions of the clocks and **at most three further real scalars**. The denominator and branch conditions used in the reconstruction below are necessary for an actual tableau.

Thus a nineteen-stage feasibility search on this chart can be reduced to finitely many rational systems in at most four real parameters including \(c_2\). This is an upper bound on remaining parameters, not a dimension equality: a reconstructed candidate must still satisfy the original rooted-tree equations. We do not fix these scalars to convenient values, assume the entire tableau algebraic, or exclude nineteen stages.

## 1. The clock grid determines the sums of both backwards score vectors

We use the actual compensated score \(\mathbf B\) and its normalized backward weight vector \(\mathbf g\) as in the [original reverse measurements](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md). They are indexed here in *physical forward* order. Set
\[
 u\coloneqq c_{17},\quad v\coloneqq c_{15}=c_{16}=2u-1,\quad
 d\coloneqq1-u,\quad e\coloneqq1-c_{18},\quad
 y_i\coloneqq(1-c_i)/d,\quad N_{ij}\coloneqq A_{ji}/d .              \tag{1}
\]
Both \(d,e\ne0\): the half has nonzero reflected clock, and the original aligned hypothesis \((\mathbf b^\top\!A)_{18}=b_{18}(1-c_{18})\ne0\) gives the second assertion. To keep the two scalings distinct, write
\[
 \mathbf h\coloneqq
 e^{-2}\!\left[A^\top(I-C)\mathbf b-\tfrac12(I-C)^2\mathbf b\right],
 \qquad \mathbf B\coloneqq\mathbf b+2\mathbf h,\qquad
 \mathbf g\coloneqq (e/d^2)A^\top\mathbf h.                           \tag{2}
\]
Indeed, with the original second-defect clock rescaled to one the first advance is \(A^\top\mathbf h/e\); the final [half-clock scaling](../erk12-nineteen-late-surplus-neutral-three-complete/README.md#1-genuine-rows-and-the-two-new-ordinary-clocks) divides this advance by \((d/e)^2\), without changing \(\mathbf B\). The original results give \(h_{18}\ne0,\ h_{19}=0,\ B_{18}=g_{18}=g_{19}=0,\ B_{19}=b_{19}=1/42\). Also \(\mathbf h\) is supported at clock \(c_{18}\) and annihilates all tree vectors through grade nine. Grade is tree order minus one.

The [coprimality](../erk12-late-surplus-two-three-coprimality/README.md) and [status census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) give precisely sixteen classes among the eighteen nonterminal positions: eleven classes of clean stages at distinct clock values and five disjoint dirty statuses, each at one clock. A dirty and a clean stage at the same numerical clock are **different classes**. Every dirty class already has a representative through stage 8. The seven clean clocks through 12 are distinct from one another and from the four new clean labels \(c_{13},c_{14},u,v\). Stages 13,14,17 are clean. At both 15 and 16 the clock is \(v\); neither stage will be assumed clean without justification.

On each dirty class \(\mathbf B,\mathbf g,\mathbf h\) sum separately to zero, by the [ordinary-score carrier and indicator identities](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md) and the [original pooling proof](../erk12-late-surplus-two-three-pooled-reciprocal/README.md). The row \(\mathbf h\) also sums to zero on each clean class: it is localized at one clock, kills constants, has zero dirty sums, and \(h_{19}=0\). In particular stage 18 has an earlier member of its **own** class, since \(h_{18}\ne0\). Consequently \(c_{18}\) is one of the clocks through 17 even if \(c_2\) collides with another dirty clock. Both 15 and 16 cannot be dirty: otherwise 18 would be the only possible clean at \(v\), violating that same-class requirement.

Write \(H\) for the monic hull of the eleven nonterminal clean labels. For each label \(j\) let \(\omega_j,\gamma_j\) be the sums of \(B_i,g_i\) over its **clean** class. The following construction needs only the ordered clock grid, even if one early clean happens to be at \(1\):
\[
 \sum_j j^k\omega_j=\frac1{k+1}-\frac1{42}\quad(0\le k\le10),\qquad
 \sum_j j^k\gamma_j=0\quad(0\le k\le8).                             \tag{3}
\]
The first system follows from ordinary scalar order since \(\mathbf h\) has zero clock sums. It gives all \(\omega_j\) by an eleven-point Vandermonde system. The second follows from \(\mathbf g\in\operatorname{Ann}E_8\); its general solution is \(\gamma_j=\ell(j)/H'(j)\) with \(\ell\) affine, by polynomial interpolation. At \(i=13,14,17\) the class may have an additional representative only at 18, whose two scores are zero. Thus \(B_i=\omega_{c_i}\ne0\) and the [genuine measurements](../erk12-late-surplus-two-three-three-measured-ratios/README.md) give \(g_i=\gamma_{c_i}=y_i^2(y_i-2)B_i/4\). Two of these three distinct labels already determine \(\ell\), hence all the clean \(\gamma_j\). The third supplies a consistency check. The terminal \(1/42\) in (3) is removed just once, even when another stage has clock one.

## 2. No more than three free scalar entries of the score vectors

For the doubled rows put
\[
             \sigma\coloneqq B_{15}-g_{15}\ne0,\qquad
             \beta\coloneqq B_{15},\qquad
             \epsilon\coloneqq B_{16}=g_{16}\ne0.                     \tag{4}
\]
The inequalities are the original first exceptional and first measured doubled rows. The possible splits of the known clean pool at \(v\) are exhausted by the following cases. Stage 18 has \(B_{18}=g_{18}=0\), so contributes nothing even if it is clean there.

* If 15 is clean, \(\sigma=\omega_v-\gamma_v\ne0\). If 16 is clean as well then \(\beta=\omega_v-\epsilon\); otherwise \(\beta=\omega_v\). Only \(\epsilon\) remains free.
* If 15 is dirty, 16 is clean and \(\epsilon=\omega_v=\gamma_v\ne0\). The remaining entries are \(\beta,\sigma\). If \(\beta=0\), only \(\sigma\) is free.
* In the remaining case 15 is dirty and \(\beta\ne0\). Since the compensated row then has nonzero dirty support, the [carrier theorem](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md#1-localizing-the-actual-ordinary-row) forces the original ordinary row \(\mathbf b\) to be supported **entirely on clean stages**. Hence \(h_{15}=\beta/2\).

Once (4) is specified the entries of \(\mathbf B,\mathbf g\) are determined. Use the actual values just given on 13–19. In positions 1–12 there is exactly one representative per earlier clean or dirty class. Subtract the known later contributions from that class total to obtain the earlier entry. A class with no early representative simply gives a consistency check. In particular we never resolve an unknown split of two equal-status early donors by assuming those two scores equal.

The space of nonterminal \(\mathbf h\) with zero sum on each class has dimension \(18-16=2\). Two coordinates suffice: take all but one representative of each class and recover its remaining entry by the zero sum. Discard entries outside clock \(c_{18}\), retain \(h_{18}\ne0\), and set \(h_{19}=0\). In the third case above the dirty class of 15 has an earlier member, so one can take \(h_{15}\) as one of the two coordinates. Its prescribed value \(\beta/2\) leaves at most one further scalar for \(\mathbf h\). Thus the first two cases cost at most \(1+2\) parameters and the third at most \(2+1\); these are **actual score parameters**, not freely chosen unverified donor entries. Finally \(\mathbf b=\mathbf B-2\mathbf h\).

## 3. The original transposed equations fix the last donors of rows 15–17

For \(i=13,14\), the [rigid reverse chronology](../erk12-late-surplus-two-three-rigid-final-seven/README.md#3-the-rigid-chronology-exposes-an-uncancellable-matrix-minor) gives
\[
\begin{aligned}
 N_{i,15}&=(y_i-1)g_i/\sigma,\\
 N_{i,16}&=\big[y_i^2(y_i-1)B_i/12-\beta N_{i,15}\big]/\epsilon,\\
 N_{i,17}&=y_i^2(y_i-1)B_i/(3B_{17}),\\
 N_{15,16}&=\sigma/(3\epsilon),\qquad N_{16,17}=4\epsilon/B_{17},\\
 N_{15,17}&=(4\beta+8g_{15})/(3B_{17}).
\end{aligned}                                                        \tag{5}
\]
For the second formula, the incoming doubled ordinary score is \(\beta N_{i,15}+\epsilon N_{i,16}=y_i^2(y_i-1)B_i/12\). For the last formula evaluate the incoming half-score \(y^2(3-y)B_i/3+8g_i/3\) at \(i=15,\ y=2\). Its only possible nonzero contributor at the half is 17; neither a silent physical 18 nor the terminal supplies any of these positive clock moments. There is no division by \(B_{15}\), which may be zero. Multiplying the displayed \(N_{ij}\) by \(d\) gives all nine potentially unknown entries in the ten-entry triangle \(A_{ji}\), \(13\le i<j\le17\). The tenth entry is the previously proved \(A_{14,13}=0\).

## 4. Twelve independent earlier donors fix every other entry of these rows

The [fourteen-row theorem](../erk12-late-surplus-two-three-fourteen-row-reconstruction/README.md) gives \(A\) through row 14 from the ordered clocks, including the actual second clock. We now extend its last donor argument with care: the primitive of the primary vector can be nonzero after 14.

Let \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), let \(Q=X-\xi\) be the calibrated monic marker, and let \(P\) be the degree-at-most-six interpolant of \(F/Q\) on the seven early clean knots. Take the pure grade-five column \(\mathbf w\) with the normalization \(w_i=F(c_i)/Q(c_i)\) on nonterminal cleans. All of its values up to 17 are known. Indeed, at a dirty site the [matched-status theorem](../erk12-late-surplus-two-layer-clean-poles-and-repeats/README.md) says that \(\mathbf w\) agrees with the earliest representative of the same class; the latter was computed in the first fourteen rows. This statement remains valid if a dirty site happens to sit at the pole. Let \(\mathbf v_P\) be the [actual primary lift](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md#3-construct-the-polynomial-from-the-actual-early-prefix) with scalar model \(P\), namely \(P(C)\mathbf1-\mathbf w\) with its early dirty reads cleared by the five class indicators. Then \((v_P)_i=0\) for \(i\le12\), and every entry through 17 is known from the clocks and statuses. On any dirty repeat it equals the matching early value zero.

A basis of the **global** pure space \(F_7\) is provided by the five dirty indicators and the columns
\[
       \mathbf w,\quad C\mathbf w,\quad C^2\mathbf w,\quad
       (JF)(C)\mathbf1,\quad (JP)(C)\mathbf1-A\mathbf v_P,           \tag{6}
\]
where \(J\) is integration from zero. They have rank ten through physical 12 by the [fourteen-row reconstruction](../erk12-late-surplus-two-three-fourteen-row-reconstruction/README.md#3-reconstruct-both-new-clean-rows-from-the-same-twelve-donors), and \(\dim F_7=10\) globally. This is why the last term in (6) may not be replaced by the bare polynomial \(JP\) at stages 15–17. But its new entry at \(j=15,16,17\) is known from (5), since \((A\mathbf v_P)_j=\sum_{13\le i<j} A_{ji}(v_P)_i\).

Choose twelve tree inputs \((\mathbf u_k,q_k)\) through grade six independent on the first twelve physical stages, possible by seven-label interpolation plus the five dirty indicators. Compute their discrepancies \(A\mathbf u_k-(Jq_k)(C)\mathbf1\) on the first twelve known rows and solve for their unique coefficients in (6) together with the five indicators. At each new row \(j=15,16,17\) these coefficients give all twelve required outputs \((A\mathbf u_k)_j\). Subtract the explicitly known contributions from \(13\le i<j\) in (5); \((u_k)_i\) at those sites is computed from the already reconstructed rows by rooted recursion. What remains is the same invertible twelve-donor matrix for the twelve unknown coefficients \(A_{j,1},\ldots,A_{j,12}\). Induction completes all three actual rows. In particular **if 15 is clean**, its entire row is already known from the clock/status grid: its two taps in (5) use only the known \(\sigma=\omega_v-\gamma_v\), and (6) then determines its remaining coefficients.

## 5. Two original linear equations recover both remaining rows

Once the first seventeen rows are known, (2), \(h_{19}=0\), and \(h_{18}\ne0\) determine row 18 in physical units. Then alignment and \(b_{19}=1/42\) determine row 19:
\[
\begin{aligned}
 A_{18,i}
  &=\frac{(d^2/e)g_i-\sum_{i<j\le17}h_jA_{ji}}{h_{18}}
                                           &&(1\le i\le17),\\
 A_{19,i}
  &=\frac{(1-c_i)b_i-\sum_{i<j\le18}b_jA_{ji}}{b_{19}}
                                           &&(1\le i\le18).
\end{aligned}                                                        \tag{7}
\]
No entry after the indicated rows appears on the right sides. In particular no root coefficient of a polynomial of unknown degree, guessed invertible tail block, or arbitrary original stage coefficient is used as an additional parameter.

The ordered grid through 17 is finite by the [finite-inlet](../erk12-late-surplus-two-three-finite-inlet/README.md) and [two-grid theorems](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md), independently of \(c_2\). The remaining statuses are finitely many, and stage 18 must repeat an existing class. Every step above uses rational arithmetic and a nonzero original pivot; the finite selection of an invertible subsystem can be made separately on each chart. Conversely, given candidate parameters, reconstruct the tableau, verify its clock/status requirements, and test **all** the original polynomial rooted-tree order equations (plus the defining chart hypotheses if membership in this particular chart is required). This is a necessary parametrization with an exact final verification criterion, **not** a claim that arbitrary parameter choices give a method. No global shear or change of an original coefficient was used in this theorem.

## Two checks on the boundary of the reconstruction

**The primitive really crosses at stage 15.** Write \(s_i=1-c_i\) at \(i=13,14\), and denote the two distinct values by \(\alpha,\alpha'\). They differ from \(0,d,2d\). The [primary cardinal identity](../erk12-late-surplus-two-three-primary-clock-recovery/README.md#determine-the-unordered-pair-without-a-tail-search) and \(g_i=y_i^2(y_i-2)B_i/4\) imply \(g_i(v_P)_i=k/D'(s_i)\), with the same nonzero \(k=-m_2(P)D'(2d)/(4d^2)\) and \(D(S)=(S-d)(S-2d)(S-\alpha)(S-\alpha')\). Thus the first line of (5) gives
\[
 (A\mathbf v_P)_{15}
  =\frac{k}{\sigma}\sum_{s=\alpha,\alpha'}\frac{s-d}{D'(s)}
  =-\frac{k}{\sigma(\alpha-2d)(\alpha'-2d)}\ne0.                     \tag{8}
\]
This holds whether 15 itself is dirty or clean. When it is dirty, its *input* \((v_P)_{15}\) is nevertheless zero.

**The original nine-knot row can reject an entire prefix.** On the nine distinct cleans \(s\) through 14 take the degree-eight cardinal polynomials \(\ell_s\), and set \(L(X)=(1-X)(X-u)(X-v)\). The [original weighted order identity](../erk12-late-surplus-two-three-prefix-hermite-law/README.md#1-one-original-row-accounts-for-the-null-direction) gives
\[
 \sum_{s} \left[\int_0^1 L(X)\ell_s(X)\,dX\right] (\Phi_t(A))_{i(s)}
         =\int_0^1L(X)q_t(X)\,dX\qquad(|t|\le9),                    \tag{9}
\]
where \(q_t\) is the scalar tree model and \(i(s)\) the original clean row. In fact \(\mathbf B^\top L(C)\) is zero at all sites after 14: the half, double and terminal are roots, and \(B_{18}=0\). It also vanishes at dirty sites since \(\mathbf B\) is supported on cleans off the double. The nine scalar moments identify its remaining coefficients by interpolation. Since the pure rank on the prefix is exactly twelve, this is the only additional independent linear test on a pure column besides its zero origin read: the row in (9) is not an origin functional, as testing the polynomial \(XL(X)\) gives \(\int_0^1 XL(X)^2\,dX>0\). Thus (9) tests original stage vectors, not just scalar moments. It does not certify that any candidate has passed all higher conditions.

## A concrete finite-inlet replay of the prefix test

At the [certified degree-85 inlet field for \(z=-2/3\)](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md#4-exact-arithmetic-including-exceptional-projections), the simple place over 131 has normalized residues \(z,r,t,x,\xi/t=43,122,116,39,40\); the two possible orders at 11/12 use \(14,77\). The necessary primary reconstruction at that place gives \(u=47,v=93,\{c_{13},c_{14}\}=\{35,66\}\) in **physical units**. The check obtains these from the primary moments, verifies the two new roots are simple, and in both orders at 11/12 reconstructs both new rows from all the grade-six donor discrepancies. Every divisor used is a unit at the place, and the original fourteen-row shear allows \(\theta=-1\) on this prefix without specializing an unknown coefficient. The weighted identity survives this local change: all pairs of a given grade and scalar model are transported by the stage-2 shear, which leaves the nine measured clean coordinates unchanged.

For the order-eight tree vector \(A\mathbf c^{\odot6}\) with model \(X^7/7\), the two sides of (9) are **123 and 67 modulo 131**. Interchanging the two new clean rows permutes both terms together and changes neither side. Across all 486 original trees through order nine, 204 identities fail in either order at 11/12. This supplies a short, independent original-row rejection on a previously excluded inlet, **not** an additional global excluded field. The proof of the three-parameter reduction does not depend on this example.

The proof is a real, chart-specific reconstruction and exact arithmetic verification, not a new native Lean theorem or a change in the unrestricted real ERK12 interval \(19\)–\(20\). Run `PYTHONDONTWRITEBYTECODE=1 python3 check.py` with SymPy and python-flint for the symbolic tail, cardinal and parameter checks and the original-row example.
