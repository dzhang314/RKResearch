# M4-double missing rank three: the first fourth-to-fifth interposition constraints

**Scoped theorem.** Retain the original real ordinary width-twenty order-fourteen rank tuple
\[
                      (e_6,e_7,e_8,e_9,e_{10},e_{11})
                          =(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, forward invariant rank three, invariant rank-two \(F_4\subset U\), and missing fifth refund. Assume the literal origin and first four distinct nonzero base-live retained rows are uninterrupted. Then:

1. The first two subsequent retained rows cannot consist of the first fifth proper debut and a base-live copy of one of the first four proper clocks, in either physical order.
2. If the first two subsequent retained rows are both extras (neither the next distinct nonzero base-live proper debut), the scalar cut clock must belong to the first four proper labels. In particular this is impossible for the literal equal-profile combined cut, by the already proved early rooted-cut exclusion.

The proofs keep the actual arbitrary combined cut; the extra equal-profile hypothesis is used only in the last assertion of item 2. They do not exclude a sole new head-only/zero-clock extra, a fifth's own same-clock pair, extras preceding fourth, or any later interposition not described here. No unrestricted stage lower-bound increase is asserted.

## 1. A two-pivot rank test with extra retained rows

Use the [anchored-cut](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-anchored-cut/README.md) and [one-cut interpolation](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-one-cut-interpolation/README.md) proofs. Their true numerical laws are
\[
 T(\beta p)-\beta Jp\in g\mathcal P_3\quad(\deg p\le6),\qquad
 T(g\mathcal P_2)\subset g\mathcal P_3,\qquad Jp(x)=\int_0^x p(u)\,du .
\tag{1}
\]
Here \(T,\beta,g\) are the actual causal principal projection, scalar base, and moving head. Nonzero bases are normalized to one. The true combined degree-five cut on \((p,R)\in x\mathcal P_4\oplus\mathcal P_1\) is one linear equation
\[
                             \ell(p,R)=p(\sigma)-\xi(R)=0,\qquad \sigma\ne0
\tag{2}
\]
with a linear \(\xi\) on the affine mark plane. The actual numerical input \(Y=\beta p-gR(C)\) satisfying this condition has improved quadratic primitive discrepancy, and its genuine commutator \(\mathcal D Y=(CT-TC-T^2)Y\) belongs to \(g\mathcal P_3\).

The first four proper heads are live by the uninterrupted cubic/marked Vandermonde argument, at distinct nonzero clocks \(t_1,\ldots,t_4\). They and the origin are the entire initial physical prefix. Let \(\mathcal K\) be the three-dimensional subspace of the seven-dimensional parameter space of \((p,R)\) whose input vanishes at these first four proper rows. Its rank is four by scalar interpolation, and its mark projection onto \(\mathcal P_1\) is surjective. Its kernel on scalar-only inputs (\(R=0\)) is the line spanned by
\[
                         p_0=x V_4(x),\qquad V_4=\prod_{i=1}^4(x-t_i).
\]

Every extra before the fifth proper debut is of one of three types: a head-only retained row (\(\beta=0,g\ne0\)); an origin repeat with nonzero head; or a base-live repeated proper label among \(t_1,\ldots,t_4\) with different normalized head from the first row there. In each case its input evaluation on \(\mathcal K\) is a nonzero multiple of \(R(v)\), where \(v\) is its numerical clock. For the head-only or origin row this is immediate because its scalar part vanishes. For the base-live copy, subtract the equation at the earlier proper witness. The nonzero factors follow from the original full local trace spanned by \(\beta,g\); at most two retained coordinates occupy each clock and two base-live peers must have unequal heads.

Consider the first two subsequent retained rows \(u,v\) after the first four. In either situation of the theorem, their clocks differ, and their evaluations on \(\mathcal K\) are independent. For a proper duplicate and a new fifth debut this follows because its duplicate imposes a nonzero \(R(t_i)\) functional while the next proper debut has nonzero evaluation on the scalar-only line \(p_0\). If both are extras, their numerical clocks differ: two additional rows at an already retained clock would exceed the local rank cap; two head-only rows at the same new label would have zero local base and violate fullness of the local trace. Thus their two nonzero affine evaluation functionals are independent. This latter argument covers extras at zero as well.

We claim their two evaluations on the cut subspace \(\mathcal K\cap\ker\ell\) cannot have rank two. Otherwise choose two actual compensated inputs in that subspace, vanishing on the first four proper witnesses, with values \((1,0)\) and \((0,1)\) at the next two physical retained rows. Their genuine cubic commutators are zero identically: the actual first four input and output values are zero by causality, and those four distinct live heads determine the cubic multiplier. Their first respective nonzero pivots therefore give actual zero diagonals on both next rows. The first input's commutator at the second row then gives
\[
                       (c_v-c_u)T_{vu}=0 ,
\]
since first four and origin input/outputs vanish and both next diagonals are zero. Their distinct clocks pay the true direct tap \(T_{vu}=0\).

Now consider the full genuine degree-six parameter space
\(x\mathcal P_5\oplus\mathcal P_2\), restricted to inputs vanishing at the first four proper donors. This space has dimension five because the four constraints are independent; its scalar projection to \(p\) is injective, since a marked quadratic vanishing at four distinct live-head clocks is zero. Every such actual input has zero output through the following two rows by the paid diagonals and direct tap. From (1) it therefore has a cubic multiplier \(Q\) with
\[
                            \beta(Jp)=gQ(C)
\]
on the entire prefix.

If there is one proper duplicate and one additional proper debut, \(Q\) vanishes at the repeated label, by comparing the two distinct normalized heads there. Thus the allowed multipliers have dimension at most three. The scalar evaluation of \(Jp\) at the five distinct proper nonzero labels has rank five on \(x\mathcal P_5\), with kernel dimension one: its degree is at most seven and double origin root, so these five evaluations give five independent Vandermonde constraints on its six scalar coefficients. The allowed scalar \(p\)-space in the displayed equality therefore has dimension at most \(1+3=4\). This contradicts the five-dimensional injective scalar space above.

If both next rows are extras, each forces \(Q\) to vanish at its clock: head-only and origin rows have no scalar primitive there, while a proper duplicate forces it by subtracting the earlier base-live equation. Their clocks are distinct, leaving at most two multiplier dimensions. Scalar primitive evaluation on the first four proper labels has kernel dimension two, so the allowed scalar \(p\)-space again has dimension at most \(2+2=4\). This also contradicts the genuine five-dimensional scalar space. The claimed rank-two exclusion is proved.

Since the two new evaluations have rank two on \(\mathcal K\) but rank at most one on \(\mathcal K\cap\ker\ell\), the restriction of \(\ell\) to \(\mathcal K\) is nonzero, and lies in their two-dimensional row span there. Equivalently it vanishes on the common kernel of those two evaluations on \(\mathcal K\). This is the exact useful cut restriction.

## 2. A proper repeated donor and the fifth distinct debut are impossible

Suppose the two next physical retained rows are the first fifth distinct proper debut and a base-live repeat of an earlier proper label \(\rho=t_i\ne0\) with \(i\le4\), in either order. Let \(V_5\) be the monic hull of the five distinct proper nonzero labels now present.

By §1, the common kernel of their two evaluations on \(\mathcal K\) is a line contained in the true cut. Choose a nonzero member \(P,R\). This is an actual compensated input \(Y=\beta P-gR(C)\) zero on the entire initial prefix of six proper physical rows (five different clocks and one repeat) and origin. Its affine mark is nonzero: if \(R=0\), the anchored \(\deg P\le5\) scalar would vanish at the five distinct proper labels as well as the origin. Its scalar is nonzero because the first four heads are live and an affine mark cannot vanish at all four.

Comparing its two zero input values at \(\rho\) forces \(R(\rho)=0\) by unequal heads, and \(P(\rho)=0\) by their actual scalar/mark match. Thus \(R\) is genuinely affine. The actual primitive outputs of \(Y,CY\) are both zero on this prefix by causality. The true cut and full cubic law give multipliers \(Q_2,Q_3\) with
\[
                TY=\beta JP-gQ_2(C),\qquad
                T(CY)=\beta J(xP)-gQ_3(C).
\]
Here \(\deg Q_2\le2,\deg Q_3\le3\). Comparing the two zero outputs at \(\rho\) gives \(Q_2(\rho)=Q_3(\rho)=0\) and \(JP(\rho)=J(xP)(\rho)=0\).

The terminal card \(gR_3=\beta xD,\ D=L_7'/56,\deg R_3\le3\), holds at every proper retained witness in this prefix. None is the actual terminal, since there are at least twelve distinct nonzero base-live dirty labels. For a weighted clean it holds by its zero head and \(D\)-root clock; otherwise it holds on the nonterminal dirty rows. Comparing its two values at \(\rho\) also gives \(R_3(\rho)=0\) and \(\rho D(\rho)=0\). Thus write \(Q_2=R S_1,\ Q_3=R S_2,\ R_3=R S_3\), using ordinary polynomial division by the nonzero affine mark, with \(\deg S_1\le1,\ \deg S_2,\deg S_3\le2\).

On all five distinct proper labels, substitute the actual marks \(P=gR\) into the zero primitive images and fixed terminal card. Without any division by \(R\) at a row, this yields the following exact polynomial residuals by the five proper roots and origin:
\[
 \begin{aligned}
 JP-P S_1&=\alpha x V_5,\\
 J(xP)-P S_2&=(\delta x+\epsilon)x V_5,\\
 P S_3-xD&=(\gamma x+\zeta)x V_5 .
 \end{aligned}
\tag{3}
\]
Their degree bounds are six, seven and seven. If \(\alpha=0\), then \(JP=P S_1\) forces \(P\) monomial: by degree \(S_1\) affine, by origin multiplicity \(S_1(0)=0\), then differentiating gives \(xP'=(\deg P)P\). This contradicts its true nonzero root \(\rho\).

Thus \(\alpha\ne0\), and the first identity in (3) has simple origin on its right, so \(P\) has simple origin. Set \(L=(\delta x+\epsilon)/\alpha,\ K=(\gamma x+\zeta)/\alpha\). Eliminating \(xV_5\) gives
\[
 J(xP)-LJP=P(S_2-LS_1),\qquad
             xD+KJP=P(S_3+KS_1).
\]
Both quotient degrees are at most two. The second equation forces \(\deg P=5\): otherwise \(KJP\) and the right side have degree at most six while \(xD\) has degree seven. Common-scale \(P,R\) so \(P\) is monic. These are exactly the two quintic divisibilities of the [coprime finite recurrence proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-late-equal-profile-coprime/README.md), and the terminal affine coefficient is unrestricted as audited in the [arbitrary-cut dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-uninterrupted-cut-dispatch/README.md). Its arithmetic and multiplicity guards use just these two divisibilities and the simple-origin monic quintic. In particular \(P=xF_j\) is one of its five fixed polynomial shapes, and the exact finite gcd check is
\[
                             \gcd(F_j,JP/x)=1 .
\]
But \(\rho\ne0\) is an actual common root of \(P,JP\). This contradicts that gcd and excludes item 1 for arbitrary combined cut and either chronology.

## 3. Two extras before fifth force an early scalar cut

Suppose instead that both next retained rows are extras before the first fifth proper debut. On \(\mathcal K\) their evaluations are affine evaluations, by §1. In particular they both vanish on the nonzero scalar-only pair \((p_0,0)\). The cut restriction proved in §1 therefore gives
\[
                     0=\ell(p_0,0)=\sigma V_4(\sigma).
\]
Since \(\sigma\ne0\), the scalar cut clock is one of the first four proper labels. For general \(\xi\) in (2) this is only a necessary restriction.

For the literal equal-profile combined cut, \(\xi(R)=g_\sigma R(\sigma)\). The affine mark \(R=x-\sigma\) on a zero scalar input passes the cut, so it gives \(T((C-\sigma I)g)\in g\mathcal P_2\). The early-rooted cut exclusion in the one-cut proof applies with this clock \(\sigma\) among the first four proper labels and no earlier interposition before fourth. Hence that equal-profile two-extra prefix is impossible.

## Replay

The new arguments are actual causal rank counts, local trace equations, exact polynomial divisibilities and transfer of the checked fixed finite recurrence/gcd. The shared verifier checks the pinned mathematical endpoints and all entries. No new unrestricted stage bound or whole-tableau Lean certificate is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
