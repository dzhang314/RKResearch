# The solitary-defect local pure-rank budget and its unique spreading relation

**Theorem.** In the real neutral, aligned, full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, the [complete multidirty exclusion](../erk12-late-surplus-one-adjoint-complete-multidirty-exclusion/README.md) leaves a single numerical abscissa $f=c_2$ with quadratic defect. In the normalized solitary-defect recurrence, the local ranks of the two further pure functions $v,\chi$ sum to **seven** over all numerical abscissae. At least four distinct abscissae are active in $v$, and the first cubic-disagreement abscissa $e$ has local pure rank two. There is a unique, up to nonzero scalar, relation
\[
                 Q_4(Z)\mathbf v+D_2(Z)\boldsymbol\chi=0,
                 \qquad \deg Q_4\le4,\quad\deg D_2\le2.                 \tag{1}
\]
At any rank-two pure fibre both scalar polynomials vanish. Here $Z=C/s$ uses the first nonzero clean abscissa $s$ for normalization; $e/s=2$. This gives the following alternatives, independent of the number of pooled recipients of every donor.

* If $D_2=0$, the cubic is active on exactly four numerical abscissae. There are precisely three fibres at which the local function $\chi$ is independent of the restriction of $v$ (including a nonzero $\chi$ where $v$ is identically zero).
* If $D_2\ne0$ and a second distinct abscissa $h$ has pure rank two, then there are exactly **five** numerical abscissae active in $v$ or $\chi$, all five are active in $v$, and their pure ranks are $2,2,1,1,1$. At every numerical abscissa other than $e,h$, even on shared dirty/clean fibres, $\chi$ equals $v$ times a **single polynomial of degree at most two**.
* In particular, with at least two pure rank-two fibres, a third is possible only in the first alternative, with $v$ active at exactly four abscissae. No additional independent pure directions are hidden in a dirty class even when it shares a fixed numerical abscissa.

This does not eliminate the solitary-defect chart or change the unrestricted real ERK12 interval 19–20.

## Local rank is not the number of distinct profiles

Use the genuine recurrence of the [solitary fourth-grade resonance](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md#one-dirty-label-the-fourth-grade-resonance-occurs-on-clean-stages) and its [donor-independent version](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md#which-original-information-is-available-at-fourteen-abscissae). Set $z_i=c_i/s$, $L=A/s$, $v=A\mathbf d/(fs^2)$ and $\chi=LZv+4v/3$. On every dirty stage $v=0$; $d$ is one fixed nonzero value there. In particular $d_2\ne0$ and $v_2=\chi_2=0$. The exact sixth-grade defect space is
\[
 F_6=\mathbb R\mathbf d+\mathbf v\mathcal P_3(Z)
                   +\boldsymbol\chi\mathcal P_1(Z),\qquad \dim F_6=7 .
\]
All seven columns indicated by this expression are independent. Also $v\mathcal P_3(Z)$ has dimension four, so $v$ has at least four distinct active numerical abscissae.

For each numerical fibre $a$, let $r_a$ be the dimension of the restriction of $\langle\mathbf v,\boldsymbol\chi\rangle$ to its physical stages. This is a rank of functions, not a count of the different pairs of their values. A local restriction may have rank zero, one, or two. Since only $d$ at $f$ contributes additional pure rank and its stage-two value proves it is independent of both other functions there, the local pure space $F_6$ on the fibre of $a$ has rank $r_a+\mathbf1_{a=f}$.

The [fixed-grid rank census](../erk12-nineteen-full-spread-neutral-head-census/README.md#1-work-on-original-clock-fibres-including-any-raw-origin) proves that adjoining the scalar functions adds one local dimension exactly at each of the seven fixed Lobatto abscissae. This follows from the original fixed terminal marker $F(\mathbf c)-\mathbf e_{19}\in F_6$: at a nonfixed label $F(a)\ne0$, so the constant belongs to its pure restriction; at a fixed label the actual localized ordinary weight evaluates constants with nonzero mass and kills every pure. This conclusion remains valid at the numerical endpoint and when a fixed label shares dirty stages.

The total local $E_6$ rank is fifteen by the four-dimensional invariant annihilator. Hence
\[
                 15=1+7+\sum_a r_a,qquad \sum_a r_a=7 .
\]
At normalized $2$, two early clean stages have different cubic values and the common nonzero $\chi=1/3$, before the third distinct nonzero clean label. Their independent two-function evaluations prove $r_e=2$. No assumption that the rest of that fibre is already constant is made.

## The unique relation after one further diagonal marking

The [late-surplus ledger](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md#the-forward-and-reverse-clock-increments-match) gives $\dim(F_6+CF_6)=8$ in the one-escape chart. Because $Cd=f d$, nine columns span that eight-dimensional space: $d$, the five marks of $v$ of degrees zero through four, and the three marks of $\chi$ of degrees zero through two. They have precisely a one-dimensional space of relations. In every relation the coefficient of $d$ is zero, by the physical second stage. This proves (1); its two polynomials are not both zero. They cannot both already satisfy the degree bounds three and one, by the independence of the seven $F_6$ columns.

Restrict (1) to the physical stages at any abscissa $a$. The coefficients are then two scalars $Q_4(a/s),D_2(a/s)$. At a rank-two pure fibre their simultaneous vanishing is necessary. In particular both polynomials vanish at $2$. If $D_2\ne0$ and there is a second rank-two fibre $h$, then
\[
  D_2(X)=\kappa(X-2)(X-h/s),\qquad
  Q_4(X)=(X-2)(X-h/s)Q_2(X)
\]
with $\kappa\ne0$ and $\deg Q_2\le2$. On every other fibre division by the nonzero numerical factors gives the global pointwise identity $\chi=-vQ_2(Z)/\kappa$. There can be no third rank-two fibre and no additional $\chi$-only label. The pure-rank budget leaves exactly three further occupied rank-one pure fibres; all three have active cubic. This proves the five-label alternative, without requiring local rank-one truthfulness of any fixed fibre.

If $D_2=0$, then $Q_4$ is a genuinely degree-four polynomial vanishing on the support labels of $v$: it has at least four distinct roots and degree at most four. There are exactly four such labels. On each, $v$ contributes one independent local pure rank. The remaining three ranks count exactly the fibres where $\chi$ is not in the local span of $v$. These include every rank-two pure fibre and every $\chi$-only fibre. Conversely, if there are at least three pure rank-two fibres, $D_2$ has three distinct roots and must be identically zero. These arguments account for all boundary cases of the two claimed alternatives.

## A useful consequence for physical repetitions

At a rank-one pure fibre where $v$ is active, $\chi$ is proportional to $v$. On a nonfixed label, the terminal-marker relation forces a **single clean profile**: each clean stage has marker equal to the same nonzero $F(a)$, so its proportional pure values are individually fixed. At a fixed rank-one pure fibre the genuine square $v^{\odot2}\in F_6$ restricts on the clean stages to a constant multiple of $v$. Therefore the only possible clean cubic values are zero and a single constant nonzero value. The zero class is individually truthful through grade six and the nonzero class has a single complete grade-six profile. These assertions concern the clean part of a mixed numerical label, not the number of original stages on the entire fibre.

The attached replay checks the finite pure-rank arithmetic and the elementary divisibility underlying the two-polynomial relation. The mathematical proof is by local original-stage rank and polynomial marking, not a native Lean certificate.
