# A fixed clock cannot realize the first cubic-defect disagreement in two local dimensions

Consider the real neutral, aligned late-surplus, full-spread nineteen-stage chart with one adjoint escape of head length one and a single-clock second adjoint. Suppose the quadratic defect is confined to one numerical clock; this now holds for every interior donor with only three nonzero recipient pools. Write \(f=c_2\ne0\). The claim about fixed local dimension below does not require a minimal donor.

**Theorem.** Let \(s,e\) be the first two distinct nonzero *clean* clocks in original forward order. Then \(e=2s\). If \(e\) is a fixed Lobatto label, its local feature space through grade six has dimension at least **three**. With fourteen numerical clocks, neither \(s\) nor \(e\) is fixed, and every nonzero fixed stage has at least **four distinct nonzero clean predecessor clocks**.

## Why a truthful fixed stage needs three nonzero clean predecessors

Use the [solitary-clock argument](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md#one-dirty-label-the-fourth-grade-resonance-occurs-on-clean-stages) up to the final local-dimension count. The low ranks, noninvariance and full spread imply
\[
 d_i=(A\mathbf c)_i-c_i^2/2=
 \begin{cases}-f^2/2&\text{on dirty stages},\\0&\text{on clean stages},\end{cases}
 \qquad \mathbf w\coloneqq A\mathbf d,\qquad d_i w_i=0.             \tag{1}
\]
These implications only use the existence of enough distinct clean abscissae, not exactly fourteen abscissae or a three-point donor. Here all stages off the single dirty label are clean. The actual forward recurrence in the [repeated-clock proof](../erk12-late-surplus-one-adjoint-two-gauss-exclusion/README.md#a-repeated-forward-clock-must-change-its-cubic-defect) gives \(e=2s\). The first clean values at \(s,e\) are respectively \(-fs^2/4\) and \(fs^2\). A second clean stage at \(e\) has a different value of \(w_i\) **before the third distinct nonzero clean clock occurs**. These formulas are in physical units: the earlier proof divides \(A,\mathbf c\) by \(f\), and the cubic defect \(\mathbf w\) therefore scales by \(f^3\). Substituting \(e=2s\) in the same recurrence also gives \(A\mathbf w=(sI-C)\mathbf w\) in physical units.

Call a stage individually truthful through grade six if its weight vectors through that grade take their scalar-model values at its clock. At such a stage of nonzero clock \(v\), \(w_i=0\), and the actual row of \(A\) integrates every polynomial of degree at most five over \([0,v]\). Its **total** coefficient on dirty predecessors is zero by (1), since \(w_i=(A\mathbf d)_i\). All dirty predecessors have the same clock \(f\). Their contributions to any polynomial quadrature cancel, even if other predecessors are clean at the same numerical clock.

If there were at most two distinct nonzero clean predecessor clocks, let \(U\) be their set. The polynomial
\[
                h(x)\coloneqq x\prod_{u\in U}(x-u)^2                 \tag{2}
\]
has degree at most five and vanishes at every clean predecessor, including the origin. Its true row quadrature is zero, but \(\int_0^v h(x)\,dx>0\). The strict inequality holds even for negative \(v\), since both the sign of \(x\) and the orientation of the integral reverse. This proves the three-predecessor requirement without assuming positive tableau coefficients.

## Two local dimensions would force the second occurrence to be truthful

Suppose \(e\) is fixed and its local feature dimension is two. Dimension one is already impossible because the two indicated clean \(w_i\) disagree. The restrictions of \(\mathbf1,\mathbf w\) to the fibre of \(e\) span this two-dimensional space. In particular \(\mathbf w^{\odot2}\in F_6\) restricts to \(a\mathbf1+b\mathbf w\). The localized compensated output at \(e\) annihilates every \(F_6\) vector and has nonzero mass. Applied to this relation it gives \(a=0\). Thus the **only** values of \(w_i\) at \(e\) are zero and \(b\); the first indicated occurrence has \(b=fs^2\ne0\). The second distinct value must be zero.

The same calculation on any \(\mathbf h\in F_6\) shows its restriction to \(e\) is a multiple of \(\mathbf w\). Hence a zero-\(w\) stage at \(e\) is individually truthful through grade six. The second occurrence just found has only the two nonzero clean clocks \(s,e\) available earlier, contradicting (2). A fixed \(e\) therefore requires at least three local dimensions.

The local dimensions sum to fifteen. When there are fourteen clocks the sole exceptional fibre is \(e\), of local dimension two, so \(e\) cannot be fixed. Every fixed fibre has dimension one, and the nonzero compensated mass there makes every physical stage there individually truthful through grade six. In particular \(s\) is not fixed because its first value of \(w\) is nonzero.

In this fourteen-clock case (2) can be strengthened. At a nonzero fixed stage of clock \(v\), both its polynomial moments and the three zero moments on \(\mathbf w,C\mathbf w,C^2\mathbf w\) are correct: the extensions of these defect vectors have grades four, five and six. On dirty stages \(w\) vanishes by (1), and on the clock-zero stages it vanishes by fixed-fibre truthfulness. If only three nonzero clean clocks preceded \(v\), the three grouped \(\mathbf w\)-transfers vanish separately by Vandermonde. One such clock is \(s\), where \(\mathbf w\) is constant and nonzero because \(s\ne e\). The total polynomial-quadrature weight on \(s\) therefore also vanishes. Remove \(s\); the at most two remaining nonzero clean clocks contradict (2) once more.

## What a fourteen-clock minimal donor must actually transfer

Now assume there is a minimal donor, with Gauss set \(G\) and net weights \(\omega_g\) normalized to \((5,8,5)/18\). The defective label \(f\) is not \(e\): the earlier fourteen-clock theorem distinguishes the exceptional fibre from the dirty one. It is neither fixed (the nonzero fixed mass kills \(\mathbf d\)) nor Gaussian (the minimal donor kills \(\mathbf d\), which is constant nonzero on that sole fibre). The known eleven-clock catalogue has only two doubled-pair types: fixed/fixed and Gaussian midpoint/its fixed donor. The second clock in either type is fixed. Since \(e\) is not, at least one of \(s,e\) must be among the three additional clocks outside the known eleven.

There are two possible transfer patterns, according as the repeated clock \(e\) belongs to \(G\). For each label \(u\), let \(B_u\) denote the actual extracted donor transfer of \(\mathbf w\) on that label (not its scalar transfer). The marked order-six equations give \(\sum_u u^j B_u=0\) for \(j=0,1,2\). Every fibre other than \(e\) is constant through grade six, so \(B_u\) can be nonzero only on \(G\cup\{e\}\).

* If \(e\) is Gaussian, all three \(B_g\) vanish by Vandermonde. The other two Gaussian labels have \(w=0\) pointwise. Since the four independent columns \(\mathbf w,C\mathbf w,C^2\mathbf w,C^3\mathbf w\) require at least four distinct active labels, the support of \(\mathbf w\) is **exactly** \(e\) and the three numerical labels outside the fixed seven, \(G\), and \(f\). In particular \(s\notin G\).
* If \(e\) is non-Gaussian, the four transfers on \(G\cup\{e\}\) cannot all vanish. Otherwise all three Gaussian labels would have \(w=0\) pointwise; the seven fixed labels and \(f\) also have \(w=0\), leaving only three active labels. The degree-two Vandermonde moments on four distinct sites therefore force all four \(B_u\) to be nonzero. For the monic polynomial \(N(x)\coloneqq\prod_{u\in G\cup\{e\}}(x-u)\), there is a common \(k\ne0\) with
  \[
                 B_u=k/N'(u),\qquad
                 \omega_g w_g=k/N'(g)\quad(g\in G).                  \tag{3}
  \]
  Since the *scalar* transfer at \(e\) is zero, this nonzero cubic transfer requires opposing scalar weights on the two cubic values there. There are exactly two such values even though the label is not fixed: local dimension two makes \(\mathbf w^{\odot2}\) affine in \(\mathbf w\), hence a quadratic equation holds pointwise, and the two initial values differ. Thus the donor must actually use occurrences from **both** cubic-value classes on this off-Gauss label.

## If the exceptional clock is Gaussian, the early zero-cubic stage uses Simpson quadrature and the donor is not the midpoint

Suppose \(e\in G\), and denote the other two Gaussian labels by \(g_1,g_2\). The rank identities in the solitary-clock proof give
\[
   F_5=\mathbb R\mathbf d+\mathbf w\mathcal P_2(C)+\mathbb R\mathbf h,
   \qquad F_6=\mathbb R\mathbf d+\mathbf w\mathcal P_3(C)
                               +\mathbf h\mathcal P_1(C)               \tag{4}
\]
for any fifth-grade complement \(\mathbf h\). At \(g_1,g_2\) both \(\mathbf d\) and \(\mathbf w\) vanish pointwise. The [fixed polynomial marker](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md) \(F(\mathbf c)-\mathbf e_{19}\in F_6\) has nonzero values there: \(F(x)=xD(x)\) where \(D\) vanishes only at the five fixed interior nodes. Thus \(h(g_1)\) and \(h(g_2)\) are nonzero. Since \(\mathbf w^{\odot 2}\in F_6\) vanishes at both, its affine multiplier of \(\mathbf h\) in (4) is zero identically. Its \(\mathbf d\)-coefficient is also zero by evaluation at the dirty label. Hence \(w_i^2=w_i Q(c_i)\) for a polynomial \(Q\) of degree at most three. In particular the two cubic values on \(e\) are exactly zero and \(fs^2\).

At the **first** zero-\(w\) stage on \(e\), the quadratic and cubic defects vanish. The stage is truthful through grade four, since \(F_4=\mathbb R\mathbf d+\mathbf w\mathcal P_1(C)\). Its dirty incoming sum is zero by (1); its clean predecessors have clocks \(0,s,e\). Its unique degree-three quadrature on these clocks is Simpson's rule, with grouped coefficients \(e(1,4,1)/6\) because \(e=2s\). This does not assert that its individual incoming coefficients are those three numbers. On its earlier clean rows the cubic values at \(0,s,e\) equal \(0,-fs^2/4,fs^2\). Therefore the actual fifth-grade defect \(\mathbf h\coloneqq AC\mathbf w\) takes the nonzero value \(fs^4/3\) at this row. It is a valid complement in (4) since the other generators vanish at that row.

For \(g_1,g_2\), let \(\bar h_g\) be that fibre's common value; at \(e\), take the value \(fs^4/3\) on the zero-\(w\) class. The minimal donor has zero net cubic transfer on \(e\) but nonzero Gaussian scalar weight there, so its scalar transfer on the nonzero-\(w\) class is zero and its entire *net* Gaussian scalar mass is on the zero-\(w\) class. Thus \(\sum_{g\in G}\omega_g\bar h_g=0\) by ordinary order six. Grouping the fixed marker in (4) separately at each Gaussian site gives \(F(g)=(a+bg)\bar h_g\) throughout \(G\); the terms involving \(\mathbf w\) have zero transfer on each such site. The sum \(\sum\omega_g F(g)\ne0\) by the earlier exact leading-coefficient computation, hence \(b\ne0\). The pole \(r=-a/b\) is distinct from all three Gaussian labels because \(F(g)\ne0\), and the same exact quadratic holds:
\[
          \sum_{g\in G}\omega_g F(g)\prod_{v\in G\setminus\{g\}}(r-v)=0.  \tag{5}
\]
The [pole discriminant](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md) therefore **excludes the midpoint donor**: at that node (5) is proportional to \(314r^2-121r+15\), of discriminant \(-4199\). For each of the four remaining algebraic donor clocks, at most two real poles survive, and \(e\) must be one of that donor's three Gaussian labels. Constancy on the entire exceptional Gaussian fibre would be false; the reduction above used its two actual cubic-value classes separately.

Neither remaining alternative is asserted to exist. These are restrictions on original coefficients and their chronology, not a complete nineteen-stage exclusion. Run the pinned shared input verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy. The support and positivity arguments above are mathematical proofs, not Lean declarations.
