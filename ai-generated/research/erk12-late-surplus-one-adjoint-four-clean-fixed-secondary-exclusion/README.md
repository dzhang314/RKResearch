# A sixth-grade primitive excludes two fixed cubic disagreements on four nonfixed clean labels

**Theorem.** Consider a real nineteen-stage tableau in the neutral, aligned late-surplus, full-spread, head-one single-clock second-adjoint chart with an interior three-pool donor. If there are four distinct **nonfixed clean** abscissae and the first cubic-varying clean abscissa \(e=2s\) is fixed, there are exactly two clean cubic-varying abscissae and the second **must be nonfixed**. In particular \(e\ne1\) in this four-label case. Also, in every remaining three-pool case, the first clean scale \(s\) belongs to a finite set in the fixed/Gaussian number field. No claim is made about finiteness of all tableau entries or the unrestricted lower bound.

The [status and count results](../erk12-late-surplus-one-adjoint-twelve-solitary-mixed-exclusion/README.md) leave eleven numerical labels, or twelve with a purely dirty stage-two label. There are at most four nonfixed clean labels and [at least two clean cubic-changing labels](../erk12-late-surplus-one-adjoint-small-clock-two-clean-cubics/README.md). With four nonfixed clean labels there are eleven distinct clean labels. Restricting to the clean parts costs at least one of the fifteen full local dimensions (the nonzero dirty indicator). A fixed \(e\) needs clean rank at least three; the second cubic-varying clean abscissa \(H\) needs rank at least two. These costs exhaust the budget: every other clean label has rank one. On the rank-two clean fibre at \(H\), \(1,v\) span the sixth-grade restrictions. If \(H\) is fixed, the clean fixed weights have full nonzero mass and annihilate all defects. Applying them to \(v,v^2\) shows that the clean cubic has exactly two values, zero and a nonzero constant, with every defect proportional to the cubic there. The zero class is individually truthful. On every positive fixed clean fibre outside \(e,H\) all stages are individually truthful.

On a purely dirty \(f\), this rank count leaves room only for the constant dirty profile of stage two. If \(f\) also occurs cleanly and \(f\ne e\), the full local features at \(f\) are spanned by \(1,d\) and, only if \(f=H\), the cubic \(v\). These are constant on dirty stages. Thus dirty \(\chi=0\) in both cases. If \(f=e\) is mixed, dirty \(\chi\) could vary; we explicitly allow it below.

## The same primitive controls even a rank-three resonant fibre

Use normalized \(Z=C/s,\ z_i=c_i/s,\ L=A/s,\ \theta=f/s\), and the original \(v,\chi\). Put \(u=(Z-2I)v,\ B(z)=z^2(z-2)^2/4,\ J(z)=5\int_0^z B(x)\,dx/4,\ k=\chi+(Z+7I)u/4\). Thus \(k\) has grade at most five. Write \(I_S(z)=\int_0^z S(x)\,dx\). Its corrected primitive
\[
     T=I_J(\mathbf z)-LJ(\mathbf z)+Lk-2J(\theta)v/\theta
\]
is a genuine grade-six defect: the ordinary scalar moment discrepancies have degree at most five and \(L\) extends the fifth-grade defect \(k\). On an original clean row \(i\) this is \(I_J(z_i)\) plus the incoming clean sum of \(k_j-J(z_j)\) and the incoming dirty sum of \(k_j=\chi_j\); the scalar dirty total \(-2v_i/\theta\) has been cancelled. At a dirty row the incoming dirty scalar total and \(v_i\) are zero. Relative to stage two of that same dirty abscissa, the identical two error sums give \(T_i-T_2\).

At the two early clean cubic classes on normalized label 2 the previous inputs have \(k_j=J(z_j)\) on clean stages and zero \(k_j\) on dirty stages. Indeed the original quartic identity \(k_i-J(z_i)=5\sum_{j\ {\rm clean}}L_{ij}(u_j-B(z_j))/4\) holds on clean rows; it only uses marked \(v\), zero on every dirty stage. Its dirty analogue is \(\chi_i=5\sum_{j\ {\rm clean}}L_{ij}(u_j-B(z_j))/4\) by the stage-two moment subtraction. The early clean inputs on \(0,1,2\) are aligned and both cubic classes have \(u=0,\chi=1/3\) at 2. Therefore the primitive takes the common value
\[
                   I_J(2)=J(2)=1/3 .
\]
In \(T=a d+vQ_3(Z)+\chi D_1(Z)\) the two different early clean \(v\)'s now give **\(Q_3(2)=0,\ D_1(2)=1\)**. Thus \(T_i=\chi_i\) on **every** clean stage at 2, even though that clean fibre has rank three. If \(f=e\), then also \(T_i-T_2=\chi_i\) on every dirty stage there. In particular, while all earlier clean \(k=J\) and dirty \(\chi=0\), a clean read at \(e\) must retain \(\chi=1/3\), and a dirty read at \(e\) must retain \(\chi=0\).

On a truthful positive clean fixed row \(y\) the same antecedent is impossible: \(T_y=0\) but
\[
                       I_J(y)=y^4\bigl((y-3)^2+1\bigr)/96>0 .
\]

## A first mismatch at the origin is also detectable

The [four-aligned-label identity](../erk12-late-surplus-one-adjoint-thirteen-minimal-donor-exclusion/README.md) applies to the sampled initial clean classes, whether or not the full fibre of 2 eventually has rank three. Recall its precise form. From four aligned distinct nonzero inputs \(1,2,x,y\), any grade-six vector with equal values on the two early classes at 2 lies on clean stages in
\[
                 W=\langle u,Zu,Z^2u,\chi,Z\chi\rangle .
\]
The restriction to the four labels has rank four, since the aligned columns are \(BQ_2+KD_1=z^2\mathcal P_4(z)\), with \(K(z)=-z^2(6z^2-23z+21)/12\). Suppose the first clean mismatch \(\delta=u_w-B(w)\ne0\) occurs at another profile \(w\). Its predecessors are still aligned in \(u\), so \(k_w=J(w)\), and \(\chi_w-K(w)=-(w+7)\delta/4\). When \(w\ne0\) it cannot equal 2; the linked proof exhibits a vector zero on the four aligned rows with value \(w(w-2)\delta/4\) at \(w\).

When \(w=0\), use instead the unique pair \(Q_2,D_1\) with \(BQ_2+KD_1=z^2(z-1)(z-2)(z-x)(z-y)\). Dividing by \(z^2\) at zero gives \(Q_2(0)-7D_1(0)/4=2xy\ne0\). The actual vector \(uQ_2+\chi D_1\), zero on the four aligned rows, therefore takes value \(2xy\,\delta\ne0\) on the changed origin, since \(k_0=0\) there. So in **either** case the restriction to the first five sampled profiles has rank five.

In particular, on any next new clean profile \(l\) whose only preceding mismatches are on this single profile \(w\), the primitive combination \(2Y+3V-(2Z-14I/5)k\) from the linked proof must still vanish. Here \(Y,V\) are the corrected primitives of \(K,zB\) with marks \(\chi,Zu\), constant on the two early classes at 2. They equal the scalar primitive values through \(w\), where \(2I_K+3I_{zB}=(2z-14/5)J\). If the incoming sum on the mismatching profile is \(\lambda\), their corrections at \(l\) are \(-(w+7)\lambda\delta/4,\ w\lambda\delta\) and \(k_l-J(l)=5\lambda\delta/4\). The zero combination gives \(2(w-l)(k_l-J(l))=0\). Consequently \(k_l=J(l)\) whenever \(l\ne w\). A second physical row with the same already sampled profile changes nothing.

## Why a fixed secondary abscissa is impossible

Suppose \(H\) is fixed. Stop at the first of the following events: a truthful positive clean fixed row; a clean \(e\)-row with \(\chi\ne1/3\); or, if \(f=e\), a dirty row with \(\chi\ne0\). Such a stage exists, since the other positive fixed clean fibres occur and are truthful. All earlier dirty \(\chi=0\). We will show all earlier clean \(k=J\); every proposed stopping event then contradicts the primitive just proved.

If \(H>0\), its only allowable earlier clean class is the single nontruthful class. The eligible nonzero clean labels are the four nonfixed ones, \(e\), and \(H\). Each has one pair \((u,\chi)\) in this prefix: at \(e\) both early cubics and any additional clean occurrences have the same \(u=0,\chi=1/3\). The first four distinct nonzero clean labels are aligned by the [clean cubic and quartic moment induction](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md); with fewer labels the same induction gives alignment everywhere observed. A first mismatch can be the fifth or sixth distinct label only; \(k=J\) at it. There is at most one further new label and it is different, so the rank identity above gives \(k=J\) there too.

If \(H=0\), before the fourth distinct nonzero clean label the origin cannot change its cubic. With only normalized nonzero labels 1 and 2 available, the moment of \(z(z-1)(z-2)\) forces \(u=B\) even at the origin. With a third label \(x\), its fixed cube is aligned and the quartic formula is \((x-z)(z-2)(z^3-2z^2-4v)=0\) on the next row; at zero it again forces \(v=0\). This [original origin induction](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-balanced-prefix/README.md) requires no sign on \(x\). Thus the first four distinct nonzero clean labels are still aligned. The only possibly new profiles after those are the **changed origin** and the fifth distinct nonzero clean label (the available nonzero labels are the four nonfixed ones and \(e\)). The origin has only two clean cubic classes because \(v^2\) is affine in \(v\) on its rank-two fibre. Whichever of these two profiles first mismatches has \(k=J\); they are numerically distinct, so the other also has \(k=J\) by the preceding rank argument, including when the first mismatch is the origin. This proves the claim.

Hence \(H\) is nonfixed. If \(e=1\), the first nonzero clean clock \(s=1/2\) is fixed and has nonzero cubic. Its fixed clean mass kills the cubic, so its cubic must vary; this would make \(H=s\) fixed. Thus \(e\ne1\). No bound on the individual number of repeats or an assumption of positive individual coefficients was used.

## Finite clean scales for all the remaining clock counts

The seven fixed nodes, the three Gauss nodes of the donor \(t\), and the mandatory half clock already form eleven distinct abscissae. Within these eleven the only nonzero ordered doubling pairs are \((1/2,1)\) and \((t/2,t)\). The replay checks all five donors and all five half clocks at one common good place, with both identities exact before reduction. Thus, if \(e\) is fixed, \(s=e/2\) is one of six numerical possibilities. If \(e\) is nonfixed, at least one of \(s,e\) lies outside the eleven, so there are twelve numerical labels, the dirty label is pure by the previous theorem, and the unique extra numerical label is either \(s\) or \(e\). The dirty abscissa cannot be a fixed or Gaussian site; the extra site is clean. Hence \(f\) is exactly the prescribed half clock. If \(e\) is extra, \(s\) is fixed or Gaussian; if \(s\) is extra, \(e\) is Gaussian. This is a finite catalogue of \(s,e\), not a finiteness statement about the full tableau or about a spare nonfixed clean abscissa on the fixed-\(e\) branch.

Run the shared verifier and the Python replay. The symbolic primitive, both mismatch cases and the fixed-field omission checks support the written original-tableau argument; the unrestricted real ERK12 interval remains 19–20.
