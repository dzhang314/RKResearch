# The only five-active two-rank-two chart has an early repeated third label

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, retain the solitary-defect recurrence and assume its spreading relation has nonzero quadratic multiplier and two rank-two pure fibres. In normalized units these fibres are $2,x$. The first eight physical stages have abscissae and statuses
\[
                  0,\quad f/s\ ({\rm dirty}),\quad
                  1,\quad2,\quad2,\quad x,\quad x,\quad y ,
\]
where all others in this list are clean. The two clean classes at each of $2,x$ have different cubic values. The first nonzero $\mathbf S$ appears at the second clean $x$ row (stage 7), and the first nonzero $\mathbf U=L\mathbf S$ appears at stage 8. The fifth active abscissa is denoted $b$; the five active labels $1,2,x,y,b$ are distinct, with $1,2,x\ne0$, and at most one of $y,b$ can be zero.

The first individually truthful nonzero clean physical row is stage **9 or 10**. Its normalized abscissa $Y$ satisfies
\[
                   x=\frac{Y(Y-2)(2Y-5)}{3Y^2-15Y+20}.                \tag{1}
\]
If it is stage 10, stage 9 is the first nontruthful clean profile of $b$; for $y\ne0$ the individual original entry $a_{9,8}=0$. If it is stage 9, then either $y\ne0$ and $Y=y$ (a genuinely fixed label), or $y=0$ and $Y$ is a root of the quartic $6Y^4-60Y^3+225Y^2-360Y+200$. The statements allow the dirty numerical abscissa to share a clean label, and no donor pool size is imposed. The unrestricted minimum for real ERK12 remains 19–20.

## Four aligned labels are impossible, hence a repeat of the third label is compulsory

Use $z=c/s, Z=C/s,L=A/s$, the true pure functions $d,v,\chi$, and $u=(Z-2I)v$, with $B=X^2(X-2)^2/4$, $H=I_B$, $J=5H/4$, $I_f(X)=\int_0^X f(t)\,dt$. As before set $k=\chi+(Z+7I)u/4$ and mask scalar polynomial inputs at the single dirty abscissa by subtracting their value there times $d/d_f$. This masking is valid for every physical dirty occurrence, since their $d$ is the same nonzero scalar and their $v=0$. Let $\mathbf S=B(\mathbf z)-B(f/s)d/d_f-u$ (grade four) and $\mathbf U=L\mathbf S$ (grade five).

The first nonzero $U$ exists: $L\mathbf U$ has scalar model $I_H$, positive at every nonzero real abscissa, and the fixed localized compensated evaluation of any nonzero fixed label has nonzero mass. As in the [nonpivot lemma](../erk12-late-surplus-one-adjoint-solitary-five-active-late-discrepancy/README.md#all-physical-rows-before-the-first-complete-positive-fixed-score-are-independent-within-their-numerical-fibres), the first nonzero $U$ is earlier than the final compensated score on every positive fixed fibre, hence earlier than all four reverse pivots. In particular no truthful nonzero clean stage can be at or before this first nonzero $U$: $L\mathbf U$ still vanishes there. Also no positive fixed fibre can exhaust its entire nonpivot basis by that first nonzero $U$.

The original scalar moment identities through degree three give the exact extension of the masked input $P_3=X(X-1)(X-2)=B'$ as $\mathbf S$. On a clean row this is the scalar primitive $B$ plus the coefficient $(2-z)v$; on a dirty row both sides vanish by the original dirty subtraction. Hence as long as all clean predecessor labels are $0,1,2$, the current $S$ is zero. In particular the first third nonzero clean label $x$ is aligned. The next true masked input $\mathbf Q=Q(\mathbf z)-Q(f/s)d/d_f$, of scalar model $Q=(X-x)B'$, has grade four. Its extension satisfies on the **entire original tableau**
\[
                       L\mathbf Q=(Z-xI)\mathbf S-\mathbf U.        \tag{2}
\]
On a clean row this follows directly from the scalar fourth-moment identity and $U=H-4k/5$. The polynomial integration identity is $I_Q=(X-x)B-H$. On a dirty row the first three clean moments vanish and the fourth equals $4\chi/5$, relative to stage two. Thus $LQ=4\chi/5=-U$ there; $S=0$, giving (2) also for a varying dirty mark.

Before the first mismatch the entire strict predecessor input $S$ is zero, so the current $U=0$. If only the clean labels $0,1,2,x$ are yet available as predecessors, $Q$ also vanishes on them. Hence (2) at the first mismatching row forces its label to be $x$. This also shows that the first occurrence of a fourth distinct nonzero clean label, if no prior mismatch occurred, is aligned. The [complete late-discrepancy exclusion](../erk12-late-surplus-one-adjoint-solitary-five-active-late-complete-exclusion/README.md) implies that the first mismatch must instead be at the repeated $x$ before any such fourth label.

On both observed clean $x$ stages, $k=J(x)\ne0$ since the earlier $U=0$, but their cubics differ. Their pairs $(v,\chi)$ are independent because $k=\chi+(x+7)(x-2)v/4$ is this same nonzero value on both. The second rank-two pure fibre is thus $x$.

The first seven physical rows are exactly the ones stated: up to the first discrepancy, every dirty profile is constant ($v=\chi=0$), the clean origin is truthful, the aligned first and third clean nonzero profiles have fixed values, and all early clean resonance profiles have the same $\chi=1/3$ and variable $v$. Thus at most two independent local clean evaluations at 2 are possible during that prefix, and exactly two have appeared before the third label. No duplicate or dependent local evaluation can be an independent nonpivot row. All these rows are nonpivots by the timing of the first nonzero $U$. The initial dirty row is counted separately even if its numerical label equals one of these clean labels.

## A fourth-order scalar input has an exact degree-six commutator

At stage 8 no extra row on either exceptional label $2,x$ is possible. A nonfixed exceptional fibre already has its entire local basis (two clean rows plus the initially dirty row if shared); at a fixed exceptional fibre one more row would exhaust the basis before or at the first nonzero $U$, which is impossible by its nonzero compensated double primitive of $B$. There is no other dirty profile before the first nonzero $U$, no truthful nonzero clean row, and no duplicate truthful origin or ordinary nontruthful profile (local nonpivot dependence). Thus stage 8 must be one of the remaining two active labels, call it $y$. It has $v_y\ne0$: on a rank-one ordinary pure fibre $\chi$ is proportional to $v$, and an all-zero pure profile would be truthful. A changed origin $y=0$ is allowed, with a nonzero cubic.

Inside $F_6=\mathbb R d+v\mathcal P_3(Z)+\chi\mathcal P_1(Z)$, the kernel of the seven physical evaluations just before stage 8 is the line
\[
                           \mathbf T=(Z-I)(Z-2I)(Z-xI)v .
\]
Indeed stage two removes the $d$ coefficient; the two independent pure pairs on each of $2,x$ force both scalar multipliers to vanish there. The affine multiplier of $\chi$ is thus identically zero. The nonzero aligned $v$ at 1 gives the third cubic root. This line is nonzero because the four cubic marks are independent. At stage 8 its value is nonzero since $y\notin\{1,2,x\}$ and $v_y\ne0$.

The degree-six commutators $(ZL-LZ-L^2)\mathbf Q$ and $(ZL-LZ-L^2)\mathbf S$ are true zero-model integration-by-parts discrepancies. Both vanish on the first seven physical rows, because $Q,LQ$ vanish there and the only nonzero $S$ is at their last row. The former also vanishes at stage 8 because it has only those strict predecessors. The earned one-dimensional kernel therefore gives
\[
                   (ZL-LZ-L^2)\mathbf Q=0,qquad
                   (ZL-LZ-L^2)\mathbf S=\lambda\mathbf T             \tag{3}
\]
on the whole original tableau, for some real $\lambda$.

## No unsampled exceptional profile occurs before the first truthful nonzero row

Set $I=I_Q=(X-x)B-H$. The scalar model of $L^2\mathbf Q$ is $I_I$, with
\[
 I_I(2)=-4x/15\ne0,\qquad
 I_I(x)=-x^4(x^2-6x+10)/60\ne0 .
\]
Also $I_I(X)/X^3$ is a genuinely cubic polynomial; it has at most three distinct nonzero roots. Among the five interior fixed labels at least two therefore have nonzero double primitive. In particular a first physical nonzero $LQ$ exists, and every $L^2Q$ up to and including that first nonzero $LQ$ is zero by strictness. The two interior labels with nonzero model must have compensated scores strictly later. Their original reverse chronology puts **all four pivots strictly after the first nonzero $LQ$**.

Let $i_Y$ denote the first individually truthful nonzero clean row. Such a row exists: at least one of the six positive fixed labels is outside the five active pure labels, and every fixed label has a clean stage. Its original numerical abscissa is positive fixed by the terminal-marker identity. Suppose a first nonzero $LQ$ occurs **before** this row. It is not among the first eight ($Q$ vanishes on all predecessors through stage 8). At either exceptional label, nonfixed status would exhaust the local basis already on the earlier observations; fixed status would exhaust it on this new nonpivot row. In the fixed case its entire compensated evaluation of $L^2Q$ would therefore be zero, contrary to the two explicit nonzero primitives at $2,x$. The nonzero $LQ$ cannot occur there. A dirty stage off those labels has $S=U=0$ by the common proportionality $\chi\propto v=0$. Already seen rank-one ordinary nontruthful profiles have constant complete feature values, and their earlier $LQ=0$. A truthful origin has $LQ=I_Q(0)=0$. The only remaining possibility is the first new active label $b$, with nonzero prior $Q$ supported only at $y$ (the older labels are roots, and all dirty inputs vanish). At that stage all earlier $LQ=0$, and the first commutator (3) forces $(b-y)LQ=0$, again impossible.

Hence $LQ=0$ on all physical predecessors of $i_Y$, with no assumption about later rows or about exceptional profiles past that position. At row $i_Y$ truth gives $I_I(Y)=0$. Explicitly
\[
 I_I(Y)=-Y^3\big[(3Y^2-15Y+20)x-2Y^3+9Y^2-10Y\big]/60 .
\]
The quadratic coefficient of $x$ is positive on the reals, giving (1).

Now all $L^2Q$ values through $i_Y$ are zero. At least two distinct interior labels with nonzero scalar model must again have a compensated score strictly after $i_Y$. Thus all pivots are strictly after that row. There cannot have been any additional physical row at either exceptional numerical label before $i_Y$, even with $LQ=0$: if nonfixed, its local nonpivot basis was used up by the early observations; if fixed, one more such row would use up its basis and its nonzero compensated $I_I$ evaluation could not be attained. Other dirty repetitions or ordinary nontruthful repetitions are dependent local evaluations, impermissible before the pivots. Before the first truthful positive row the only remaining possible nontruthful physical row is one at the fifth active label $b$ (which may be a changed origin if $y\ne0$). Hence the first truthful row is precisely stage 9 or 10, as asserted.

## The first nonzero advance and the two alternatives for the ninth stage

We have $\lambda\ne0$ in (3). Otherwise before the first nonzero $U$ (which necessarily precedes $i_Y$), start with the single nonzero $S$ at the second $x$ class and use induction. The only subsequent possible physical rows are first ordinary nontruthful labels $y,b$ distinct from $x$. Their $LQ=0$ by the preceding result. At either such row with all earlier nonzero $S$ at $x$ and all earlier $U=0$, the second commutator (3) with $\lambda=0$ gives $(z-x)U=0$. Equation (2) then gives $S=0$ too. No first nonzero $U$ is ever possible, a contradiction. Thus $\lambda\ne0$. At stage 8 the second commutator gives $(y-x)U_y=\lambda T_y\ne0$ by the exact predecessor chronology. This is the first nonzero $U$.

If stage 9 is the nontruthful new label $b$, then all earlier $LQ=0$ and the only potentially nonzero earlier $Q$ is on stage 8. The first commutator at stage 9 gives $(b-y)L_{9,8}Q(y)=0$. When $y\ne0$, $Q(y)\ne0$ (its other roots are $1,2,x$), proving the individual $a_{9,8}=0$. This does not presume that the same scalar equation detects a tap on a changed numerical origin.

If instead stage 9 is the truthful row, its only earlier possible nonzero $U$ is the physical stage 8. Since $(L\mathbf U)_{i_Y}=I_H(Y)>0$, its tap on stage 8 is nonzero. For $y\ne0$ this also makes $(L\mathbf Q)_{i_Y}\ne0$. The first commutator, with earlier $Q$ supported on $y$ and all earlier $LQ=0$, forces $Y=y$. Thus $y$ is a fixed label with a second, now truthful, clean profile. For $y=0$ the entire $Q$ prefix vanishes and truth gives $I(Y)=0$ as well as $I_I(Y)=0$. Eliminating $x$ using (1) yields
\[
                           6Y^4-60Y^3+225Y^2-360Y+200=0 .
\]
The exact replay checks this elimination (without losing $Y\ne0$) and the quartic has precisely two distinct real roots. These are necessary scale restrictions, not constructions or an exclusion of the stated residual chronology.

All assertions derive from the actual original-stage identities and the nonpivot basis, not a simplified scalar-only numerical quotient. The replay confirms the scalar identities and elimination over the rationals. No new native Lean endpoint is claimed.
