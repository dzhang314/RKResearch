# One pure rank-two fibre is impossible in the solitary-defect chart

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, suppose the forward quadratic defect is solitary. Then there must be at least **two** pure rank-two numerical fibres. This removes all three one-rank-two inventories in the [local pure-rank census](../erk12-late-surplus-one-adjoint-solitary-local-pure-ranks/README.md), whether its spreading polynomial $D_2$ vanishes or not. Together with the [complete five-active exclusion](../erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-nonfixed-exclusion/README.md), the only remaining solitary possibilities have $D_2=0$, exactly four cubic-active labels, and either two or three pure rank-two fibres. The unrestricted real stage interval is still 19–20.

## The first discrepancy must follow four aligned nonzero clean labels

Use the normalized original-stage recurrence $Z=C/s,L=A/s$, where $s$ is the first nonzero clean abscissa. As before put
\[
 P(X)=X^2(X-2)/4,\quad B=(X-2)P,\quad H=I_B,\quad J=5H/4,\quad
 K_0=-X^2(6X^2-23X+21)/12,
\]
where $I_p(X)=\int_0^X p(t)\,dt$. The pure vectors are $v,\chi$, with $u=(Z-2I)v$, $k=\chi+(Z+7I)u/4$. On every dirty stage $d=d_f\ne0,v=0$, and $d=0$ on every clean stage. The pure space $F_6$ is exactly $\mathbb R d+v\mathcal P_3(Z)+\chi\mathcal P_1(Z)$, of dimension seven. Let
\[
 \mathbf S=B(\mathbf z)-B(f/s)d/d_f-u,\qquad \mathbf U=L\mathbf S.
\]
On clean stages $U=H(z)-4k/5$, and on dirty stages $U=-4\chi/5$. These are exact original fourth-moment identities, not assumptions on later profiles. In particular $S$ is zero on every dirty stage. When the earlier scalar profile is aligned ($S=0$) and $U=0$, the clean values at nonzero $z\ne2$ are $v=P(z),\chi=K_0(z),k=J(z)$, while at 2 the two stipulated resonance classes have $u=0,k=\chi=J(2)=1/3$. Until the first nonzero $U$, all dirty marks $\chi$ vanish.

There exist first physical indices $p<q$ with $S_p\ne0$ and $U_q\ne0$. The nonpivot argument of the [late discrepancy proof](../erk12-late-surplus-one-adjoint-solitary-five-active-late-discrepancy/README.md#all-physical-rows-before-the-first-complete-positive-fixed-score-are-independent-within-their-numerical-fibres) is independent of its five-active hypothesis: the scalar model of $L\mathbf U$ is $I_H$, strictly positive at every nonzero real argument, and each of the six nonzero fixed physical labels has a nonzero compensated evaluation of every grade-six input. Hence all rows through $q$ are nonpivots, and at index $q$ **no nonzero fixed fibre has exhausted its full local nonpivot basis**. Also no individually truthful nonzero clean row occurs through $q$, since its $L\mathbf U$ value would be the nonzero scalar value while the strict inputs of $U$ are still zero. This includes the endpoint as a nonzero fixed label, without requiring individual weight positivity.

For each real parameter $a$, the true masked polynomial input of $Q_a(X)=(X-a)B'(X)$ satisfies
\[
               L\mathbf Q_a=(Z-aI)\mathbf S-\mathbf U .
\]
This identity follows from the same solitary fourth-moment formula as in the [early-chronology proof](../erk12-late-surplus-one-adjoint-solitary-five-active-early-chronology/README.md#four-aligned-labels-are-impossible-hence-a-repeat-of-the-third-label-is-compulsory), including the dirty-row comparison. The proof of that identity uses no particular rank-two inventory. Prior to the first clean label outside $0,1,2$, the input $Q_a$ is zero on all earlier clean labels and on every dirty stage for every $a$. At a putative first discrepancy the current $U=0$; choosing $a\ne z_p$ then gives $S_p=0$. Thus the first occurrence of a third nonzero clean label $x$ is aligned. If there were a first discrepancy before or at the first fourth distinct nonzero label, use $a=x$: again $LQ_x=0$ and $U=0$, forcing the mismatch at a **repeat** of the third label $x$. This would give a second rank-two pure fibre, because its two observed profiles have the same nonzero $k=J(x)$ but different cubic values ($x\ne0,2$). Under the one-rank-two hypothesis this is impossible. Therefore at least four aligned distinct nonzero clean labels, including the original two resonance classes at 2, precede the first discrepancy.

## The first discrepancy and the first advance require two different unused active labels

A pure-active numerical label means one with some nonzero restriction of $v$ or $\chi$. The sum of the local pure ranks is seven. If there is just one rank-two fibre, then exactly six distinct labels are pure-active, one of rank two and five of rank one. Before $p$ every nonzero clean label is aligned and active in $v$ or $\chi$, and all dirty profiles have zero $v,\chi$. Through $q$, no individually truthful nonzero clean row occurs.

At the first nonzero $S$, the current clean row cannot be at 2 (the factor $Z-2I$ kills its cubic). Nor can it be at any previously sampled ordinary active nonzero clean label: the pure rank there is one, and the value of the linear combination $k$ on its nonzero pure profiles is the same nonzero $J(z)$, since $U=0$. This fixes the entire pure pair on that fibre. The original numerical origin may change from a zero profile for the first time, but then it is a **new pure-active label**, with $v\ne0$ and $k=0$. Thus the first discrepancy consumes a previously unused pure-active label, denote it $b$. If $b\ne0$, its nonzero $k=J(b)$ makes it active even when its cubic vanishes.

The first nonzero $U$ at row $q$ must consume another new pure-active label. To verify this, consider any already sampled active fibre.

* At 2, the two early distinct pure profiles have been sampled, along with stage two if dirty shares that label. At a nonfixed 2 these already exhaust its full local rank. At a fixed 2 a new row at $q$ would exhaust the one remaining local dimension, impossible by the nonzero compensated $L\mathbf U$ argument. This also covers a new dirty profile there.
* At any other already sampled active **nonzero** label, the local pure rank is one. Its earlier active row (and the initial dirty row if shared) exhausts the local $E_6$ rank when the label is nonfixed. When fixed, one further independent row would exhaust its full basis too early. This does not assume that a fixed fibre on which only $\chi$ is active has a unique nonzero clean mark. It also covers a changed dirty occurrence there: any such original row is subject to the same local rank count.
* If the origin has become active earlier, its first nonzero pure profile has $k=0$ (since $U=0$ and $J(0)=0$). The origin, not the rank-two resonance, has rank one in the pure pair. The linear combination $k$ consequently vanishes on its entire numerical fibre. Every stage there is clean because $f\ne0$; hence $U=0$ on that fibre even without using a nonzero primitive value at zero.

These exhaust the already sampled active labels, clean or dirty. A new $U\ne0$ on a dirty row has $\chi\ne0$ and is active. A new clean row with $U\ne0$ and no pure activity would be truthful, impossible at a nonzero label through $q$ and giving $U=0$ at zero. Thus the stage at $q$ indeed lies on a previously unused active label $h\ne b$.

There were at least four aligned active labels before $p$. The budget of six active labels now forces exactly four, say $1,2,x,y$, before $p$, and no further active label can intervene between $p$ and $q$. All nonzero $S$ values strictly before $q$ must therefore lie at $b$: on the four aligned ordinary labels the same $k=J$ and one-dimensional pure restriction hold through the last stage before $q$, and $S=0$ at 2 and on every dirty row. The origin can change only if it is the new label $b$. This argument counts active numerical fibres rather than individual original physical stages; no shortened tableau is substituted.

## The actual sixth-grade commutator cannot perform that advance

The restriction of $F_6$ to stage two, the four aligned nonzero labels $1,2,x,y$ and the two different resonance classes at 2 has rank six. Indeed the stage-two read kills the separate $d$ coefficient; comparing the two clean profiles at 2 kills the value at 2 of the cubic multiplier. On the resulting clean space, vectors are $uQ_2(Z)+kD_1(Z)$ with polynomial degrees at most two and one. On the four aligned labels these agree with $BQ_2+JD_1$. Those polynomials form exactly $X^2\mathcal P_4$: after dividing by $X^2$, the quadratic $(X-2)^2/4$ and the cubic $J/X^2$ are coprime, because $J(2)\ne0$. A dependence would force the quadratic to divide the affine $D_1$, hence both polynomials zero. The dimensions are both five. Evaluation at the four distinct nonzero labels has rank four, proving the stated total rank six. Its kernel in $F_6$ is a line.

The genuine zero-model integration discrepancy
\[
                    \mathbf R=(ZL-LZ-L^2)\mathbf S\in F_6
\]
vanishes on all physical rows through $p$, and lies on that kernel line. On the candidate first new advance at $h$, its original predecessor reads give
\[
                    R_q=(h-b)U_q\ne0,
\]
because $L(Z\mathbf S)_q=b U_q$ and $L\mathbf U_q=0$.

We show that $R_p=0$ already implies $\mathbf R=0$, in both possible cases of the first new active label.

**If $b\ne0$.** It is distinct from 2. The true sixth-grade vector used in the [four-aligned-label exclusion](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md#a-second-independent-column-will-exceed-the-rank) is
\[
 \mathbf G=L\chi+v-(Z-2I)(6Z-17I)v/3-(Z-3I)\chi.
\]
On all the sampled early aligned rows it vanishes. At the first mismatch, let $\delta=u_p-B(b)=-S_p\ne0$. Its true clean moment calculation (earlier $\chi$ equals $K_0$ on clean stages and zero on dirty stages) gives $G_p=\delta b(b-2)/4\ne0$. Importantly this formula did not require $v_p\ne0$: here $b$ may be a label with only the fifth mark active. Thus $\mathbf G$ is a member of the one-dimensional kernel with nonzero evaluation at $p$. A member of that line vanishing at $p$ must be zero.

**If $b=0$.** Use the unique decomposition
\[
   BQ_2+JD_1=X^2(X-1)(X-2)(X-x)(X-y)
\]
in the same five-dimensional space. At $X=0$ after division by $X^2$, $B/X^2=1$ and $J/X^2=0$, so $Q_2(0)=2xy\ne0$. Its true pure lift $uQ_2(Z)+kD_1(Z)$ vanishes on the six early sampled evaluations. But on the changed origin at $p$, $k=0$ and $u_p=-2v_p\ne0$; its value equals $-4xy v_p\ne0$. This is again a member of the kernel line with nonzero evaluation at $p$.

In either case $\mathbf R=0$, contradicting $R_q\ne0$. This excludes every solitary inventory with exactly one rank-two fibre, including the possibilities with a $\chi$-only active origin or a shared dirty mark. The replay audits the finite rank counts, the masked primitive identity, the nonzero-label discrepancy calculation and the origin lift. It is a written exact proof, not a native Lean result.
