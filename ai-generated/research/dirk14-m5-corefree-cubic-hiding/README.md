# Real DIRK14, width 19, M₅ surplus: the actual cubic is hidden even at the reverse pole

This excludes the **visible cubic** in the core-free reverse M₅ chart. It is not an exclusion of the entire M₅ chart, nor of all real 19-stage tableaux. Individual ordinary or reverse weights are not assumed to have any sign. All indices refer to physical rows; no stage is merged.

Use the precise terminal-one, C(2), full-E₁₁ chart of the [M₅ local refund](../dirk14-m5-corefree-local-grade-nine-refund/README.md). Grades are tree size minus one. In particular $e_s\in E_7$, $c_s=1$, $b_s\ne0$, $Ae_s=0$, the actual first row is zero, and $F_6,F_7$ vanish at both physical endpoints. The actual scalar and pure grades pay products and polynomial models through total grade 13. Use the dimensions and the reverse bands in that packet, including
$$
 M_5=q\mathcal P_3,quad M_6=q\mathcal P_4,quad
 M_7^0=q\mathcal P_5,quad M_4=qL\mathcal P_1,quad M_3=\mathbb R(qL),
$$
where $0\ne L\in\mathcal P_1$, $d=qL(c)$ is the actual reflected cubic, and $q$ has at least seven distinct supported clocks. In the actual reversed chronology the reflected errors of grades one and two vanish, and the literal first reversed row is zero by the grade-one identity and $b_s\ne0$.

Write $U=U_f$, of dimension $z$, for the forward invariant core in $F_6$. In addition to the displayed $E_8$ band in the companion, use the low forward strip and backward caps from the same one-escape argument:
$$
 F_6=U\oplus w\mathcal P_{4-z},\quad F_7=U\oplus w\mathcal P_{5-z},
 \quad F_j\subset U\oplus w\mathcal P_{j-2-z}\quad(j\le 6).
$$
The head $w$ is orthogonal to $U$ separately at each clock. These caps use the independent supported head powers, not a description of the extra actual mode in $E_9$. The literal relation is
$$
 e_s=G(c)+u_s+wS(c),\quad G=xD,\quad D=L_7'/56,\quad
 \deg S\le 5-z,\qquad u_s\in U .
$$
Here $L_j$ denotes the shifted Legendre polynomial with $L_j(1)=1$. The exact fixed Lobatto grid is $\Lambda=\{0,1\}\cup D^{-1}(0)$. A **clean row** is one at which $U$ and $w$ vanish. It must have clock in $\Lambda$, and its clock-one row, if any, is the literal terminal. The numerical $B_{12}=\mathbb R^{19}$ of the companion has local trace span $1,U,w$ at every numerical clock. Thus every subset of any one clock has full trace rank; in particular there is at most one clean physical row at each clock, and at most $2+\dim U|_t$ physical rows on a clock $t$. The number $m$ of distinct supported head labels is at least $11-z$.

We use the true low pure strict gains $f_3=1,f_4\ge2,f_5\ge f_4+1$. For clarity, the same forward core cap $z\le2$ applies here without the M₄ high ranks. The outgoing three-detector proof gives $z\le3$: three detected nonzero clocks exist by the signed scalar square test, and the three independent primitives, on $x(x-a)(x-b)(x-t)\mathcal P_2$, must fit in $F_7/U$. If $z=3$ and $f_4\ge3$, the backward cap makes $F_4=U$; its outgoing two-detector rank forces $f_5\ge5$, against the cap four. For $z=3,f_4=2$, apply the [forward three-core obstruction](../dirk14-m4-forward-core-at-most-two/README.md), §§1–3. Its only inputs are the real scalar moments, the low $F_4,F_5,F_6,F_7$ bands, node-local chronology, and actual grades through seven. In particular its two cases $F_5=U$ and $F_5=U+w$ and its projected five-debut proof require no $E_9/M_4$ rank identity. In this packet the pre-pole proof below also treats $z=3$ independently; the pole exits use $z\le2$.

## 1. Two local facts and the q-zero cardinal gate

The equality $\operatorname{Ann}M_7^0=E_6+\mathbb R e_s$ is literal. Suppose $f$ is supported on one clock, zero at both literal endpoints, $q(f)=0$, and $bf=0$ coordinatewise. It annihilates $M_7^0$, so write $f=p(c)+g+\lambda e_s$ with $g\in F_6$ and $\deg p\le6$. At the origin $p(0)=0$. Pair with $b(1-c)c^j$ for $0\le j\le5$. Both the pure $F_6$ term and the terminal term vanish, and the six fixed $x(1-x)$-weighted polynomial moments give $p/x=0$. The terminal coordinate then gives $\lambda=0$. Thus $f\in F_6$, and its localization puts it in $U$. In particular this applies to each non-endpoint coordinate axis with $q_i=b_i=0$. Moreover
$$
             w_i\ne0 \quad\Longrightarrow\quad q_i\ne0. \tag{1}
$$
Indeed $bw\in M_6$ by the genuine grade $6+7=13$ read; a $q$-zero, $w$-nonzero row would be $b$-zero. Its axis would be in $U$, contrary to $w\perp U$. The physical endpoints already have $w=0$.

Put $H=L_6+L_7$. In the actual direct $E_8$ band of the companion, a genuine $F_8$ vector has scalar component a multiple of $H$: its $\mathcal P_7$ component vanishes at zero and has its moments through degree five zero (paid grade $8+5=13$). The other $E_8$ columns are genuine terminal-zero $F_8$. If the vector is terminal-zero, that scalar coefficient is zero since $H(1)=2$. In particular a localized endpoint-zero $F_8$ vector belongs to $U$: its remaining head polynomial of degree $\le6-z$ would vanish at all $m-1\ge10-z$ other head labels.

**Cardinal gate.** There cannot be three distinct proper clean clocks with $q_i=0$ and $b_i\ne0$ at their physical rows. To see this, define the standard real Lobatto weights $\beta_t=\int_0^1 \ell_t$ using the degree-seven cardinal $\ell_t$ for $\Lambda$. They integrate degree 13 by dividing by $(x-1)G$ and using the six Jacobi moments of $D$. They are positive by testing $x(1-x)(D/(x-t))^2$ at a proper node $t$, and $(1-x)D^2,xD^2$ at the endpoints. This does not determine any individual tableau weight.

For a proposed proper clean row $i$ with $q_i=0,b_i\ne0$, the axis $e_i$ belongs to $E_6+\mathbb R e_s\subset E_7$. Its genuine grade-seven model is $(b_i/\beta_{c_i})\ell_{c_i}$. Both models have the same root-anchored value at zero and the same paid moments against all polynomials of degree at most six; for their difference $P$, test against $P/x$, a polynomial of degree at most six, to prove zero. Then $Ae_i$ at any clean row of clock $x$ has the form $(b_i/\beta_{c_i})J\ell_{c_i}(x)+\lambda H(x)$, with only the single $F_8$ leak just established. Choose $i$ latest among the three literal rows, with clock $t$, and call the two earlier clocks $a,b$. Triangularity forces zero at $a,b$. This requires
$$
 J\ell_t(a)H(b)-J\ell_t(b)H(a)=0.
$$
The replay checks all 120 ordered triples of distinct proper roots, after replacing $\ell_t$ by its monic numerator. Their determinant product is 305 modulo 1361, nonzero. This proves the gate over the reals.

## 2. Genuine cubic hiding off the reverse pole

Let $h=Ac^2-c^3/3\in F_3$. Write this section's polynomials $L,Q$ in the reflected clock $y=1-c$; the bands remain the same. With $v$ the actual $b$ column in the reversed chronology and $N$ the actual reversed transpose, genuine products give
$$
 vh=\kappa d\in M_3,\qquad dh=qQ(y)\in M_6,\quad \deg Q\le4.
$$
In particular $q(Q-Lh)=0$ coordinatewise. Set $\theta=v(Q-Lh)$. On its physical support $q=0$, $v\ne0$, and $h=0$ from $vh=\kappa qL$; hence $\theta=vQ$ there. Equation (1) gives $w=0$ there. In fact $\theta=vQ$ on **all** $q$-zero rows, and for every polynomial $P$ of degree at most nine,
$$
                 \sum_i \theta_i P(y_i)=\int_0^1 Q(y)P(y)\,dy . \tag{2}
$$
Indeed $v L h P$ vanishes in the sum by $vh\in M_3$ and $\deg LP\le10$; the other term is a true scalar degree at most 13. This is a signed identity. In particular no positivity argument charges $Q$ twice beyond the paid degree.

Suppose $Q\ne0$. If $z\ge2$ then $h\in U$ by the $F_3$ cap. If its support uses at most two clocks, $Q$ vanishes at at least five other $q$ labels, impossible. The only remaining $z\ge2$ possibility is $z=3$, with nonzero $h$ on each of the three distinct one-dimensional local lines of $U$. In this case $vh=0$: a nonzero multiple of $d=qL$ would use at least six labels, whereas $h$ uses only three. Thus at every $\theta$-active row $U=0$ there as well, because the one local $U$ line is generated by the local $h$. All such rows are clean.

For $z\le1$, a $\theta$-active row is clean except possibly at the one core clock $\tau$. Its possible support is therefore the fixed grid plus one extra numeric clock. Comparing (2) with the standard Lobatto weights applied to $QP$ identifies the pooled $\theta$-weights on this union: the degree-nine tests separate these at most nine sites. They equal $\beta_t Q(t)$ on the reflected grid and zero off it. If $\tau$ is off-grid, a $w$-zero row there satisfies $u_s=-G(\tau)\ne0$ by the terminal identity. The one core vector then has the same value on all those $w$-zero rows. Full $B_{12}$ trace means there is at most one such row, so the zero pool precludes any physical $\theta$-support there. Thus in all cases the actual $\theta$-support lies on the fixed grid. The cardinal gate gives at most two distinct proper clean $\theta$-labels, and there is at most one additional proper core label, so at least three of the six proper roots are zeros of $Q$.

As $Q$ has degree at most four and the grid has eight sites, (2) and the nonzero $\beta_t$ ensure a physically active $\theta$-label with $y\ne0$. Take the literal first nonzero pivot of $y\theta$ in the reflected chronology, at $a\ne0$. This label is in the grid (which is symmetric under $x\mapsto1-x$), and $Q(a)\ne0$.
For $j=1,2$,
$$
 N(Y^j\theta)-v J[y^j Q](y)\in M_7^0,
 \qquad (YN-NY-N^2)(Y\theta)\in M_7^0 .
$$
The primitive on the $vQ$ part uses scalar input degree at most six and the commutator uses at most five plus two. The correction $v L h$ starts in $M_3$ before the $L$ and scalar shifts, so all advances again cost at most seven. The scalar commutator identity is $yJ-Jy=J^2$, using only true reverse polynomial primitive errors and the one-step flag. The terminal-zero cut is valid on the true reflected origin: its row is zero and the primitive model starts at zero. At the chosen $q$-zero pivot all these errors vanish. Its commutator is minus the literal diagonal squared times the nonzero pivot, so the diagonal is zero. Both actual primitives vanish at that row by chronology, and the nonzero physical $v$ gives $J[yQ](a)=J[y^2Q](a)=0$.

Choose any three distinct interior roots of $Q$, let $R$ be their monic hull and write $Q=R(\alpha+\gamma y)$. At $a$ the two equations have determinant
$$
         J[yR](a)J[y^3R](a)-J[y^2R](a)^2 .
$$
The 80 fixed choices of a root triple and another nonzero grid node have determinant product 1272 modulo 1361. This is nonzero, contradicting $Q\ne0$. Thus $dh=0$. Also $bh=0$ pointwise: if $\kappa\ne0$, any nonzero $d_i$ would force $b_i h_i\ne0$ and then $d_i h_i\ne0$.

If $L$ is constant this already gives $qh=0$. In the affine case $qh=0$ away from its only possible zero $\rho$ (now again in forward clock $c$). In either case $h\in U$, also for $z\le1$: express it as $u+wT(c)$ with $\deg T\le1-z$, using the $F_3$ cap. On every supported head label except the at most $z$ core clocks and the one reverse pole, $q_i\ne0$ by (1), hence $h_i=0$. There are strictly more such labels than $\deg T$, so $T=0$. Since the first actual nonzero proper clock has nonzero $h$ by C(2), this also excludes $z=0$.

## 3. A common true grade-four clean-contrast exit

The following paid gate will be used below. Suppose $P\mid G$ is a nonzero degree-four polynomial and $R_0\in E_4$ has genuine model $P$, is supported on clean rows, and equals $P(c)$ there. Suppose $q_i=0$ on its support. Then it is impossible.

Indeed that support is among the three remaining distinct roots of $G$ and the true terminal. It must use all four labels: if at most three, multiply by the hull (degree at most three) to obtain a literal zero vector of grade at most seven with nonzero model. Such a model must vanish at zero and its pairing against itself divided by $x$ is paid, giving contradiction by the positive scalar integral. Each proper clean axis in the support has $b_i\ne0$. More explicitly, for any support clock $t$, multiply the original contrast by the hull of the other three support labels, yielding a true grade-seven representative supported at that unique row with nonzero value. Its model is proportional to the fixed Lobatto cardinal at $t$, since $P\mid G$. Pairing with $b$ and comparing to the scalar model gives $b_i=\beta_t\ne0$, including at the endpoints if needed. If all three nonterminal support clocks are proper, the cardinal gate exits.

Otherwise the support is the two endpoints and two proper clocks $a,b$, in that physical order among the proper clocks. The input $cR_0$ refunds the diagonal at $a$ by its genuine $F_7$ commutator. For $c(c-a)R_0$ the commutator costs $F_8$: its known zero at the earlier $a$ forces its single scalar leak to be zero, since $H(a)\ne0$, checked below. This refunds the actual diagonal at $b$. The terminal diagonal is already zero from $Ae_s=0$. The highest three primitive tests have the same $H$ coefficient, since their cubic multipliers differ by degree at most two and the primitive of their difference is through grade seven. The literal primitive values at the appropriate pivots are zero by chronology and the zero diagonals. They give the six scalar equations
$$
\begin{aligned}
 J[xP](a)&=J[x^2P](a)=J[x(x-a)P](b) =0,\\
 J[x^3P](a)+\lambda H(a)&=J[x^2(x-a)P](b)+\lambda H(b)
 =J[x(x-a)(x-b)P](1)+\lambda H(1)=0 .
\end{aligned}
$$
All 30 fixed ordered pairs of proper roots give nonsingular six-by-six matrices on the five coefficients of $P$ and $\lambda$, with determinant product 520 modulo 1361. This argument needs no actual grade-nine scalar band; the third diagonal is literal.

We will produce such a contrast by annihilation. More generally if an $E_4$ contrast is supported on the four candidate grid labels plus possibly the pole, then $\sum_{c_i=t}q_iR_{0,i}=0$ at each of these at most five labels: the powers through degree four of the contrast are genuine through $E_8$, which $q$ annihilates, and Vandermonde separates the labels. On any sole supported clean row this means $q_i=0$. We may also use $q(R_0^2)=0$ because its square costs eight.

## 4. A physically visible pole cannot carry the cubic

Assume affine $L$ and $qh\ne0$ at $\rho$. Let $I$ be all physical rows at $\rho$ with $h_i\ne0$, whether $q_i$ is zero or not. Both endpoints are excluded from $I$. They all have $b_i=0$. The local fact in §1 puts every vector supported on $I$ and killed by $q$ in $U$. Thus $|I|-1\le z\le2$. The true grade-three and grade-six reads give
$$
      \sum_{i\in I}q_i h_i=\sum_{i\in I}q_i h_i^2=0
$$
because $qh$ vanishes pointwise off $\rho$. In particular $|I|\ge2$. With two nonzero amplitudes at most, each amplitude's pooled $q$ must vanish; if there are three rows with three distinct nonzero $q$-visible amplitudes, the cubic-power read is nonzero by Vandermonde, so $h^3$ is a genuine localized $F_9$ escape in this case.

When all of $U$ is at $\rho$, all physical $h$ is there. Then $Ah$ has nonzero head part. In fact $\rho\ne0$ is the first nonzero physical clock; each stage at that clock preceding the first distinct nonzero clock $a$ has $h=\mu=\rho^3/6$ by C(2), since the previous clocks are only 0 and $\rho$. Such a distinct $a$ exists by scalar quadrature. At its literal row $h=0$. If $T$ is its total tap to earlier $\rho$ rows, its true degree-one and degree-two scalar equations give $\rho(\rho-a)T=-a^3/6$. Thus $(Ah)_a=\mu T\ne0$, while $U$ vanishes there.

### Three dirty pole rows

Here $z=2$ and $U$ is the full kernel of $q|_I$, supported on $I$, by the dimension count. Normalize the grade-four $Ah$ to $v=w+u$ by the $F_4$ cap and the preceding nonzero-head test. The genuine product $hv\in F_7$ gives $\sum_I q_i h_i v_i=0$.

If the $q$-visible amplitudes are all equal, their physical $q$'s sum to zero and the last read gives $q|_I(w)=q|_I(v)=0$. This holds also if one of the three $q_i$'s is zero. Orthogonality to $U$ means $w|_I$ is proportional to $q|_I$, so it is zero. Then $q|_I$ annihilates $1,U,w$ on those three rows, contradicting full trace. Two visible amplitudes cannot have cancelling pools with at most three nonzero $q_i$'s. Thus all three $q_i,h_i$ and all amplitude differences are nonzero. In particular $q|_I(1)\ne0$ by the degree-two Vandermonde with $\sum_I qh=\sum_I qh^2=0$.

Here and in the last pair case below the terminal-zero true square $v^2\in F_8$ has a representation $u_2+wP(c)$ with $\deg P\le4$. Off $\rho$, $U=0$, and this means $w=P(c)$ on head support. There are at least $m-1\ge8$ such labels. Thus the terminal identity gives $G+SP=0$ as a polynomial of degree at most seven. Necessarily $\deg P=4,\deg S=3$, $P\mid G$.

The row $q|_I h$ kills $1,h,v$. Its kernel on the three coordinates is spanned by $1,h$, hence $v|_I=\alpha+\beta h$. The square identity paired on $I$ with $q$ now gives $\alpha^2=P(\rho)\alpha$, canceling $q|_I(1)\ne0$. Subtract $\beta h$ from $v$; the result still has its true grade, and $v|_I=\alpha\in\{0,P(\rho)\}$. Set $R_0=P(c)-v$. Off $I$ one has $v=w$; away from $\rho$, $R_0$ is just the clean contrast. The local trace dimension is at most four, so there is at most one extra physical row at $\rho$.

If $\alpha=0\ne P(\rho)$, then $G(\rho)=0$ by pairing the literal terminal identity on $I$ against $q$: $q|_I(w)=q|_I(v)=0$ and the core is killed. More importantly, the two true $q$-moments of $R_0$ in §3 force a unique extra row with a nonzero value $r$ at $\rho$, and
$$
 P(\rho)q|_I(1)+q_jr=P(\rho)^2q|_I(1)+q_jr^2=0.
$$
The second sum has no contribution off $\rho$ by the per-label first sum and the unique clean rows. Thus $r=P(\rho)$, so $w_j=0$; also $w|_I=0$ by orthogonality. Now four physical rows have local trace in $1,U$ of rank at most three, contradiction.

It remains $\alpha=P(\rho)$, including $P(\rho)=0$. The contrast vanishes on $I$. Any remaining nonzero row at $\rho$ is unique and killed by $q$ by the per-label first sum. Hence $w=0$ there by (1), and $U=0$ off $I$; it is clean. The common quartic gate excludes this case. In particular the genuine $h^3$ grade-nine escape cannot occur.

### Two dirty pole rows, with one forward core

Both $q$'s are nonzero and opposite and both amplitudes equal $\mu\ne0$. Let $H_I=1_I$, a genuine local $F_6$ vector by §1; here it spans $U$, and $h=\mu H_I$. The head values on the pair are opposite by orthogonality and nonzero by full trace. The $q(hv)=0$ read for every genuine $v\in F_4$ says its pair values agree. The $F_4$ cap therefore forces every grade-four head polynomial to vanish at $\rho$. Since $Ah$ has nonzero head, subtract a multiple of $h$ and normalize to obtain the genuine grade-four $v=w(c-\rho)$.

The square $v^2=u_2+wP_5(c)$ is genuine terminal-zero $F_8$, with $\deg P_5\le5$. Both pair values of $v$ are zero and the opposite $w$'s are nonzero, so $P_5(\rho)=0$ and $u_2=0$. Pair differences in the terminal relation give $S(\rho)=0$. On every off-pole head label $(x-\rho)^2G+SP_5=0$, and it vanishes at the active pole too. Since $m\ge10$ and the degree is at most nine, this is an identity. Divide $S$ and $P_5$ by $x-\rho$, giving $G+S_0P=0$ with $\deg P=4,\deg S_0=3$, so $P\mid G$. The true grade-four contrast $P(c)-v-P(\rho)H_I$ vanishes on the pair, agrees with the clean contrast away from $\rho$, and at most one extra row exists at $\rho$. If that row has a nonzero contrast, the per-label $q$-\sum in §3 forces $q_i=0$, hence $w=0$; it is off the mask and therefore clean. Apply the common quartic gate. In this branch the local grade-nine $h w$ has nonzero $q$-read before the exclusion.

### Two dirty pole rows, with both forward cores at the pole

Again write $h=\mu H_I$. Take $u$ as a second core direction orthogonal to $H_I$. On the pair let $u=(r,-r)$, $w=(s,-s)$. Normalize $Ah$ to $v=w+\gamma u+\delta H_I$, genuine grade four. As above $q(hv)=0$ forces $s+\gamma r=0$. If $r=0$ then $s=0$, contradicting the full trace on the pair, so $r\ne0$. In particular here $h u$ is an actual localized grade-nine escape with nonzero $q$-read. No assumption that $s\ne0$ is needed.

The same square/terminal argument off the pole as in the three-row case gives $G+SP=0$, $P\mid G$, $\deg P=4$, with $v^2=u_2+wP$. Shift $v$ by a genuine multiple of $h$ to give both pair values $P(\rho)$; the polynomial $P$ is unchanged since its off-pole fits determine it. Comparing the pair difference in $v^2=u_2+wP$ shows that the coefficient of $u$ in $u_2$ is $\gamma P(\rho)$. On each extra pole row, where $H_I=0$, this makes $v_i^2=P(\rho)v_i$. Thus the contrast $R_0=P(c)-v$ is zero on the dirty pair and on every extra pole row except possible $v_i=0\ne P(\rho)$ rows. There are at most two extras; if two have that property, then $w+\gamma u$ is zero on both extras and on the pair, so these four rows have trace in $1,H_I,u$ of rank at most three, impossible. The one possible remaining row $j$ with nonzero $R_0$ again has $q_j=0,w_j=0$. If $\gamma\ne0$, then $v_j=0$ forces $u_j=0$, hence it is clean.

If $\gamma=0$, the same conclusion still holds. At an internal $j$, $b_j=0$ would make $e_j\in U$ by the local fact, impossible because the restrictions of $H_I,u$ to the pair are independent. Thus $b_j\ne0$ (at the true terminal this holds by hypothesis, and the true origin is clean already). Any other extra pole row $k$, if it exists, has $v_k=P(\rho)\ne0$ and therefore $w_k=P(\rho)$. The true scalar moment $b(u w)=0$ (paid grade 12) then forces $b_k u_k=0$: the pair weights are zero, $w_j=0$, and $u$ has no support off this clock. The paid $bu=0$ in the summed sense now gives $b_j u_j=0$ even when $k$ is absent. Thus $u_j=0$. In all cases $R_0$ is the clean contrast with $q_i=0$ on its support, and §3 applies.

### Two dirty pole rows, with the other forward core at a different clock

The local core at $\rho$ is exactly $mathbb R H_I$; the other core vanishes there. Orthogonality and full trace give opposite nonzero $w$ on the pair. At every true $v\in F_4\subset U+\mathbb Rw$, the genuine $q(hv)=0$ read sees only the pair: elsewhere $qh=0$ pointwise. Thus its head coefficient vanishes. It follows that $F_4=U$, using the lower rank two. The outgoing two-detector argument for this invariant $F_4$ forces $f_5\ge4$, and the backward cap makes $F_5=U\oplus w\mathcal P_1$. In particular $w$ is already truly grade five. The genuine $h w$ now costs $3+5=8$, so $q$ must kill it. But it reads exactly twice a nonzero product on the physical pair, since $q,h,w$ there are respectively opposite, equal nonzero, and opposite. Contradiction.

This exhausts the visible-cubic-pole cases. Consequently **$qh=bh=0$ coordinatewise**, and every physical $h$-dirty axis is genuinely in $U\subset F_6$ by §1. The proof permits at most two such physical axes; it does not assert that every localized $F_9$ vector at the affine pole is $q$-silent. In particular a non-cubic escape and the remaining hidden-core M₅ chronology require separate arguments.

## Exact replay and scope

    python3 -B replay.py
    sha256sum -c SHA256SUMS

The three censuses are statements about fixed algebraic Lobatto roots, not about reductions of unknown tableau coefficients. The product in each census is symmetric in those roots, since every indicated assignment is included. All primitive denominators are units at 1361, and after inverting the unit leading coefficient 429 of $D$, all roots are integral there. Its reduction has six distinct roots explicitly enumerated by the script. Hence each product lies in the rational localization at 1361 and specializes to the indicated nonzero residue. A zero in any real assignment would force its full product zero. No pinned or native tableau theorem is claimed.
