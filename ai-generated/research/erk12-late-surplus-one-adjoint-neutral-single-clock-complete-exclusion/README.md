# Complete neutral one-adjoint single-clock late-surplus exclusion

**Theorem.** No real strictly explicit width-nineteen ordinary order-twelve tableau lies in the **neutral aligned full-spread late-surplus chart with one length-one adjoint escape and a single-clock second adjoint**. The actual flags are $bA=b(I-C)$, $(f_5,f_6)=(5,7)$ and $F_6=F_5+CF_5$; the late adjoint ranks are $(\dim L_2,\dim L_3,\dim L_4,\dim L_5)=(1,2,3,5)$, with $W=L_5=\operatorname{Ann}(E_6)$ and its maximal clock-invariant part $K$ of dimension four. Neutrality is $\operatorname{diag}(b)F_6\subset K$, and the second adjoint is the nonzero one-clock row $2b(I-C)A-b(I-C)^2$. There is no restriction on the number of distinct abscissae, recipient pools or signs of individual coefficients. This excludes the complete stated chart, **not every nineteen-stage tableau**; the unrestricted real ERK12 interval remains 19–20. The proof uses actual original-stage evaluations and written exact arithmetic, not a native Lean endpoint.

## Prior exact exclusions leave a single chronology

The [complete multidirty theorem](../erk12-late-surplus-one-adjoint-complete-multidirty-exclusion/README.md) leaves only $f=c_2$ supporting the forward quadratic defect $d=A\mathbf c-\mathbf c^{\odot2}/2$. The [local pure-rank census](../erk12-late-surplus-one-adjoint-solitary-local-pure-ranks/README.md) gives total local pure rank seven for the cubic $v$ and fifth mark $\chi$, at least four distinct cubic-active labels, and a rank-two fibre at normalized 2. Its spreading relation is $Q_4(Z)v+D_2(Z)\chi=0$.

* Just one rank-two pure fibre is [impossible](../erk12-late-surplus-one-adjoint-solitary-single-rank-two-exclusion/README.md).
* If $D_2\ne0$ with at least two rank-two fibres, the census forces exactly two such fibres and five cubic-active labels. The entire alternative is [excluded](../erk12-late-surplus-one-adjoint-solitary-five-active-ninth-repeat-nonfixed-exclusion/README.md), for every fixed placement and origin status.
* If $D_2=0$, the cubic has exactly four active labels. The [first-advance theorem](../erk12-late-surplus-one-adjoint-solitary-first-advance-nine/README.md) leaves the early first mismatch and advance at physical 7,8. The [nonzero fourth-label exclusion](../erk12-late-surplus-one-adjoint-solitary-four-cubic-clean-repeat-singular-exclusion/README.md) leaves the fourth label equal to zero.

Thus the last case has literal first eight rows
\[
                 0,f/s\ ({\rm dirty}),1,2,2,x,x,0,
\]
where stage 8 is a changed origin with nonzero cubic. The entire cubic support is $1,2,x,0$, and the two rank-two fibres $2,x$ have already been sampled in two different clean profiles. The one remaining pure direction may be at 1, at the origin, or at a new fifth-mark-only label. The following argument covers all of them.

## The first completed positive compensated score occurs at physical 9 or 10

Use $Z=C/s,L=A/s$, $u=(Z-2I)v$, $k=\chi+(Z+7I)u/4$, $B=X^2(X-2)^2/4$, $H=I_B$, $J=5H/4$, $I_P(X)=\int_0^X P(t)\,dt$. The actual normalized inputs $\mathbf S,\mathbf U=L\mathbf S$ and the masked $\mathbf Q=Q(\mathbf z)-Q(f/s)d/d_f$, $Q=X(X-1)(X-2)(X-x)$, satisfy
\[
 LQ=(Z-xI)S-U,\quad (ZL-LZ-L^2)Q=0,\quad
 (ZL-LZ-L^2)S=-x(Z-I)(Z-2I)(Z-xI)v.
\]
At the changed origin $S_8=-u_8\ne0,U_8=xu_8\ne0,k_8/u_8=-5x/4$. The first eight $Q$ inputs are all zero, so $LQ=0$ through physical 9 and $L^2Q=0$ through physical 10. These are the actual early commutator identities, also recorded in the [previous origin proof](../erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion/README.md).

For each nonzero fixed physical label $a$, write $j_a$ for the **largest** physical index of a nonzero compensated ordinary coefficient on that fibre. A completed positive compensated score means this final support, not merely an earlier nonzero weight of a cancelling combination. Its local functional evaluates every true grade-six vector as the scalar model at $a$, times the nonzero fixed mass. The four reverse pivots are strictly after the second-largest interior $j_a$, have zero compensated coefficient, and the other physical evaluations form a basis separately on each numerical fibre, by the [reverse support theorem](../erk12-nineteen-aligned-resonant-adjoint-support/README.md).

Let $j_0$ be the first completed positive score. It is interior: the endpoint marker $e_{19}\in E_6$ forces the endpoint score to use physical 19. The positive scalar double primitive $I_H$ and $LU=0$ through stage 8 give $j_0>8$. Before $j_0$ all rows are nonpivots, and no positive fixed label has exhausted its local nonpivot basis, for otherwise its compensated support would have ended there already. The local dimension is $r_a+\mathbf1_{a=f}+\mathbf1_{a\,\mathrm{fixed}}$, with $\sum r_a=7$ local pure ranks. Delete literal row 1 (fixed origin) and row 2 (independent dirty dimension, even if shared). On every fibre the remaining pre-completion row count is at most $r_a$: at nonfixed labels the bound is their full rank, at nonzero fixed labels their rank minus one. Hence at most nine physical rows can precede $j_0$, giving $j_0=9$ or 10.

Write $w=sY$ for its positive interior fixed physical label, and $J_Q=I_Q$. Since $L^2Q=0$ through 10, its compensated scalar primitive must satisfy $I_{J_Q}(Y)=0$, giving exactly
\[
 x=x(Y)=Y(Y-2)(2Y-5)/D(Y),\qquad D(Y)=3Y^2-15Y+20>0.
\]
In particular $Y\ne0,2,x$, using the explicit nonzero $I_{J_Q}(2)=-4x/15$ and $I_{J_Q}(x)=-x^4(x^2-6x+10)/60$. We split by $J_Q(Y)$, with no assumption of individual truth.

## Zero first primitive: the first nonzero actual advance has no physical row

If $J_Q(Y)=0$, substitution gives $H_4(Y)=6Y^4-60Y^3+225Y^2-360Y+200=0$. The earlier [exact common-primitive gate](../erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion/README.md#a-common-obstruction-whenever-the-first-truthful-primitive-is-zero) proved that for every ordered pair $w$ interior, $z_*$ a different positive fixed node (including endpoint 1), the cleared quartic equation $I_{J_Q}((z_*/w)Y)=0$ is coprime to $H_4$ in characteristic zero. This is a scalar polynomial result, independent of whether the evaluations are individual or compensated. Hence no other positive fixed compensated score can have zero double primitive.

Let $j$ be the first nonzero actual $LQ$. It exists since $I_{J_Q}(X)/X^3$ is cubic, so at least two interior fixed nodes have nonzero scalar double primitive. Strictness gives $L^2Q=0$ through $j$, and the completed scores at those two interior labels must be later. All pivots are later than $j$, so all rows through $j$ are independent nonpivot evaluations. Only one positive fixed score, $w$, can be completed through $j$. Repeat the local-rank charge through $j$, allowing the additional fixed constant dimension only at $w$; after removing the initial origin and dirty rows there are at most $7+1$ remaining rows. Thus $j\le10$.

If $j_0=10$, its largest compensated support coefficient at physical 10 is nonzero and all earlier $LQ=0$. Its zero scalar $J_Q(Y)$ therefore forces $LQ_{10}=0$, contradicting $j\le10$.

If $j_0=9$, this particular row must be individually truthful. It is not at either $2,x$ by their nonzero double primitives. Away from label 1 and those exceptions no earlier clean nonzero pure pair is present; a compensated mass killing the independent dirty $d$ must come entirely from the new clean row, whose pure pair must therefore be zero. At label 1 the earlier single clean cubic is nonzero. A new dirty row cannot supply nonzero fixed mass, since annihilating $d$ cancels the total dirty coefficient and annihilating $v$ kills the earlier clean weight. A new clean row can supply this mass with the earlier row only if its pure pair is proportional to the earlier one (or zero). On that proportional line the true square identity $v^{\odot2}\in F_6$ gives $v^2=v_{\rm earlier}v$. A nonzero profile would equal the earlier one and be dependent. Thus the new clean row is individually truthful also at 1; the argument does not assume its future fibre has rank one. (In fact $Y=1$ in normalized units is excluded by $H_4(1)\ne0$.)

As $LQ=0$ through 9, the bound on $j$ now gives $j=10$. The only nonzero previous $Q$ input is at the truthful ninth row $Y$, where $Q(Y)\ne0$: after substituting $x(Y)$ it is $Y^2(Y-2)(Y-1)(Y^2-6Y+10)/D(Y)$. The global $R_Q=0$ at physical 10 gives $(z_{10}-Y)LQ_{10}=0$, so the row repeats $Y$. This label is outside the entire four-label cubic support. A zero pure clean row there repeats the truthful 9; a zero-mark dirty row repeats stage two if dirty is shared. Neither is independent. Thus the only possible profile has $v=0,k=\chi\ne0$: a new fifth-mark-only profile, whether clean or dirty.

The [previous origin rank certificate](../erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion/README.md#stage-nine-first-truth-the-impossible-active-repeat-on-its-own-truthful-label) supplies two actual affine tenth-row equations $E_0,E_2$ on this very literal first-nine prefix, with target $z=Y$, and the original marker row $((Y-2)A_m(Y),B_m(Y))$. Their derivation did not require the target cubic to be nonzero. Under the quartic $H_4=0$ the scalar parts vanish. In the full quartic quotient at both good places, all five first-node choices give rank two with the marker, and all denominators are units. Thus no nonzero clean pair $(v,k)$ is possible.

For a dirty row at $Y=f/s$, these same coefficients on $k=\chi$ are its actual homogeneous differences from the initial dirty stage. The first three clean scalar moments vanish there and the fourth is $4\chi/5$, while every scalar primitive term cancels in the difference. The $d$ component of each fitted grade-six $Y_i$ cancels because the dirty defect is constant. The actual incoming mismatch contributions $\Gamma_x,\Gamma_0,\Gamma_Y$ of the earlier origin proof are recovered by the same linear moment equations with these homogeneous differences. This proves the relative coefficient in both $E_0,E_2$, including the changed-origin tap. The original marker difference of two dirty stages on the same label has identical scalar constant and identical $d$, leaving $B_m(Y)\chi=0$, the same third coefficient. The full-rank certificate consequently rules out a nonzero dirty mark as well. This argument does not treat a dirty stage as truthful. The entire zero-first-primitive case is excluded.

## Nonzero first primitive gives a nodal polynomial with no second positive primitive zero

If $J_Q(Y)\ne0$, we must have $j_0=10$ and $LQ_{10}\ne0$ (all earlier $LQ=0$). The only possible nonzero strict predecessor $Q$ input is physical 9. Thus row 9 is clean with a new nonzero numerical label $b$ outside $1,2,x,0$. It is not individually truthful: it is a nonpivot, and a truthful positive fixed coordinate alone realizes the scalar evaluation on its fibre, so the unique compensated nonpivot representative would have completed the score there already. Therefore its cubic is zero by the support and its fifth mark is nonzero. It consumes the remaining pure direction as a fifth-mark-only label. The zero actual commutator at physical 10, with sole prior nonzero $Q$ input at $b$, gives $(z_{10}-b)LQ_{10}=0$. Thus $z_{10}=b=Y$ is the first completed fixed label, without asserting individual truth of the physical 10 on that fibre.

At the actual new clean row 9 the earlier [origin tap law](../erk12-late-surplus-one-adjoint-solitary-five-active-early-first-origin-complete-exclusion/README.md#stage-ten-first-truth-at-yb-the-earlier-origin-tap-and-the-scalar-marker) gives the identity
\[
 4T(x)u_9=Y(Y-2)N(Y,x),\qquad T(x)=9x^3-39x^2+50x-12,
\]
where
\[
 N(z,x)=(-6x^2+18x-8)z^2+(9x^3-21x^2-8x+20)z-18x^3+66x^2-60x.
\]
This is the true row-9 corrected sixth-grade equation **before** division by $T(x)$ or a proposed unknown tap. Its derivation requires just the first-eight original profiles, the changed-origin commutator coefficient $-x$, the actual incoming origin tap $\eta=L_{9,8}S_8$, and $LQ_9=0$. It does not require that the following fixed evaluation be individually truthful or that $u_9\ne0$. Here $u_9=0$ and $Y\ne0,2$, so it forces $N(Y,x(Y))=0$. Exact factorization gives
\[
 N(Y,x(Y))=-\frac{Y(Y-4)(2Y-5)(3Y^2-14Y+20)H_4(Y)}{D(Y)^3},\qquad
 J_Q(Y)=\frac{Y^3H_4(Y)}{60D(Y)}.
\]
The premise makes $H_4(Y)\ne0$, the quadratic is positive, and $2Y-5\ne0$ because $x\ne0$. Hence $Y=4,x=3$. Now the genuine degree-five masked input of scalar model
\[
                         M(X)=X(X-1)(X-2)(X-3)(X-4)
\]
is zero on all first-ten physical rows, including the changed origin, the initial dirty row, and both occurrences of new label 4 (also if the second is dirty). Its exact primitive is
\[
                       I_M(X)=X^2(X-4)^2(2X^2-8X+9)/12,
\]
strictly positive on the reals away from $0,4$.

All pure local ranks have been sampled through stage 9: two each at $2,x$, one each at $1,0$, and the fifth-only label 4. Their independent pure profiles, together with the initial dirty dimension, exhaust every nonfixed local basis; at each positive fixed label precisely one constant dimension remains. Stage 10 completes the first one. The other five positive fixed scores remain, including four interior ones and endpoint; the pivots are after the second-largest interior score, which is now at least 13. Stage 11 is therefore a nonpivot, adding the next fixed constant direction at a different positive fixed label. The first-ten inputs of $M$ are zero, so its extension is zero through 11. Its exact compensated evaluation at this different label $sZ_*$ forces $I_M(Z_*)=0$, with $Z_*\ne0,4$, a contradiction. No individual truth of stage 11 was assumed.

This closes the final changed-origin case. The initial branch dispatch proves the complete neutral one-escape single-clock late-surplus theorem. The replay pins and replays the exact previous quartic gates and verifies the remaining symbolic primitive identities. Other original adjoint heads, failure of neutrality or the other global nineteen-stage charts are outside this conclusion.
