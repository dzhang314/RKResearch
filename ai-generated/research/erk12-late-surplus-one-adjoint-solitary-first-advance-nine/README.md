# Every solitary first primitive advance occurs by original stage nine

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, retain the solitary forward quadratic defect, but make no hypothesis about the polynomial $D_2$ or the number of rank-two pure fibres. With the normalized true inputs $\mathbf S,\mathbf U=L\mathbf S$ below, let $p,q$ be their respective first nonzero physical indices. Then $q\le9$, and there are only two possible cases:

* **Early:** $p=7,q=8$. The first eight physical abscissae are $0,f/s$ (dirty), $1,2,2,x,x,y$, where the second $x$ gives the first nonzero $S$, the new fourth cubic-active label $y$ gives the first nonzero $U$, and $y\notin\{1,2,x\}$ (it may be 0). Both 2 and $x$ have local pure rank two. The two global original commutators are
  \[
    (ZL-LZ-L^2)\mathbf Q_x=0,\qquad
    (ZL-LZ-L^2)\mathbf S=\lambda(Z-I)(Z-2I)(Z-xI)v,\quad\lambda\ne0.
  \]
* **Late:** $p=8,q=9$. The first seven physical abscissae are $0,f/s$ (dirty), $1,2,2,x,y$, with four aligned distinct nonzero clean labels. Both the first mismatch and the first primitive advance are at the same new pure rank-two label, not one of $1,2,x,y$. There are at least five cubic-active numerical labels.

In particular the late case is impossible when the spreading multiplier $D_2=0$, since the [local rank theorem](../erk12-late-surplus-one-adjoint-solitary-local-pure-ranks/README.md) then gives exactly four cubic-active labels. Both early and late require a second rank-two pure fibre, providing also a shorter independent proof of the [one-rank-two exclusion](../erk12-late-surplus-one-adjoint-solitary-single-rank-two-exclusion/README.md). Together with the previous completed nonzero-$D_2$ exclusions, all remaining solitary cases now have $D_2=0$ and the early prefix, with their entire cubic support exactly $1,2,x,y$. This theorem does not assert elimination of those remaining inventories or change the unrestricted interval 19–20.

## Charge genuine physical rows to local pure rank

Write $Z=C/s,L=A/s$, $u=(Z-2I)v$, $k=\chi+(Z+7I)u/4$, $B=X^2(X-2)^2/4$, $H=I_B$, $J=5H/4$, and
\[
              \mathbf S=B(\mathbf z)-B(f/s)d/d_f-u,
              \qquad \mathbf U=L\mathbf S.
\]
On a clean row $U=H(z)-4k/5$; on a dirty row $S=0,U=-4\chi/5$. The positive nonzero double primitive $I_H$ forces a first nonzero $U$, and $p<q$ by strictness. By the general nonpivot argument of the [late discrepancy theorem](../erk12-late-surplus-one-adjoint-solitary-five-active-late-discrepancy/README.md), every physical row through $q$ is an independent local nonpivot evaluation. No nonzero fixed fibre has exhausted its full local nonpivot basis by $q$, because its nonzero compensated evaluation of $L\mathbf U$ could not otherwise be attained. There is no individually truthful nonzero clean stage through $q$ for the same reason.

In each numerical fibre $a$ let $r_a$ be the rank of the restrictions of $v,\chi$. Their sum is seven. The full local $E_6$ dimension is
\[
                   r_a+\mathbf1_{a=f}+\mathbf1_{a\ \mathrm{fixed}}.
\]
At a nonfixed label, the number of original physical rows through $q$ is at most this dimension. At a nonzero fixed label it is at most this dimension **minus one**, by the preceding nonexhaustion. The fixed origin has its literal first-stage row accounting for the extra dimension. Thus, after deleting precisely the initial physical stages 1 (origin) and 2 (dirty), the number of remaining rows up to and including $q$ on *any* fibre is at most $r_a$. This counts the dirty dimension at its actual, possibly shared, numerical label, and does not identify distinct physical rows with the same clock.

Summing these inequalities gives $q-2\le\sum_a r_a=7$, as claimed. In particular no fibre can contribute a third physical row beyond the two deleted initial rows before or at the first advance, since $r_a\le2$.

## Separate the two possible first discrepancies

The actual masked degree-four polynomial input of $Q_x(X)=(X-x)B'(X)$ satisfies $L\mathbf Q_x=(Z-xI)\mathbf S-\mathbf U$ for any scalar $x$ (including the dirty contribution, as proved in the [early chronology](../erk12-late-surplus-one-adjoint-solitary-five-active-early-chronology/README.md)). Before the first third distinct nonzero clean label has occurred, choose $x$ arbitrary and different from the proposed current clock. Then all strict predecessor inputs of $Q_x$ are zero. A first nonzero $S$ would have $U=0$ there, impossible by the identity. After the first third label $x$ and before or at the first fourth distinct nonzero clean label, use that particular $x$: a first mismatch must be at a repeat of $x$. Its previous aligned and new mismatching pure pairs both have $k=J(x)\ne0$, but their $u$ (and hence $v$) values differ. Thus this fibre has rank two. The other possibility is a first mismatch **after** the four aligned distinct nonzero clean labels.

Until the first mismatch, all clean profiles are aligned and every dirty mark is zero. Apart from the two different resonance cubics at 2, any repetition of a numerical clean label has identical $E_6$ evaluations. Dirty repetitions are also identical to the initial row 2. Before $q$ such dependent physical repetitions are forbidden, and at most two additional rows can share 2 by the local pure rank bound. Thus in the early case, before the mismatch there are exactly the original six rows with labels $0,f/s,1,2,2,x$. In the late case, the four aligned distinct nonzero clean labels and the two resonance reads require at least seven rows before the first mismatch.

## Late: the first new profile pays the entire pure rank and forces an advance at its own label

In the late case $p\ge8$ and hence $q\ge9$; the universal bound gives equality in both. The aligned labels at the first seven original rows are $0,f/s,1,2,2,x,y$ as stated. On those rows the pure space $F_6$ has restriction rank six. The next clean mismatch gives an independent seventh evaluation by the [five-profile rank lemma](../erk12-late-surplus-one-adjoint-four-clean-fixed-secondary-exclusion/README.md#a-first-mismatch-at-the-origin-is-also-detectable), or the explicit two-case kernel proof in the one-rank-two exclusion: for a nonzero mismatching label the extra read is $b(b-2)(u_p-B(b))/4\ne0$, and at the origin the extra read is $2xyu_p\ne0$. The rank statement uses only these actual observed profiles, not any later local rank or spreading hypothesis.

The vector $(ZL-LZ-L^2)\mathbf S\in F_6$ is zero on all rows up through the first mismatch $p$. Therefore it is zero globally. At row $q=p+1$ its only nonzero strict predecessor $S$ is row $p$, and previous $U$ are zero, so the commutator equation gives $(z_q-z_p)U_q=0$, hence $z_q=z_p$.

This shared label cannot be 2 since $S$ is zero there. If it were one of the other three previously aligned nonzero labels, its total count beyond the initial origin and dirty rows would now be three, violating $r_a\le2$. Thus it is a new active label, possibly the formerly truthful origin. Its two new independent rows require pure rank two. Such a fibre is active in $v$, so it provides a fifth distinct cubic-active label. This excludes the late case when $D_2=0$.

## Early: the first primitive advance is exactly original stage eight

At the repeated third label, $p=7$, and the restriction kernel of $F_6$ on the first seven rows is exactly the line spanned by
\[
                         \mathbf T=(Z-I)(Z-2I)(Z-xI)v.
\]
The dirty row removes the $d$ coefficient, and the two independent pure pairs at each of $2,x$ force their respective scalar cubic and fifth multipliers to vanish there. The affine multiplier of the fifth mark is therefore zero, and the nonzero cubic at 1 forces the third root of the cubic multiplier. The line is nonzero because there are at least four distinct cubic-active labels. Both $R_S=(ZL-LZ-L^2)\mathbf S$ and $R_Q=(ZL-LZ-L^2)\mathbf Q_x$ vanish on these first seven rows and belong to this kernel. This uses that the only nonzero $S$ there is row 7 and all $Q_x$ inputs at their labels are zero.

If $q=9$, consider row 8. All strict $Q_x$ inputs are zero and $U_8=0$, so $(z_8-x)S_8=0$. Row 8 cannot be at $x$: two earlier rows there have already paid its entire pure rank two. Thus $S_8=0$. It must be a new nonzero clean aligned label outside $1,2,x$: at either previous resonance the pure rank is fully paid; at the origin or first label an aligned row would be dependent; a repeated dirty row with $U=0$ is likewise dependent. Its aligned cubic is nonzero, so $T_8\ne0$. But $R_{S,8}=0$, because all prior nonzero $S$ is at $x$ and $U_8=0$. Hence $R_S=0$ identically. At row 9 the sole prior nonzero $S$ is row 7 at $x$, and thus $R_{S,9}=(z_9-x)U_9$, forcing $z_9=x$. This contradicts the paid rank two of that fibre. Consequently $q=8$.

At that row $R_{S,8}=(z_8-x)U_8\ne0$, again because $x$ is already exhausted. Hence its coefficient in the kernel line is nonzero and $T_8\ne0$. Therefore the row is clean, has nonzero cubic, and its label $y=z_8$ is different from $1,2,x$. It may be the changed origin. The other commutator $R_Q$ is zero there, because all prior $Q_x$ inputs and prior $LQ_x$ values are zero. Since $T_8\ne0$, this makes $R_Q$ identically zero. These prove both claimed global identities and the full early prefix without assuming the later local rank-one profiles are already known.

The attached arithmetic replay checks the rank and chronological budget; the actual argument is original-stage linear algebra and the exact earlier moment identities. No native Lean endpoint or unrestricted stage-bound change is claimed.
