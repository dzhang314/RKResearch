# A single late repeat does not help the nonzero-pooled first defect

Use the literal [degree-six disjoint ten-old/ten-new fold](../dirk14-degree-six-single-branch-fold/README.md), except the ten new physical rows now occupy **nine distinct numerical sites**, with one pair at the same clock $y$. The five old evaluation sites are disjoint from all nine, all ten individual new weights are nonzero, and the old decoder and its rank-one physical correction are retained. Assume the old moment pivot, $e_2\ne0$ and old kernel coprimality of the [distinct-live theorem](../dirk14-degree-six-live-d1-disjoint-complete-cap/README.md); these are independently established on the exact current real old bank. Then there is no real ordinary order-fourteen completion with **nonzero numerical pooled first defect**. A physical repeat of zero pooled scalar weight is allowed. A truly vertical first defect, a second repeat, a zero individual late weight, or a different old interface is not covered.

## The original rank and true pooled grades with one pair

Write $\bar v(y)=\sum_{i:X_i=y} v_i$ for the numerical pooling of any actual weighted vector; scalar tests evaluate at the physical coordinates before pooling. Repeats do not change the old degree-six residual proof: still $Z_7=BP_1$ and $BP_{m-6}\subseteq Z_m$ in the used grades; nine distinct new sites suffice for those evaluations. True clock and transpose shifts and $D_j\in W_{13-j}$ use the physical row identities, not the number of distinct labels. The extra correction direction still lies in $Z_8$ by the original unary input.

The positivity argument still gives $\dim W_8\le5$. Indeed the five-dimensional set of vectors $w(XS)'$ for $S\in BP_1+B'P_2$ injects into these ten physical coordinates because $(XS)'$ has degree at most six, there are nine distinct labels, and all weights are individually live. A nonzero intersection with $W_8$ would give $\int B(XS)'P_2=0$ by ordinary scalar degree thirteen and actual $BP_2$ annihilation. Applying the true transpose and subtracting all true polynomial defects through $D_6$ gives $\int B XS P_1=0$, within the same degree. Integration by parts then contradicts $\int X S^2>0$. No division by a pooled scalar weight occurs.

On the nine numerical sites let $L$ be their monic hull and $K=1/(B L')$ evaluated there. If $v$ annihilates evaluated $BP_d$, then $\bar v$ is of the cardinal form $K P_{7-d}$. This is the usual exact leading-coefficient identity on nine labels and the independent Vandermonde rows. In particular a nonzero $\bar D_0$ at grade thirteen would be $K$ times a nonzero constant, and its six clock pads in $W_8$ would be independent on those nine labels. Hence $\bar D_0=0$. Now set $G=D_1$ with nonzero $\bar G$. It has pooled form $K Q_1$, $\deg Q_1\le1$, live on at least eight numerical labels. Its five actual pads therefore give $W_8=GP_4$, and pooling is injective on this five-dimensional space. Since $D_0\in W_8$ and pools to zero, the actual $D_0=0$. The same actual transpose/clock shifts give the original low scalar/marked outputs on $P_5,gP_3$ and true high tests $D_6,N^\top(X^4G)\perp BP_1$, with $g=G/w$. All lower ratios in these checks have degree at most four, exactly as in the distinct live-$D_1$ argument.

## Both equality patterns of the two physical heights fail

On the ten physical rows take the actual relations $p+gq=0$, $p\in P_6,q\in P_4$. Their dimension is at least two and projection to $p$ is injective: at least eight different clock labels have a physically live $g$ somewhere. Weighted $BP_2$ of the relation cancels the pooled marked numerator in degree at most $1+4+2=7$ (the nine-label bound), yielding $\int BpP_2=0$ by ordinary degree thirteen. Applying the true reverse action and testing weighted $BP_1$ analogously yields $\int BJpP_1=0$: low marked terms cancel in degree at most $1+4+1=6$ and the actual two highs annihilate these inputs. The old pivot makes the old kernel exactly two-dimensional, so projection of the true relations is all of $\langle p_1,p_2\rangle$.

If the **two actual heights at the repeat differ**, subtract their two equations. This forces $q(y)=0$, and then $p(y)=0$ for each such $p$. Thus both actual old kernel polynomials vanish at $y$, contrary to coprimality. The argument needs neither nonzero pooled weight nor a particular placement of the copies.

If the **two actual heights are equal**, the ten real input columns $P_5+gP_3$ have two identical rows and are dependent. But any relation in those degrees projects into the same old kernel, hence its nonzero $p$ must be a multiple of the unique monic degree-five $p_1$. (A relation with $p=0$ again would be zero.) Its true input test against weighted $BX^3$ cancels the mark in degree at most $1+3+3=7$ and uses only original scalar degree $5+5+3=13$. This would force $e_2=\int BX^3p_1=0$. Therefore those ten actual inputs were independent, a contradiction. Equal profile heights at the repeat have not been treated as distinct degrees of freedom.

This excludes the nonzero pooled-$D_1$ repeat architecture and leaves the true vertical $D_1$ pairing separate.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

This rechecks the exact real old guards and all shifted nine-label degree budgets. The physical rank and the equal/unequal height dispatch are proved above.
