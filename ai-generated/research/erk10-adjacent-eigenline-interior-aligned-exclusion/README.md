# The aligned interior linear divisor is impossible

In the [adjacent eigenline chart](../erk10-adjacent-eigenline-dual/README.md) over the reals, or any characteristic-zero field, the multiplier \(Q\) in the terminal relation cannot be a multiple of \(X-\theta\) with \(L(\theta)=0\), where \(Cs=\theta s\) and \(L=42X^4-84X^3+56X^2-14X+1\). Combined with the [off-axis interior exit](../erk10-adjacent-eigenline-interior-off-axis-exclusion/README.md), [zero exit](../erk10-adjacent-eigenline-zero-exclusion/README.md) and [coprime exit](../erk10-adjacent-eigenline-coprime/README.md), the sole remaining eigenline multiplier is **a nonzero multiple of \(X\)**. This is not a change to the general real 14–15 stage interval.

## 1. Only three- or four-row eigenclock fibres

Rescale \(Q=X-a\), now \(a=\theta\) and \(L(a)=0\). In \(H=(X-a)p+\alpha s,\ H=XL\) on the eleven nonterminal live rows \(N\), evaluation on a nonzero \(s\)-row forces \(\alpha=0\). Write \(R=H/(X-a)\). On every fibre other than \(a\), \(p=R(c)\). The ghost-corrected grade-four \(K=R(c)-p-\sum_g R(c_g)e_g\) is supported at the \(a\)-fibre and terminal, with \(K_i=R(a)-p_i\) at \(a\). The [paid cardinal mass identity](../erk10-adjacent-invisible-root-fibres/README.md#1-a-genuine-grade-four-cardinal-mask) is scalar at this same genuine mask, and gives
\[
 U=\sum_{i\in a}b_iK_i=R(a)\rho_a-\nu_a\ne0,\qquad
                   \sum_{i\in a}b_i K_i p_i=0.
\]
The latter is the actual \(Kp\)-test; \(p_{14}=0\). We do **not** reuse the off-axis assertion that the first mask gain forces \(p_i\ne0\) at \(a\): its error now also includes \(s\). On \(N\), \(E_6|_N=\mathcal P_{\le6}+\operatorname{span}(s,K|_N)\) has dimension nine, as \(K|_N\) is single-clock; thus there are at least seven numerical labels.

The pooled \(bp\) measure \(\nu\) is nonzero. Otherwise every non-\(H\) numerical label in \(N\) cancels its ordinary mass by the uniform nonzero \(p=R(c)\) there. Five effective \(H\)-roots and the terminal are then necessary. At least two extra non-\(H\) labels cost at least two rows each. The effective \(\theta\)-fibre needs at least three: two rows with nonzero \(s\) would have equal \(s\)'s and opposite weights by \(bs=bs^2=0\). Thus the eleven positions are exactly the five roots with two additional at \(\theta\), and two exterior pairs. On this \(\theta\)-triple the nonzero row \(bs\) annihilates \(1,s,p\), so their local rank is at most two. On the other labels both \(s,p\) are functions of the clock. The seven clock functions plus at most one local variation cannot have grade-six rank nine.

For every shift \(p\mapsto p+\lambda s\), the two pools \(\nu,\mu=(bp^2)_{\rm pooled}\) are unchanged by \(bs=bs^2=bsp=0\) at \(a\). On its \(q\) distinct nonzero-amplitude labels the usual moment hull representation gives
\[
                 \nu=P/D',\quad\mu=M/D',\quad M=RP,\quad
                 P\ne0,\ \deg P\le q-7 .
\]
Indeed the six first and two square moments give the standard bounds, and \(QM=HP\) holds polynomially by equality at the \(q\) labels and degrees \(<q\), including the local \(bsp\)-test. Hence \(q\ge7\) for every shift. Let \(d\) be the entire number of physical \(a\)-rows, including any \(s\)-dormant peers. Then \(q\le1+10-d\), so \(d\le4\). The fibre cannot consist of two rows: the two uniform opposing \(s\) readings also have equal \(p\) by \(bsp=0\), making their \(K\)-pool zero contrary to \(U\ne0\). Thus \(d=3,4\). In either case \(s\) cannot be constant on the whole fibre: its nonzero constant would force both \(\rho_a=\nu_a=0\) by \(bs=bsp=0\), again contrary to \(U\ne0\).

For \(d=3\) the local \(bs\)-annihilation and independence of \(1,s\) give \(p=\lambda s+h\) there. Shift to make \(p=h\) constant. The cardinal mask changes by the same pure shift up to sign, but \(U\) is unchanged (\(bs=0\)), and the local \(Kp\)-pairing is unchanged as well because \(bK s=R(a)bs-bsp=0\), \(bsp=bs^2=0\). Thus \(hU=0\) gives \(h=0\). After the shift, the entire \(a\)-fibre has \(p=0\). Exactly seven other middle stages remain: all are \(p\)-active at distinct, nonzero non-\(L\) clocks.

For \(d=4\), all six other middle rows are active at distinct nonzero non-\(L\) clocks and the \(a\)-fibre must have an active label as well. Now \(q=7\), so \(P\) is a nonzero constant and
\[
                              \mu_a=R(a)P/D'(a)\ne0,                 \tag{1}
\]
since \(R(a)=H'(a)\ne0\). Locally \(1,s,p\) must have rank three; otherwise the same shift would clear the whole \(a\)-fibre and give at most six active labels.

## 2. The common dual flag and a zero reflected clock in a three-site bank

Both cases have \(V_1=K_{\rm field}\,bs\) and hence last carrier 13. To see this on \(N\), the \(E_7\) lower space is \(\mathcal P_{\le7}+\operatorname{span}(s,K|_N)\), annihilated by \(bs\). For \(d=3\) there are nine numerical labels; the nonzero \(K=R(a)\) indicator at \(a\) is independent of the degree-seven polynomials (eight other labels), and \(s\) varies there. For \(d=4\) there are eight labels and two independent local variations at \(a\). Both lower spaces have rank ten, the full restriction; also \(e_{14}\) and the two ghosts are separate and annihilated. The same count with old 1 deleted in \(E_6\) gives rank nine: at \(d=3\) use the degree-six polynomials on eight labels plus the indicator and the variation; at \(d=4\) use all seven label functions and two variations. Thus \(v=A^\vee s\) has \(v_1\ne0\), since \(W_2=\langle s,v\rangle\), \(e_1\notin E_6\) and \(s_1=0\).

The invariant \(W_2\) alternative is impossible: outside the \(a\)-fibre all nonterminal fibres are singletons; at \(a\) the local numerical span has rank \(d-1\); the terminal is separately annihilated. Only one dimension of localized annihilators exists. Thus \(W_3=\langle s,v,Cv\rangle\); the old \(p\in W_3\) has
\[
                       p=\lambda s+\kappa C v,\quad \kappa\ne0
\]
by \(v_1\ne0,\ p_1=s_1=0\). In particular \(\lambda=p_{13}/s_{13}\) since \(v_{13}=0\). On all off-\(a\) middle rows, \(v=p/(\kappa c)\ne0\).

We use the [nested grade-two/three literal three-site test](../erk10-adjacent-eigenline-zero-exclusion/README.md#1-two-physical-three-site-tests), including this zero-clock extension. Suppose the three clocks are distinct, any zero clock has \(r=0\), and the \(r\)'s are not all zero. The earlier proof for nonzero \(t=y_3\) still works if \(y_1\) or \(y_2\) is zero: \(V_3=0\) would kill all nonzero-site masses by the positive moments, while the zero site's mass is already zero. The backwards recurrence and determinant argument are unchanged. If \(t=0\), \(y_1,y_2\ne0\) and the third literal mass is zero. Some \(M_k\ne0\), \(1\le k\le3\), by two-site Vandermonde; the upper recurrence requires \(S=k+1\) and the other positive moments through three zero. At \(k=1\) the two zeros \(M_2=M_3=0\) kill both possible nonzero-node masses; at \(k=3\), \(M_1=M_2=0\) does the same. At \(k=2\), the lower moments \(N_j=M_{j+1}\) have \(N_1\ne0,\ N_0=N_2=0\). Its \(j=1\) equation forces \(V_2=0\) since \(y_2\ne0\); its \(j=0\) then kills \(N_1\). Thus **three distinct sites are impossible** with this zero-clock premise as well. No division by \(Y=1-c\) is needed.

## 3. Three rows at the divisor do not suffice

With shifted \(p=0\) throughout \(a\), \(v=0\) there as well: \(\lambda=p_{13}/s_{13}=0\) and \(\kappa a\ne0\). Write the three \(a\)-rows in order \(i<j<13\). If \(s_i=0\), then \(s_j\ne0\) is the first carrier and \(j\le5\) by the true entrance rank, so \(i,j=4,5\). In that case the reverse prefix before \(j\) already contains seven distinct unmarked noncarriers. Otherwise erase the first carrier \(i\) in the forward bank and stop before \(j\). All noncarriers attained there are distinct, nonzero and off \(L\); at most three can occur by the [fourth-site \(h=3\) test](../erk10-adjacent-eigenline-coprime/README.md#3-lower-order-banks-on-actual-singleton-rows), since \(r=c/p=(c-a)/L(c)\). In reverse erase 13 and stop before \(j\). On every intermediate site \(v\ne0\); the genuine nested banks price \(Y,Y^2\) with constant errors and \(v,Y,Y^2,Y^3\) with affine errors, by \(W_2,W_3\). Its three-site test (including a possible \(Y=0,\ r=Y/v=0\)) allows at most two such sites. Thus in the first alternative seven cannot fit on the reverse side, and in the second seven cannot fit on the two sides together. No normality of \(s_j\) was required.

## 4. Four rows at the divisor: a nonzero square pool versus two direction pairs

In physical order take the early interval up to the **fourth** of the six regular off-\(a\) middle rows, and the reverse interval down to the **third** regular row seen from the end. These two cutoffs are the same physical regular row; their intersections contain no \(a\)-row. Each interval contains a genuine \(s\)-carrier: the earliest is 4 or 5, and the last is 13.

The early interval cannot contain just one \(a\)-row. More generally, if it has exactly two, let \(j\) be the first genuine \(s\)-carrier and compare the two local pairs \((s,p)\).
* If identical, the [shifted bank](../erk10-adjacent-eigenline-zero-exclusion/README.md#3-subtract-the-first-carriers-actual-output-row-not-just-its-input) \(l=s/s_j,\ P=p-(p_j/s_j)s\) erases both.
* If independent, the other has \(P\ne0\) and is retained with arbitrary \(r=(1-l)a/P\), including zero. This covers a preceding \(s\)-dormant peer if \(j=5\).

After removing \(j\), outside this one possible retained \(a\)-row all normalized entries are regular \(r=(X-a)/L\). The first four retained rows are distinct nonzero clocks. The [fresh-root \(h=3\) transfer](../erk10-adjacent-fresh-root-front/README.md), with the degree-at-infinity verification in the coprime packet, forbids them: a fourth distinct clock must be zero. Its cancelled-root discrepancy is the arbitrary **actual** value at \(a\), possibly zero. The residue proof uses only the normalized input/output equations after conjugating by the nonzero \(P_i\); it never requires that this value itself be nonzero. The same argument with all four sites regular applies if the interval had only one \(a\)-row. Hence the early interval needs at least two, and if exactly two they are proportional **but unequal** as \((s,p)\)-readings.

The reverse interval has the same necessity. Set \(l=s/s_{13}\) and delete the first carrier 13. If the interval has only one \(a\)-row, three distinct regular rows follow on which the nested two-grade test of §2 applies. If exactly two \(a\)-readings are identical, the peer has \(v=0,\ l=1\), erasing it from both the corrected powers and the pure input \(v\). If they are independent, the other has \(v\ne0\) since \(\kappa a v=p-(p_{13}/s_{13})s\). It is retained with \(r=Y(1-l)/v\), possibly zero. In each case the reverse corrected power inputs \(Y^k-Y_{13}^k l\) vanish at 13, and their actual outputs there are zero. Subtraction of the \(s\)-coefficient therefore leaves exactly \(Y^{k+1}(1-l)/(k+1)\) at the other \(a\)-row and \(Y^{k+1}/(k+1)\) at unmarked rows, modulo a constant times \(v\) at lower grade or an affine times \(v\) at upper grade. The pure \(v\) input is zero at 13 and its advance has affine error. This is the genuine nested bank. The first three retained clocks are distinct and contain at least two regular rows; at most one regular has \(Y=0\), where its \(r=0\). Some \(r\) is nonzero and the test applies. Thus the late interval also needs two \(a\)-rows, and if exactly two they are proportional **but unequal** as \((s,p)\)-readings.

Only four \(a\)-rows exist. The disjoint intervals therefore each have a pair on one line through the origin, and these lines are distinct by the rank-three premise for \(1,s,p\) (one line would give rank at most two). Each line contains the interval's actual nonzero-\(s\) pivot, so write \(p=r_E s\) on the early pair, \(p=r_Ls\) on the late pair, \(r_E\ne r_L\). A zero vector among the peers causes no singular division. The local tests \(bs^2=bsp=0\) imply
\[
          A+B=0,\qquad r_EA+r_LB=0,\qquad
          A=\sum_E b_i s_i^2,\quad B=\sum_L b_i s_i^2 .
\]
Hence \(A=B=0\) and \(\mu_a=r_E^2A+r_L^2B=0\), contradicting the **nonzero** value (1). This exhausts the aligned interior divisor.

The prior packets supply the exact arithmetic and strictness receipts; this application and its rank/cut arguments are mathematical, not a new end-to-end Lean tableau exclusion. It never assumes full reverse order or a sign restriction on \(b\).
