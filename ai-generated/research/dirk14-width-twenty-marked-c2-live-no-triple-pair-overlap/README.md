# Actual repeated-clock blocks in the surviving live C(2) rank-three case

**Scope.** Use the real width-20 order-14 marked \(C(2)\) chart with live dirty labels \(n=13,14,15\), \(e_6=13,e_7=15,e_{11}=19,c_s=1,b_s\ne0\), and at most one nonterminal clean row. The [rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) already pays four literal ghosts \(K\), \(F_5\subset K\), maximal clock-invariant part of \(F_6\) exactly \(K\), and genuine bands \(F_6=K+\mathbf w\mathcal P_1,\ F_7=K+\mathbf w\mathcal P_2\). Every repeated dirty clock is a root of \(S=xL_7'\), its actual dirty heads are pairwise unequal, and no two dirty copies at one clock can both be weight zero. We rule out all dirty triples and constrain the two-pair placement. This does not rule out the remaining pair cases.

## 1. One scalar degree of freedom at a clock cannot support a dirty triple

Fix a numerical clock \(\zeta\) with \(m\) actual dirty copies. Inside their literal coordinate space, the vectors annihilated by their true \(q\)-entries form a space of dimension \(m-1\). Upon restriction to the nonterminal rows this entire space lies in \(\bar E_6=\operatorname{Ann}(q\mathcal P_5)\). For one such vector \(\mathbf v\), write its true retained decomposition as the scalar degree-six polynomial \(H_v(c)\) plus a pure \(F_6\) trace. Its ordinary pairing against \(\mathbf b(1-c)Q(c)\), \(\deg Q\le6\), gives
\[
              \int_0^1 (1-x)H_v(x)Q(x)\,dx
              =(1-\zeta)\sum_{i:c_i=\zeta} b_i v_i\,Q(\zeta).
\]
This uses only the original order and the pure/ordinary degree budget \(6+1+6=13\). The right side is one scalar multiple of evaluation at \(\zeta\). The positive Gram shows that the map to \(H_v\) has rank at most one. If \(m\ge3\), it has a nonzero kernel, giving an actual pure \(F_6\) vector supported at that one clock. Such a vector is \(C\)-invariant and dirty-nonzero, impossible since the true invariant core is \(K\). Therefore \(m\le2\). In particular the two extra dirty raw rows in the thirteen-label zero-clean case are **two different pairs**, not one triple.

## 2. The actual localized pair directions and their order

At a pair \(\zeta\), take its nonzero \(q\)-annihilated local vector \(\mathbf v_\zeta\) in the preceding proof. Its scalar component cannot be zero (that would again give a localized pure direction). It is therefore proportional to the fixed degree-six reference cardinal \(H_\zeta=S/(x-\zeta)\) for \((1-x)dx\). This follows from the exact weighted reproducing equation above and the fixed Lobatto quadrature. The lift of \(\mathbf v_\zeta\) to \(E_6\) may add only a terminal entry, irrelevant for its original \(A\)-image because the terminal column is zero. Both physical pair values are nonzero by the two nonzero individual \(q\)-entries.

The actual \(A\)-image of this localized lift has the form \(JH_\zeta+\mathbf w Q_2(c)\) on dirties, up to the nonzero overall scalar normalization. If both copies of a **different proper** paired clock \(\tau\) preceded the first \(\zeta\)-copy, those two actual reads would be zero. Their unequal head values then force \(JH_\zeta(\tau)=0\). For proper \(\zeta\) this contradicts the [fixed proper-pair primitive certificate](../dirk14-width-twenty-marked-c2-zero-pool-triple/README.md#1-the-actual-clean-count-is-at-most-two-with-at-most-one-proper-clean-row). For \(\zeta=0\) the same is impossible because \(H_\zeta=L_7'\) up to scale and \(JH_\zeta(\tau)=L_7(\tau)+1\ne0\) at every proper root (checked in the replay). Thus two proper-pair physical spans must **overlap**; no assertion of strict alternation rather than nesting is made.

For a single pair, multiply the dirty expression by the true \(R\), where \(S=R\mathbf w\) and \(\deg R\le2\). The scalar polynomial \(R JH_\zeta+S Q_2\) has degree at most nine and is nonzero (evaluate at a proper reference root other than \(\zeta\) and the at most two roots of \(R\)). It vanishes at all distinct dirty clocks before the first copy. In the two-pair case \(R\) is exactly proportional to the product of the two pair factors. Cancel these known factors: away from the pairs the expression is \(JH_\zeta+P_5 Q_2\) of degree at most seven, where \(P_5\) is \(S\) divided by the two pair factors, up to scale. Thus at most seven distinct singleton dirty clocks precede the first copy of either pair. These are numerical-root bounds deduced from actual causal values; a second physical copy is not treated as another root.

## 3. Which later weights may be zero

At \(n=13\) all actual numerical \(q\)-pools are nonzero: otherwise at most twelve nonzero pools would kill all scalar moments through degree eleven, and Vandermonde would make them all zero, contradicting the ruled-out zero-pool chart. Thus any pair with later weight zero has earlier weight nonzero and can be sheared, using the exact original agreement through grade five, to a real actual clean at that numerical clock. The move does not change the true low ranks and is not a physical deletion.

Consequently in the thirteen-label two-proper-pair case at least one of the later pair weights is nonzero. Otherwise two disjoint legitimate shears would make two **proper** clean rows, impossible by the fixed proper clean-pair primitive test. Likewise in the thirteen-label one-clean one-pair case with an already proper clean, a proper repeated pair cannot have its later weight zero. A pair at the origin and a proper pair with later zeros transfer to the already scoped origin-plus-proper two-clean situation, rather than supplying an exception to that test. For fourteen labels the repeated numerical pool can be zero; no shear through that denominator is claimed.

## Replay

The replay checks the origin-cardinal primitive guard at the fixed proper grid and the local rank budget. The rank-one scalar reconstruction, exact localized lifts and overlap conclusion are mathematical. No global bound or Lean-native theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
