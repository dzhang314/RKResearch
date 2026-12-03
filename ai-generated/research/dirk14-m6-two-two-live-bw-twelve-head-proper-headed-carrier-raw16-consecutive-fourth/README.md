# Real DIRK14: the retained raw16 root forces a consecutive nonzero-diagonal fourth inverse row

**Scope.** Original real ordinary lower triangular order-14 RK with width 19, full \(E_{11}\), genuine \(M_6(2,2)\), live numerical \(q,bw\), twelve heads, escaping fourth, unique proper formal \(a\) headed, and shared proper headed \(\theta\) with four distinct amplitudes. Assume its unique weighted inverse retained root is literal raw16 (ordinal two). Then the actual fourth distinct nonzero weighted inverse detection is literal raw14, with no interposition, and its nonzero physical diagonal satisfies the exact equation below. This is a complete dispatch of *interpositions* in the stated raw16 chart, not an exclusion of the no-interposition branch, other retained-root positions, or any real stage bound.

## 1. The physical interposition menu is exhausted

The [actual fourth-window theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-raw15-fourth-window/README.md) gives literal exterior third raw15 and says the fourth is raw14 or raw13 with exactly one possible interposed raw14. The four actual types are handled by three separate exact proofs:

* The extra oriented-zero original unit head is [excluded by the genuine fifth comparisons](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-unit-fifth-exclusion/README.md).
* The true pure same-\(\theta\) interposition is [excluded by its separate true fifth and exact scale proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-pure-fifth-exclusion/README.md); it is not the unit subtype.
* The repeated actual proper \(a\) first seen at 17 or 15 is [excluded by the anchored two-primitive test](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-repeat-formal-exclusion/README.md); both physical locations use the other genuine exterior source, not the root.

Their hypotheses are exactly those of the individual alternatives. Thus the remaining original retained inverse order starts \(19,17,16,15,14\), after dropping only the actual earlier inverse pivot18, and each of the last four named raws is its next distinct nonzero weighted detection. Normalize its clocks and \(T\) by the first nonzero weighted \(t=1-c_{17}\), denoting these clocks by \(1,x,y,u\) and the normalized actual diagonal at raw14 by \(\delta=A_{14,14}/t\). Compensation of the earlier inverse pivot cannot change this literal diagonal, or the literal tap \(T_{14,15}=A_{15,14}/t\), by lower triangularity.

## 2. An actual undivided nonzero-diagonal equation

Let \(p_3=X(X-1)(X-x)\), \(p_4=(X-y)p_3\), with actual third \(y=-x(x+1)/q_2\) and \(q_2=x^2-4x+1\). Use the [true third-contact identities](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-third-contact/README.md). The scalar error of \(p_3\) is \(\ell R\), \(\ell\ne0\), and that of \(p_4\) is \(\ell R(\phi-y)\), with
\[
 \phi(X)=\frac{6(1-x)^2X-x(1+x)}{5(1-2x)(2-x)},\qquad
               \mu=\frac{q_2}{10(x-2)(2x-1)}\ne0 .
\]
The third diagonal is zero and the **whole** original third commutator \((ZT-TZ-T^2)(\beta p_3)=0\), not just its evaluation on the third itself.

Put \(P=\beta p_3\) and \(S=(TP)_{14}/\beta_{14}=Ip_3(u)+\ell R_{14}/\beta_{14}\), where \(\beta_{14}\ne0\). The only earlier nonzero input of \(P\) is at the literal raw15, because earlier weighted labels are \(1,x\) or normalized zero. The true \(TP\) is zero through raw15 by causality and its zero diagonal. The actual p4 scalar row, with every earlier input zero, gives
\[
       (\phi(u)-y) S
          = \delta p_4(u)+(\phi(u)-y)Ip_3(u)-Ip_4(u)
          =(\delta-\mu u)p_4(u).
                  \tag{1}
\]
The second equality uses \(Ip_4=I(Xp_3)-y Ip_3\) and the exact third factor
\(I(Xp_3)(u)-\phi(u)Ip_3(u)=\mu u p_4(u)\).
The actual global third commutator at raw14 is
\[
   0=(u-y)T_{14,15}P_{15}-\delta(TP)_{14}.
\]
Use \(T_{14,15}P_{15}/\beta_{14}=S-\delta p_3(u)\), leaving
\[
                          (u-y-\delta) S=\delta p_4(u).      \tag{2}
\]
Eliminate \(S\) between (1) and (2) **without any division by** \(\phi(u)-y\), \(S\), or the unknown diagonal. Since \(p_4(u)\ne0\) for the actual new clock, the resulting exact quadratic is
\[
            \boxed{\displaystyle
 \delta^2-\big(u-\phi(u)+\mu u\big)\delta+\mu u(u-y)=0 .}
\]
Its constant term is nonzero, so \(\delta\ne0\); (2) then also forces \(S\ne0,\ \delta\ne u-y\). The true commutator gives \(T_{14,15}P_{15}\ne0\), and hence \(A_{15,14}\ne0\). This differs from the pure or unit branches, where a genuinely interposed row allowed a zero fourth diagonal. At the possible affine equality \(\phi(u)=y\), (1) gives \(\delta=\mu u\) directly; (2) keeps \(\delta\ne u-y\) and determines \(S\). Nothing here discards that case, and the remaining two-root/no-interposition geometry has not been excluded.

## Replay

Both stdlib modes verify the direct source pins and independently check the paid polynomial factor and the undivided quadratic combination. The three earlier interposition exits have their own separately pinned exact replays. This packet intentionally leaves the literal nonzero-diagonal fourth branch open.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
