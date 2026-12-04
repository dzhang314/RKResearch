# Real DIRK14: the live twelve-head M6(2,2) chart is empty

**Theorem (scoped).** No original real ordinary lower triangular 19-stage order-14 Runge–Kutta tableau has full \(E_{11}\), actual \(M_6(2,2)\), both genuine numerical \(q,bw\) pools live, and exactly twelve heads. There is no extra fourth- or fifth-grade premise. The other live head counts, zero-pool cases, other core ranks and gains, and the unrestricted real 19-stage question remain separate.

## 1. The actual outgoing two-detection rank, at grades three and four

Use the original [full-eleven flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md#3-disjoint-disposition-of-the-four-original-branches). For an actual numerical-clock-invariant pure space \(W\) with \(b^\mathsf T W=0\), choose chronological pivots within each actual clock, let \(\pi\) be their causal cancellation and retention, and let \(E\) insert zeros at those pivots. Then \(Q=I-E\pi\) has image \(W\), \(\pi\) commutes with the actual numerical clock, and \(T=\pi AE\) is lower triangular in the retained order. If \(\beta=\pi\mathbf 1\), the original \(b^\mathsf T\) descends to a functional on the retained space. Its values on \(\beta g(c)\) are exactly the original scalar moments. These are linear tests only; \(T,\beta\) are not claimed to be a shorter Runge–Kutta tableau.

Suppose, for \(j=3\) or \(4\), the true anchored primitive error for every polynomial \(g\) of degree at most \(j\) lies in \(F_{j+1}\), and \(W,AW\subset F_{j+1}\). The projected error is
\[
 T(\beta g)-\beta Ig
       =\pi\bigl(A g(c)-(Ig)(c)\bigr)-\pi A Q g(c)
       \ \in\ \pi F_{j+1}.
\]
There are at least two distinct nonzero numerical labels with an actual retained \(\beta\ne0\). Otherwise the degree-four square \([X(X-s)]^2\) using the sole such label \(s\) (or any nonzero \(s\) if there is none) vanishes on every retained nonzero weight input, contradicting its strictly positive ordinary integral. Let \(s,t\) be the first two distinct such labels in the retained order. For \(g=X(X-s)(X-t)p(X)\), with \(\deg p\le j-3\), the entire scalar input history is zero through the second detection. Thus the two actual weighted rows read only the negative primitive values in the error space. The map \(p\mapsto(Ig(s),Ig(t))\) is injective: if its two values are both zero, the anchored \(Ig\), whose derivative vanishes at \(0,s,t\), has three distinct double roots but degree at most five. The two selected weights are units over the reals, so
\[
                    \dim(F_{j+1}/W)\ \ge\ j-2.          \tag{1}
\]
This is the [same outgoing two-detector argument already used in the invariant M5 case](../dirk14-m5-one-reverse-invariant-visible-exclusion/README.md), explicitly transferred using only the true low flags. No high-rank \(E_8\) equality is imported.

## 2. Close the grade alternatives

The actual \(F_3\) has rank one by the original \(C(2)\) and nonzero cubic. If \(F_4=F_3\), the true one-grade advances give invariance under \(C\) and containment under \(A\). The pure space \(F_3\) is annihilated by \(b^\mathsf T\); the true degree-three primitive error is in \(F_4\). Taking \(j=3,\ W=F_3=F_4\) in (1) is impossible. Hence \(f_4\ge2\).

If \(F_4\) is contained in \(U_f\), \(\dim U_f=2\) gives \(F_4=U_f\). It is \(C\)-invariant and annihilated by \(b^\mathsf T\). Both \(AF_4\) and the true degree-four primitive errors lie in \(F_5\). With \(j=4,\ W=F_4\), (1) gives \(f_5\ge4\). The actual backward cap \(F_5\subset U_f+w\mathcal P_1\) gives \(f_5\le4\). Thus there is **no unsaturated invariant-fourth chart**. The [full saturated invariant-fourth exclusion](../dirk14-m6-two-two-live-bw-twelve-head-invariant-fourth-saturated-complete/README.md) now applies in its exact actual hypotheses. Otherwise \(F_4\) is not contained in \(U_f\), and the [full escaping-fourth exclusion](../dirk14-m6-two-two-live-bw-escaping-twelve-head-complete-exclusion/README.md) applies without any saturation assumption. This exhausts the real live twelve-head \(M_6(2,2)\) chart.

## Replay

Both independent stdlib modes verify the branch endpoint manifests and check the outgoing exact two-label primitive determinant. This is a scoped written join with exact checks, not a Lean-native or unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
