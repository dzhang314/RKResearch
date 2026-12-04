# Two primitive identities exclude an explicit fourth in every live-head prefix

**Scope.** Consider the real pure bands \(F_6=K+\mathbf w\mathcal P_1\), \(F_7=K+\mathbf w\mathcal P_2\), with literal mask axes \(K\), a literal origin of zero head, and an uninterrupted physical prefix of five distinct nonzero proper dirty clocks after clearing these masks. Suppose the first four proper heads are nonzero. Then the fourth proper dirty diagonal cannot vanish. The proof does **not** assume any rational mesh for \(\mathbf w\), a live fifth head, or any given fifth diagonal. In the real width-20 marked order-14 \(C(2)\) case with no weighted clean row or just the literal clean origin, the [no-interposition result](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md) pays this whole prefix whenever the fourth head is live. Accordingly only an explicit fifth remains there, by the [first-five dichotomy](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md). This is not an unrestricted width-20 exclusion.

## 1. Two independent scalar profiles give exact identities at the fifth

Suppose the fourth proper diagonal is zero and normalize the actual fourth clock to one. The original [explicit-fourth calculation](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-early-exclusion/README.md#the-fourth-dirty-is-explicit) gives
\begin{equation}
 \begin{aligned}
 U(t)&\coloneqq t^3-\frac{12t^2}{7-\sigma}
             +\frac{36t}{(7-\sigma)(6-\sigma)}
             -\frac{24}{(7-\sigma)(6-\sigma)(5-\sigma)},\\
 V(t)&\coloneqq(t-1)U(t),&
 W(t)&\coloneqq t^2((1-t)U'(t)+\sigma U(t)).
 \end{aligned}
\end{equation}
Here \(V\) is the monic hull of the first four proper clocks and \(W\) matches their nonzero heads after a common rescaling. This part of the calculation uses only the live heads and the original grade-six refund. Its parameter avoids \(0,1,\ldots,7\), with \(4\) excluded by the nonreal donor pair of its cubic. Let \(T\) be the original principal array on the literal origin and the proper dirty prefix, with the four mask axes omitted.

Define
\begin{equation}
                f\coloneqq tV,\qquad h\coloneqq W-[t^5]W\cdot f .
\end{equation}
For either profile \(g=f,h\), let
\[
             Q_g=\operatorname{rem}_V(Jg/W),\qquad
             Q_{tg}=\operatorname{rem}_V(J(tg)/W).
\]
These polynomial remainder divisions use the genuine live heads at the four distinct nodes. The resulting multipliers have degree at most two by the following actual two comparisons.

* The \(f,tf\) inputs vanish through the fourth proper node and at the origin. The original grade-six refund puts both true principal primitive discrepancies in \(w\mathcal P_2\). These are exactly \(Jf=wQ_f,\ J(tf)=wQ_{tf}\) on the first four. At the fifth, \(Tf=\delta_5 f\) and \(T(tf)=\delta_5tf\), with \(\delta_5\) the actual fifth diagonal, so
  \[
                J^2 f(t_5)=w_5(t_5Q_f(t_5)-Q_{tf}(t_5)).
  \]
* The polynomial \(h\) matches the genuine head on the first four proper nodes and vanishes at the literal origin, where the true head is zero. Both \(\mathbf w,C\mathbf w\) are genuine \(F_6\) inputs with zero mask coordinates, and their principal images belong to \(w\mathcal P_2\). The scalar inputs \(h,th\) have degrees at most four and five, so their primitive discrepancies are in the same quadratic band. Consequently \(T\mathbf w-Th+Jh\) and \(T(C\mathbf w)-T(th)+J(th)\) are quadratic head multiples, and their multipliers on the first four are exactly \(Q_h,Q_{th}\). At the fifth the two actual differences have values \(\delta_5(w_5-h(t_5))\) and \(t_5\delta_5(w_5-h(t_5))\). Thus they cancel under the same subtraction:
  \[
                J^2 h(t_5)=w_5(t_5Q_h(t_5)-Q_{th}(t_5)).
  \]

Both use \(tJg-J(tg)=J^2g\). No fifth head is divided by, and no proper-clock relationship beyond distinctness and causality is imposed.

## 2. Cross-eliminating the head leaves only previously seen clocks

Write \(A_f=tQ_f-Q_{tf}\) and \(A_h=tQ_h-Q_{th}\). The two actual fifth relationships imply
\[
                       (J^2 f)A_h-(J^2 h)A_f=0
                               \quad\hbox{at }t=t_5 .
\]
For clarity, the quadratic multipliers from the true first-four hull are
\[
\begin{aligned}
 Q_f(t)&=-\frac{3\sigma-7}{15(\sigma-3)(\sigma-2)}
                                     +\frac{t}{6(\sigma-2)},\\
 Q_{tf}(t)&=-\frac{7\sigma-13}{105(\sigma-3)(\sigma-2)(\sigma-1)}
             -\frac{(7\sigma-13)t}{42(\sigma-2)(\sigma-1)}
             +\frac{t^2}{7(\sigma-1)},\\
 Q_h(t)&=\frac{\sigma-4}{5(\sigma-2)}+\frac{t}{\sigma-2},\\
 Q_{th}(t)&=\frac{\sigma-4}{15(\sigma-2)(\sigma-1)}
           +\frac{(\sigma-4)(\sigma-3)t}{6(\sigma-2)(\sigma-1)}
           +\frac{t^2}{\sigma-1}.
\end{aligned}
\]
They may be verified by checking multiplication by \(W\) in the quotient by \(V\). Substituting and integrating gives the exact identity
\[
           (J^2 f)A_h-(J^2 h)A_f
                   =\frac{t^3 V(t)(t-1)^2}{42(\sigma-2)(\sigma-1)} .
\]
The right side is nonzero at the actual fifth: its normalized clock is nonzero and different from all four roots of \(V\), including the fourth clock one. This contradiction eliminates the explicit fourth. In particular no scalar moment constraint from a fixed numerator or denominator is needed.

## Replay

Fast mode computes the four primitive quotients by inversion in the rational-function coefficient field and verifies the factored cross identity. Direct mode checks the displayed remainders by coefficient multiplication, and verifies the cross identity by polynomial arithmetic after clearing denominators. This argument is mathematical with exact algebra replays; no standalone Lean theorem or new unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
