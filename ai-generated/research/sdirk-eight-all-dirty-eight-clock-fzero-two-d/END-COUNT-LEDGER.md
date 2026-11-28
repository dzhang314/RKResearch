# The actual three-stage end counts in the eight-clock F=0 chart

Assume the strict ten-stage, order-at-least-eight and all-dirty characteristic-zero hypotheses of the [eight-clock frame](../sdirk-eight-all-dirty-eight-clock-rank/README.md), with \(F=0\). The complete intersection has ten distinct physical \((t,g)\) pairs. There are exactly two doubled clock labels.

The first three physical **clocks** are always different; it is not just a paired-data distinctness assertion. In diagonal-one offset coordinates the paid formulas have
\[
 y_1=0,\quad y_2=u,\quad y_3=w,\quad
 2g_1=1,\quad 2g_2=\kappa=1+2u-u^2,\quad
 2g_3=q=1+2w-w^2+2ru
\]
with \(r u(2u-w)=0,\ wq=\kappa[w+r(\kappa-1)]\), where \(r\) is the literal tap from row two to row three. If \(u=0\), rows one and two give the same pair, so \(u\ne0\). If \(r\ne0\), \(w=2u\) and the field has characteristic zero; the three labels are distinct. If \(r=0\), \(w=0\) would duplicate the first pair, and otherwise \(q=\kappa\). The equality factors as \((w-u)(2-w-u)=0\). The option \(w=u\) duplicates the second pair, so \(w=2-u\). The values \(u=1,2\) then duplicate respectively the second and first pair (for \(u=2\), \(\kappa=1\)). This argument needs no ordering or generic positions. It also applies to the last three actual clocks by the true weighted mirror, which sends pairs by an invertible affine clock reflection and a nonzero residual scaling.

The [singleton-opening exclusion](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md) gives at least one D in each literal three-row prefix. Since the three clocks in each prefix differ and there are only two D labels, each count is at most two. The [two-D/two-D exclusion](README.md) therefore leaves precisely the count categories **(1,1), (1,2), and (2,1)** as necessary cases to investigate. This ledger asserts neither existence in those categories nor an exclusion outside \(F=0\).
