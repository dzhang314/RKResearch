# At two hidden dirty labels and exactly three zero weights, the third ghost is clean

Over a characteristic-zero field let a strict fourteen-stage rooted order-ten tableau have exactly three zero output weights, every quadratic defect invisible, and exactly **two distinct** numerical labels with nonzero defect. Then physical stages 2 and 3 are dirty at different clocks and the third zero-weight stage is **clean**. The remaining clean ghost may be the physical origin or an internal site later than 3. The three-zero one-dirty-label family, a visible defect, and larger zero-weight supports are not excluded by this deduction.

The [quartic kernel](../erk10-three-zero-quartic-kernel/README.md) and [cubic rank theorem](../erk10-three-zero-two-clock-cubic-rank/README.md) give
\[
    F_3=S=\langle d,Cd\rangle=F_4\cap\ker B ,
\]
where $S$ consists of the two actual dirty-block indicators and the nonzero quadratic defect amplitudes are constant within each block. The invariant $F_3$ needs its outgoing nodal Hermite gain: $f_4\ge4$, with the reverse inequality from strict growth to $f_5=5$. The same growth theorem prevents $F_4$ being invariant, so
\[
      f_4=4,\qquad \operatorname{rank}(BF_4)=2,\qquad F_5=F_4+CF_4 .
\]
These are **full physical** pure spaces. In particular every member of $F_5$ vanishes at 14, since $F_4$ does, and the old terminal indicator has its terminal-exact model $H=XL_4$ and $b_{14}=1/30$.

If the third ghost were dirty, its label would be shared: let $j,k$ be the two dirty peers of that clock, with common $d_j=d_k=\delta\ne0$; let $m$ be the other dirty ghost. The actual $V_3=\operatorname{Ann}(E_5)$ is not fully live, since the [three-ghost fully-live-dual bound](../erk10-invariant-confluent-linear-cap/README.md#further-spectral-restriction-in-the-fully-live-dual-case) would require $\operatorname{rank}(BF_4)\le1$. By [full-row clock rigidity](../erk10-full-row-clock-rigidity/README.md), $V_2$ is not clock invariant; its rank two, $CV_2\subset V_3$ and $\dim V_3=3$ give $V_3=V_2+CV_2$. Hence some $w\in V_2=\operatorname{Ann}(E_6)$ already sees the three-ghost block. Annihilating the two indicators of $S$ forces $w_m=0$ and $w_j=-w_k\ne0$.

For any actual $x\in F_4$, the original numerical product $d x$ has grade at most six. Thus $0=w(dx)=\delta w_j(x_j-x_k)$: the ordinary live coordinates contribute **nothing** because every live $d_i=0$. This proves equality on the entire old $F_4$, not just on two chosen primitive errors. Since $c_j=c_k$ and $F_5=F_4+CF_4$, equality holds on $F_5$ and on all degree-five clock polynomials, hence on $E_5$. Their opposition $e_j^{\mathsf T}-e_k^{\mathsf T}$ is therefore a nonzero clock eigenvector in $V_3$ supported on the two physical ghosts. The [same full-row theorem](../erk10-full-row-clock-rigidity/README.md#a-unique-possible-clock-eigenline) allows no such eigenline unless it is $Kh$, but the genuine leading row $h$ is nonzero at **live** physical 13 by the original sharp reverse entrance. This contradiction rules out the repeated dirty pair without needing to delete either row.

Finally physical 2 has $\theta=c_2\ne0$ and $d_2=-\theta^2/2$ by irreducibility. If 3 is clean then the actual $Ad\in F_3=S$ vanishes at 3, so $A_{32}=0$. Its quadratic equation gives $c_3=0$ and its actual explicit row is then zero, duplicating 1. If 3 is dirty at $\theta$, uniformity forces $d_3=d_2$, so $\theta A_{32}=0$ and its actual row duplicates 2. Literal duplicates would lower the width below fourteen, impossible by the known floor. Thus 2 and 3 carry the two nonzero defects at distinct labels, and the sole remaining zero weight is at a clean stage.

This is a proof from already audited old flags and paid rooted products, not a new end-to-end native tableau theorem.
