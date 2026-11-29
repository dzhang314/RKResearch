# The second ghost is no later than physical 5 in the two-invisible rank-four chart

Let a strict fourteen-stage order-ten explicit tableau over a characteristic-zero field have exactly two zero weights, with every original quadratic defect invisible. Assume the **old quartic pure rank is four**. The two-ghost rank theorem makes both ghosts internal, physical $2,g$, with their axes in $F_4$, and $f_3=2$. The [graded-conjugacy exclusion](../erk10-two-invisible-graded-conjugacy/README.md) disposes of a zero live outgoing defect. The [two-ghost census](../ERK10-EXACTLY-TWO-INVISIBLE-GHOSTS-RANK-TWO.md#3-with-f_44-the-live-advance-is-zero-or-one-clock) leaves $s=(Ad)|_I$ nonzero only at one numerical clock. We prove $g\in\{3,4,5\}$. This proof also applies to any nonzero invisibility amplitudes compatible with those constraints.

Assume $g\ge6$, so old $3,4,5$ are live. Write $h=c_2\ne0,\ t=c_3\ne0$; the first live quadratic equation gives $s_3=d_2 A_{32}\ne0$. On the prefix before $g$ all other old defect entries vanish, so $(Ad)_i=d_2A_{i2}$. The exact cubic room is the span of $d,Ad$: they are pure and independent on the live set. As usual $d,Ad$ vanish at the origin, and $(Ad)_2=0$. On the early live prefix the cubic primitive deviation is proportional to $A_{i2}$, with coefficient $h^2-2ht/3$ from the actual row 3. The original quadratic and cubic equations at row 4 give for $x=c_4$,
\[
 A_{42}=\frac{x^2(3t-2x)}{2ht},\qquad
 A_{43}=\frac{x^2(x-t)}{t^2}.
\]
The values $x=0,t$ duplicate rows 1,3 respectively. As $s$ is supported at the one clock $t$, row 4 has $s_4=0$ and therefore $x=b=3t/2$, $A_{43}\ne0$.

Use the actual pure quartic $A(Ad)$; denote its live restriction by $z$. It has $z_3=0,\ z_4=A_{43}s_3\ne0$. Since both ghost axes are pure grade four, the old $F_4$ is exactly the two axes plus the independent live directions $s,z$ (clearing ghost values at grade four). The old quartic flag cannot be clock-invariant by the forward gain against $f_5=5$. Thus the exact $F_5$ is the two ghost axes plus $s,z,Cz$; here $Cs=ts$ on live rows. The actual $Ae_g$ therefore restricts on the live set to $\gamma s+L(C)z$ for $\deg L\le1$. It vanishes at 3 and 4 by strictness, forcing $\gamma=0,\ L(b)=0$. If $L=0$, the whole outgoing column of $g$ vanishes, also at both ghosts by strictness, making the zero-weight stage literally removable. Consequently
\[
                (Ae_g)_i=\lambda(c_i-b)z_i\quad(i\in I),\qquad \lambda\ne0 .
\]
In particular $z_5=0$ whenever $c_5\ne b$, since $g>5$.

* If $c_5=b$, then $A_{52}=0$ because $b\ne t$ and $s_5=0$. Its quadratic and cubic primitive equations with predecessor nonzero clocks $t,b$ are the same as those of the extended old row 4. The corresponding two-by-two matrix is nonsingular since $tb(b-t)\ne0$, giving the same taps (including zero to old 4); the clock sum gives the same origin tap. This is a literal duplicate.
* If $c_5=t$, write $\delta=s_5/s_3=A_{52}/A_{32}$. Since $z_5=0$, its definition on this prefix gives $A_{53}=0$. Subtract $\delta$ times old row 3, extended by zeros, from old row 5. They have the same clock and $s$ scaled by $\delta$, so the pure cubic error cancels, as does the ghost-2 tap. For the only possible nonzero-clock remaining predecessor (old 4) the quadratic and cubic equations become $A_{54}b=(1-\delta)t^2/2$ and $A_{54}b^2=(1-\delta)t^3/3$. If $\delta\ne1$ they require $b=2t/3$, contrary to $b=3t/2$. Thus $\delta=1$, forcing a literal row-3 duplicate.
* Otherwise $c_5=x\notin\{b,t\}$, so $s_5=z_5=0$. All old pure grade-four directions vanish numerically at that live row: it is truly point-exact through quartic. Also $A_{52}=A_{53}=0$ as above. If $x=0$ the quadratic and clock sums give a literal origin duplicate. At $x\ne0$ the single nonzero-clock predecessor $b$ would have to integrate three successive powers, giving $A_{54} b^j=x^{j+1}/(j+1)$ for $j=1,2,3$. Consecutive ratios would give $b=2x/3=3x/4$, impossible.

Thus $g\ge6$ is impossible. The reductions give the same expression for $(Ae_g)_I$ already at $g=5$, since it was calibrated only at old 3,4. The distinct-clock and sole-zero-weight theorems do not by themselves cover the remaining $g=3,4,5$ single-defect-clock cases.
