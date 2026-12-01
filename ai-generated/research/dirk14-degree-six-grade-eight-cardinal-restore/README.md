# Two exact cardinal dependencies reduce the signed scalar attachment

This is a reusable **scalar attachment lemma**, separate from literal higher reverse rows or physical top-correction restoration. It applies to a separated degree-six fold with one new origin, seven already matched proper new clocks and two unassigned proper clocks. It does not imply real filler roots, nonzero individual masses, causal availability, or an order bound.

## Cardinal rule and original contact residuals

Write $x_1,\ldots,x_7$ for the distinct nonzero proper clocks already fixed and $L_7$ for their monic hull. Let $B$ be the monic degree-five old hull with no old/new collisions. Write $L_4$ for the hull of the first four proper clocks. The two new proper clocks are to be represented by a monic quadratic $T$, so $L_9=L_7T$ and the complete scalar hull is $\Omega=B X L_9$ (fifteen nodes including the separate origin). Define
\[
      M_i=\int_0^1 B(t)t\,T(t)\frac{L_7(t)}{t-x_i}\,dt .
\]
On distinct roots, the degree-thirteen signed rule has weights $(M_i+\tau)/\Omega'(x_i)$, with common scalar slack $\tau$ (the degree-fourteen defect). This follows by integrating the degree-fourteen cardinal rows and adding their top coefficients times $\tau$. It does not assign signs.

Let $h_i,u_i$ be the original normalized heights, with $u_i=0$ at the first four proper clocks. Suppose two true polynomial relations on the seven known clocks are
\[
          p_j+h q_j+\alpha_j u=0,\qquad
          p_j\in X P_5,\ q_j\in P_3,\quad
          \int_0^1 Bp_j P_2=0.
\]
A nonzero common physical height scale can be absorbed into these polynomials. For a quadratic $Q$ and $S=L_4\ell$ with $\deg\ell\le1$, use the original signed-mass residuals
\[
  \epsilon_{h,i}=(M_i+\tau)h_i/x_i-Q(x_i),\qquad
  \epsilon_{u,i}=(M_i+\tau)u_i/x_i-S(x_i).
\]
Both equalities at the new origin would hold automatically, since its actual heights are zero.

## Two dependence identities, not ill-conditioned determinant tests

For every $f\in P_6$, cardinal interpolation gives
\[
 \sum_i \frac{(M_i+\tau)f(x_i)}{L_7'(x_i)}
      =\int_0^1 B(t)t\,T(t) f(t)\,dt+\tau[X^6]f .
\]
Apply this with $f=p_j/X\in P_5$. Both terms on the right vanish, using the original old moments and the degree-two $T$. Also the leading-cardinal sums for $Q q_j$ and $S$ vanish because both have degree at most five. Consequently the literal relations give the two **exact** identities
\[
    \sum_i\frac{q_j(x_i)\epsilon_{h,i}
                    +\alpha_j\epsilon_{u,i}}{L_7'(x_i)}=0
        \qquad (j=1,2).
\]
Taking the combination $\alpha_2$ times the first minus $\alpha_1$ times the second removes the $u$ residuals and leaves the coefficient $D=\alpha_2 q_1-\alpha_1 q_2$ against $\epsilon_h$. Thus, whenever $D(x_i)\ne0$ at the omitted row, six true $h$ equations force the seventh. Their six unknowns are the two lower coefficients of monic $T$, $\tau$, and the three coefficients of $Q$. A nonzero six-by-six pivot is an independent guard; the lemma makes no such claim at a singular pivot.

After these $h$ equations, assume at least one $\alpha_j\ne0$. Each $u$ equation at the first four sites holds automatically, and any two of the other three uniquely fix $\ell$ (their coordinates are distinct and $L_4$ is nonzero there). The other exact left identity forces the last $u$ equation. Neither identity divides by a target $u$ or assumes positive weights.

## Both old relations also extend to the two unassigned clocks

For $\tilde p=p/X$, define the polynomial
\[
 R_p(z)=\int_0^1 B(t)t\,
        \frac{\tilde p(z)L_9(t)-\tilde p(t)L_9(z)}{t-z}\,dt
         +\tau\tilde p(z).
\]
It has degree at most five. Indeed split the divided difference into one involving $L_9$ times $\tilde p(t)$ and one involving $\tilde p$ times $L_9(t)$. The latter has degree at most four in $z$; the coefficients of degrees eight, seven and six in the former are the original moments $\int Bp P_2$. They vanish exactly. At a clock of $L_9$, $R_p$ equals $(M+\tau)\tilde p$. The matched seven proper clocks therefore make $R_{p_j}+Q q_j+\alpha_j S$ vanish at seven distinct sites, while its degree is at most five. It is identically zero. Hence at any two distinct real new roots of $T$ disjoint from the other sites, with nonzero masses, the assigned heights
\[
                h=z Q(z)/(M+\tau),\qquad u=z S(z)/(M+\tau)
\]
satisfy both old relations on the true signed scalar rule. This restores neither the original $\Delta_j$ correction moments nor the remaining original causal/marked rows.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

A standalone rational example checks the actual left identities on nonzero test residuals, the forced extra scalar contacts, and both full divided-cardinal identities. It is not an RK tableau or an example requiring real filler roots.
