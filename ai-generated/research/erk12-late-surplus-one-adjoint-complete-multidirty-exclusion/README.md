# Complete exclusion of more than one dirty abscissa in the neutral one-adjoint chart

**Theorem.** Let a real nineteen-stage explicit tableau of order twelve lie in the **neutral aligned full-spread late-surplus chart with one length-one adjoint escape and a single-clock second adjoint**. Its quadratic defect $A\mathbf c-\mathbf c^{\odot2}/2$ is nonzero at exactly **one distinct numerical abscissa**. There may be several dirty physical stages with that abscissa. No hypothesis on the number of distinct abscissae, recipient pools, positivity of individual tableau coefficients, or order of fixed nodes is imposed. This is an exclusion within the stated chart, not a proof that all nineteen-stage tableaux fail. The real unrestricted ERK12 interval remains 19–20.

If there were more than one dirty abscissa, [one-or-five](../erk12-late-surplus-one-adjoint-exactly-five-dirty-abscissae/README.md) gives five. The first three distinct nonzero clean abscissae, normalized by the first, would be $1,t,v$, coinciding with the third, fourth and fifth dirty abscissae. By the [truthful third-stage theorem](../erk12-late-surplus-one-adjoint-five-dirty-truthful-third-forced/README.md), $1,t$ are nonfixed, $v$ is fixed, and its first clean row is truthful. In these normalized units
\[
 q(v)=48v^5-324v^4+890v^3-1245v^2+880v-250=0,\qquad
 t=\frac{v(4v^2-9v+5)}{6v^2-15v+10}.
\]
Here $q$ is irreducible over $\mathbb Q$ (irreducible, degree-preserving reduction modulo 7); the relevant real root lies in $(1.95,1.96)$. We will first force one additional clean abscissa, then use it to contradict the next fixed stage.

## The fourth nonzero clean abscissa belongs to the same quintic field

Let $P=1-3X/t+(4/t-2)X^2$, $B=(X-t)X(X-1)(X-1/2)$, $H=I_B$, $W=X(X-1)(X-t)P$, writing $I_f(X)=\int_0^X f(z)\,dz$. The [two original inputs](../erk12-late-surplus-one-adjoint-five-dirty-exactly-one-early-fixed/README.md) used below are
\[
 \mathbf T=(C-vI)\mathbf S,\qquad
 \mathbf G=\mathbf U-\eta\mathbf W,\qquad
 \eta=\frac{v(v-1)(t-1)}{2(2t-1)P(v)},
\]
with scalar models $T=(X-v)B$ and $G=H-\eta W$. As before $\mathbf U=A\mathbf S$ and $\mathbf h=H(\mathbf c)-\mathbf U$. At a clean stage the actual $T$ value equals $T(c_i)$, whereas the actual $G$ value equals **$G(c_i)-h_i$**, not necessarily $G(c_i)$. On every previously seen status $\mathbf T$ is zero, since all five dirty values vanish and $T(0)=T(1)=T(t)=T(v)=0$. The input $\mathbf G$ is zero on the first representatives of all these statuses by the preceding original-stage construction.

Let $y$ denote the first clean occurrence outside $0,1,t,v$; other clean labels exist as all seven fixed abscissae occur cleanly. We first show $\mathbf G$ vanishes on every predecessor, **without assuming** that sixth-grade profiles are constant at any repeated status. On clean stages the defects $I_T-A\mathbf T$ and $I_G-A\mathbf G$ are respectively $D_T(C)\mathbf h$ and $D_G(C)\mathbf h$. Here $D_f$ is the affine interpolant of $I_f/H$ at $1,t$, justified by both inputs vanishing on predecessors of the two first clean representatives. On dirty stages a respective term $P(c_i)V_f(c_i)$ is added, with $V_f$ a quartic or lower.

Suppose a predecessor were the first one with $G_i\ne0$. It repeats a previously seen status since its first representative had zero value. At the two occurrences all predecessors of the respective rows have zero $\mathbf T,\mathbf G$. Subtract the true defect equations. The $P V_f$ terms, if present, cancel because the status and numerical abscissa coincide. The variation of $G_i$ is precisely the variation of $U_i$, since $W_i$ is constant within a status, so the two $h_i$ differ. We would have $D_T(c_i)=D_G(c_i)=0$. The exact arithmetic below verifies that the two affine coefficient polynomials have nonzero determinant in $K=\mathbb Q[v]/(q)$, precluding this at **every** numerical abscissa, whether or not that abscissa itself belongs to $K$.

Consequently $A\mathbf T=A\mathbf G=0$ at the new clean $y$. In particular $I_T(y)=D_T(y)h_y$ and $I_G(y)=D_G(y)h_y$. Eliminate $h_y$. The exact polynomial $I_TD_G-I_GD_T$ in $K[X]$ has degree seven and factors as
\[
        \alpha X^2(X-1)(X-t)(X-v)^2(X-y_*),\qquad \alpha\ne0.
\]
The only new abscissa is thus $y=y_*$, where
\[
 y_*=\frac{437073185-1039741875v+999788030v^2-451068012v^3+80434704v^4}{28897345}.
\]
Both the factorization and $D_T(y)\ne0$ are verified directly in $K$. Thus $h_y=I_T(y)/D_T(y)$ is fixed, including when this clean stage shares a numerical abscissa with an earlier dirty stage.

This new clean abscissa cannot be fixed. At the primes $1321$ and $10{,}000{,}019$, choose the simple images $v=122$ and $v=3803654$, respectively. The exact images of $(t,y)$ are $(104,148)$ and $(2488641,9849206)$. At both primes the five interior fixed nodes are all distinct simple roots of their fixed polynomial, distinct from the endpoint $1$ and from zero. If $y$ and $v$ were two distinct positive fixed nodes, $y/v$ would be one of their thirty ordered ratios. It is not at either prime. The place argument applies to the whole field $K$, by irreducibility of $q$, extending to the splitting field of the fixed nodes. No arbitrary tableau coordinate is reduced.

## One more genuine input cannot be integrated at the next fixed row

Now there are five dirty statuses, seven clean fixed statuses, and the three clean nonfixed statuses $1,t,y$, exhausting the [total local dimension fifteen](../erk12-late-surplus-one-adjoint-small-clock-six-dirty-shared-fixed-prefix/README.md). Every grade-six feature is constant on each status; every clean fixed stage is individually truthful. In particular future repetitions of $y$ have that same $h_y$ and actual $G$ value.

Set $g_y=G(y)-h_y$ and form the true grade-five input
\[
     \mathbf L=g_y\mathbf T-T(y)\mathbf G,\qquad L=g_y T-T(y)G .
\]
It vanishes on all dirty stages and all clean stages at $0,1,t,v,y$. Indeed it already vanished at the first representatives of the nine older statuses because both inputs did, and the newly proved status constancy handles all repeats. At clean $y$ its value is zero precisely because the coefficient used the **actual** value $g_y$. There are other clean fixed abscissae since only $0,v$ have been seen. At the first clean occurrence of any other fixed abscissa $Z$, every predecessor has zero $L_i$, and the target is individually truthful through grade six. Hence $I_L(Z)=0$.

But $Z/v$ is an ordered ratio of distinct positive fixed nodes. The exact residue verifier evaluates $I_L$ at all thirty possible images at each of the two good primes. All thirty values are **nonzero** at each prime. The finite computations involve only fixed algebraic coefficients, and all denominators used in reconstructing $t,y,h_y,\eta$ are units at the specified places. This is a contradiction to the last possible multidirty case. At least one dirty stage exists because the nonzero second abscissa gives quadratic defect $-c_2^2/2$ there. This proves the stated solitary-abscissa theorem. It is a written proof with exact characteristic-zero algebra and two independent good-place replays, not a native Lean certificate.
