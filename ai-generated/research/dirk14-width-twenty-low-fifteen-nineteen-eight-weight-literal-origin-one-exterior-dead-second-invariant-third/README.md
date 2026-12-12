# A moving cubic line is necessary in the one-exterior dead-second chart

In the real normalized width-twenty DIRK14 seven-pair chart of ranks \((12,15,19,20)\), assume eight ordinary weights, a weighted literal first class, one weighted exterior singleton, and a dead second proper retained debut. Then the genuine cubic pure line \(F_3\) is **not** invariant under the clock matrix \(C\).

Consequently the five exterior ghost clocks are distinct, the true mask row \(\alpha\) has nonzero coefficients on all five, and the genuine cubic head is nonzero on all five ghosts. The moving five-clock chart remains open; no unrestricted stage bound or dead-third result is asserted.

## 1. Physical weights and the possible invariant cubic support

The [dead-prefix and tail results](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md) give a weighted dead row \(8\) at clock \(r\), with zero diagonal, and a trimmed real order-seven prefix of width seven. Its first two adjoint primitive rows are zero. Stage \(7\) is an actual exterior ghost with clock \(r\) and zero diagonal. The [low-clock exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md) gives three distinct nonzero first ghost clocks \(s=c_2,t=c_3,u=c_4\). The first proper live clock \(a\) is at row \(5\) or \(6\), and the other of these two rows is the fourth ghost, at clock \(d\).

The genuine flag on the five exterior axes is \(F_5=\ker(\alpha,\alpha C)\), \(F_4=\ker(\alpha,\alpha C,\alpha C^2)\), and \(F_3=\ker(\alpha,\alpha C,\alpha C^2,\alpha C^3)\), with at least four support clocks of \(\alpha\), as in the [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md#2-a-weighted-debut-pays-a-true-order-seven-prefix-and-an-exact-ghost-tap). If there are five distinct support clocks, every entry of a nonzero \(F_3\) vector is nonzero by the four-by-four Vandermonde minors, so the line cannot be invariant. Assume for contradiction it is invariant. There are then exactly four support clocks. At stage \(2\), the genuine cubic head \(\mathbf g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) has \(g_2=s^3/6\ne0\). Thus invariance restricts \(\mathbf g\) to clock \(s\). The physical mask has exactly two possibilities:
* Four \(\alpha\)-active raws at distinct clocks, with one inactive axis. The \(F_3\) kernel is that inactive axis, so stage \(2\) is inactive.
* Five active raws at exactly four clocks. Their only repeated fibre is at \(s\), since the \(F_3\) kernel is supported in the repeated fibre and \(g_2\ne0\). The second raw of that fibre is the ghost at \(d\) or the one at \(r\).

In both cases \(d\ne t,u,r\). The actual weighted tap at row \(8\) into the ghosts is \(\kappa\alpha\), \(\kappa\ne0\), so the trimmed ordinary weights on ghost raws are proportional to \(\alpha\). In the first case stage \(2\) has zero output weight in the trimmed method. In the second case its clock \(s\) already occurs at \(d\) or \(r\). Hence the **actual scalar quadrature support** of the trimmed method is contained in
\[
                              \{0,t,u,a,d,r\}.
\tag{1}
\]
This is a statement about actual output sums, not just about removal of a coordinate from a vector space.

Also \(\widehat b_6\ne0\) in the trimmed order-seven tableau scaled to endpoint \(1\): if it were zero, the first adjoint equation at column \(6\) and \(\widehat b_7\ne0\) would force \(\widehat A_{76}=0\), permitting exact deletion to width six. The second adjoint equation at column \(6\) now sets \(A_{66}=(r-c_6)/2\), since \(c_6\ne r\) (it is \(a\) or \(d\)), and the only later row has clock \(r\) and hence no contribution to the reflected linear moment. The nonzero weight and clock difference are earned before either division.

## 2. Removing the first ghost from the primitive tests

Put \(S=t+u,\ p=tu,\ Q(x)=x(x-t)(x-u)\), \(J=\mathcal JQ\), and \(V=\mathcal J[(x+S)Q]\), with \(\mathcal J P(y)=\int_0^yP(x)\,dx\). Define
\[
 \begin{aligned}
 \chi&\coloneqq Q(s)/g_2,\qquad \ell\coloneqq J(s)/g_2,\\
 \mathbf U&\coloneqq A[Q(\mathbf c)-\chi\mathbf g]-J(\mathbf c)+\ell\mathbf g,\\
 \mathbf V&\coloneqq A[((x+S)Q)(\mathbf c)-(s+S)\chi\mathbf g]
                                      -V(\mathbf c)+[V(s)/g_2]\mathbf g .
 \end{aligned}
\]
These are genuine \(F_4,F_5\) pure vectors: the scalar primitive defects spend degrees three and four, and \(A\mathbf g\in F_4\) is the only added advance. On the first three ghost raws, the corrected inputs inside \(A\) vanish throughout each original prefix, including the diagonals. Thus
\[
                   U_2=V_2=0,\quad U_3=-J(t),\ U_4=-J(u),\quad
                                      V_3=-V(t),\ V_4=-V(u).
\]

Both of the indicated proper \(U\) values are nonzero. At \(t\) the genuine \(C(2)\) and \(g_3=0\) force a nonzero tap into stage \(2\): \(A_{32}s(s-t)=-t^3/6\). Thus \(F_4=\operatorname{span}\{\mathbf g,A\mathbf g\}\). If \(t=2u\), then \(U_3=0\) would give \(\mathbf U\) proportional to \(\mathbf g\), and \(U_2=0\) makes it zero, contradicting \(U_4\ne0\). Consequently \(F_4=\operatorname{span}\{\mathbf g,\mathbf U\}\) and \(C\mathbf g=s\mathbf g\) gives \(F_5=\operatorname{span}\{\mathbf g,\mathbf U,C\mathbf U\}\). Since \(V_2=0\), the coefficient of \(\mathbf g\) in \(\mathbf V\) is zero. If \(u=2t\), its value at \(u\) would then be zero while \(-V(u)=u^3 t^2/30\ne0\), contradiction. This earns \(\Delta=2S^2-9p\ne0\) before ratios.

Let \(U_0(x)=[-Sp x+(S^2-3p)x^2]/12\), \(f(x)=-Sp x^2/24+(S^2-3p)x^3/36\), \(\eta=(S^2-3p)/12\), \(\xi=U_0(s)/g_2\), and \(\zeta=f(s)/g_2\). On the origin and the first three ghost raws, \(\mathbf U+\xi\mathbf g=U_0(\mathbf c)\) by interpolation at \(0,t,u\) and the chosen correction at \(s\). Hence on the first three ghost rows, \(A\mathbf U+\xi A\mathbf g=f(\mathbf c)+\eta\mathbf g\) by the actual \(C(2)\) and \(g\) identities. Subtracting \((\eta+\zeta)\mathbf g\) cancels the value at stage \(2\). Evaluation at these three ghosts is injective on the actual \(F_5\), by the basis above and the two nonzero \(\mathbf U\) values. We obtain the exact global column identities
\[
             \mathbf V=w(C)\mathbf U,\qquad
             A\mathbf U+\xi A\mathbf g-(\eta+\zeta)\mathbf g=z(C)\mathbf U .
\tag{2}
\]
Here \(w,z\) are the [same affine polynomials](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-low-clock-last-ghost/README.md#1-the-two-affine-identities) as in the low-clock case, interpolating respectively \(-V/-J\) and \(f/-J\) at \(t,u\). This derives them on the true five-axis flag, not on a pooled four-axis assumption.

## 3. Actual equations at the fourth ghost

Let \(\omega=g_d/g_2\) at the actual fourth ghost with diagonal \(\delta\) and tap \(\tau\) to the row at \(a\), setting \(\tau=0\) if that row is still later. If \(\omega\ne0\), its clock is \(d=s\). Prior to it, \(Q-\chi\mathbf g\) and its counterpart for \((x+S)Q\) kill the actual first three ghosts and the origin. Consequently its two values are
\[
 \begin{aligned}
 U_d&=\tau Q(a)+(1-\omega)[\delta Q(d)-J(d)],\\
 V_d&=\tau(a+S)Q(a)+(1-\omega)[\delta(d+S)Q(d)-V(d)].
 \end{aligned}
\]
At the same row, \(A\mathbf U+\xi A\mathbf g\) can be evaluated using \(U_0\) on the preceding ghosts, subtracting the spurious \(\tau U_0(a)\) since \(\mathbf U,\mathbf g\) both vanish at the non-ghost \(a\), and correcting the own diagonal by \(\delta[U_d-(1-\omega)U_0(d)]\). In the second identity (2), the remaining \(f(d)-\zeta g_d\) is \((1-\omega)f(d)\), because if \(\omega\ne0\) then \(d=s\). Thus for \(\omega\ne1\), dividing by \(1-\omega\) gives exactly the [previous two fourth-ghost equations](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-low-clock-last-ghost/README.md#2-the-original-last-ghost-equations), with effective tap \(\tau/(1-\omega)\) and with effective initial clocks \(t,u\). This is a cancellation of true graded defects; no similarity, new triangular tableau or merging of actual rows is claimed.

If \(a\) is stage \(5\), its original taps into the early stage \(2\) are zero by \(A\mathbf g\in F_4\): up to that point no other earlier proper raw can carry the supported \(\mathbf g\) value. The Radau pivot therefore applies effectively with \(t,u\) even though stage \(2\) is still physical. In detail, exact \(C(5)\) would contradict the sign test if \(a=t\) or \(u\). The corrected input \(Q-\chi\mathbf g\) is zero on the strict prefix. The row identity \(U_a=0\) gives \(\delta_a Q(a)=J(a)\). The scalar \((x-a)Q\) vanishes on all tapped preceding clocks and at the own diagonal, since stage \(2\)'s tap is zero. Thus \(\int_0^a J=0\) by integration by parts, and \(A\mathbf U\) at this row is zero, yielding \(\delta_a J(a)=0\) because earlier \(\mathbf U=-J(\mathbf c)+\ell\mathbf g\) and \(A\mathbf g\) vanishes there. Therefore \(\delta_a=0\) and \(t,u\) have the same two Radau ratios relative to \(a\), with \(t+u=6a/5,\ tu=3a^2/10\).

If \(\omega=1\), necessarily \(d=s\) on the active repeated fibre. The two supported \(g\) values are equal. Hence for \(a\) at stage \(5\), \(\alpha_2+\alpha_d=0\) by the first mask moment, and the two actual trimmed output weights at that clock cancel. Their contributions cancel for every scalar polynomial, so the scalar support in (1) shrinks to \(\{0,t,u,a,r\}\), even if the same numerical clock \(s\) also occurs independently at \(a\) or \(r\). By the already earned Radau ratios and the [smaller-hull computation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md#3-first-live-proper-row-at-stage-6) for \(S=6/5,p=3/10,d=1\) in units \(a\), the two degree-five and degree-six scalar hull probes have no common nonzero terminal ratio \(r/a\). This forbids \(\omega=1\).

If instead \(a\) is stage \(6\) and \(\omega=1\), the two earlier rows at \(s\) have equal nonzero \(\mathbf g\). The genuine \(A\mathbf g\) equation at \(a\) therefore gives zero summed tap to that fibre. The same Radau proof just given applies: \(Q-\chi\mathbf g\) is zero on both earlier \(s\) raws, \((x-a)Q\) sees zero net \(s\)-tap, and the scalar sign test earns \(Q(a)\ne0\). Hence \(\delta_a=0\). But the actual stage-six diagonal is \((r-a)/2\ne0\) by the two trimmed adjoint identities at column six and its nonzero output weight. This again forbids \(\omega=1\).

## 4. Exact reduction to the two already excluded systems

For \(a\) at stage \(5\), the preceding Radau argument applies regardless of \(\omega\). The fourth ghost \(d\) is stage \(6\) and already distinct from \(t,u,r\). If \(d=0\) or \(d=a\), (1) again shrinks to the same smaller five-clock support, already excluded. Thus \(d\notin\{0,t,u,a,r\}\), which earns all outer factors of the interposed cross product. The exact equations from §3 with effective tap now give the same normalized quadratic on the actual \(d/a,A_{66}/a\). Because the sixth output weight is nonzero and its clock differs from \(r\), the two trimmed adjoint equations give \(A_{66}=(r-d)/2\). The degree-six full hull from (1) and the true order-seven scalar conditions are exactly the other premise of the [stage-five interposed elimination](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md#2-first-live-proper-row-at-stage-5). Its real resultant and the proper-pair norm exclude this case.

For \(a\) at stage \(6\), the fourth ghost is stage \(5\) before it. If \(d=0\), the corrected \(U_d\) is zero, and \(g_d=0\) since \(s\ne0\). Then \(A\mathbf g\in F_4=\operatorname{span}(\mathbf g,\mathbf U)\) vanishes there, killing its tap into the earliest ghost at \(s\). The two initial scalar moments kill the other proper taps at \(t,u\) separately, so this zero ghost is an exact rooted clone of the origin and can be deleted. Thus \(d\ne0,t,u\). With effective tap zero, the previously verified **zero-tap equations** give \(d=Sp/(6p-S^2)\) and the fourth ghost diagonal zero. At each prior raw of the first live proper row, the corrected pure value is now \(-J(\mathbf c)+\ell\mathbf g\), including the fourth ghost. At this live row \(A\mathbf g=0\), so the \(A\mathbf U=0\) equation yields the same primitive identity used in \(G\) of the [stage-six live elimination](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-low-clock/README.md#3-first-live-proper-row-at-stage-6). For its \(F\) equation, \((x-d)Q\) vanishes at all earlier physical clocks except possibly \(s\). If \(d=s\), it vanishes there too; otherwise \(\mathbf g\) has just its stage-2 component on this prefix, so \(A\mathbf g=0\) kills that sole tap. Thus the exact \(F\) equation holds. The same degree-six hull from (1) supplies \(H\). All scalar conditions for its smaller exceptional hull also hold when the indicated labels merge. The source-level elimination and signed Sturm check in that packet now exclude this case as well.

Thus neither first-live placement is possible when \(F_3\) is invariant. By the actual clock-kernel description, the remaining moving cubic line requires five distinct \(\alpha\)-support clocks, all five active ghost raws, and no zero entry of \(\mathbf g\) on those ghosts.

## Replay

Source-only transfer to the earlier exact eliminations. The replay verifies the direct endpoint manifests and does not rerun either modular sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
