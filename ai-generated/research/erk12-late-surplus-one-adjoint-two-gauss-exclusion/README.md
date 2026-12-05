# Two interior three-point donors are impossible

**Theorem.** In the real aligned nineteen-stage order-twelve late-surplus chart with full spread, one adjoint escape of head length one, a single-clock second adjoint and neutrality, **at most one** interior compensated donor has only three recipient clocks with nonzero pooled transfer. The proof uses chronology on the original tableau. It excludes the whole two-donor case, not the one-donor or no-donor cases. The unrestricted real order-twelve stage interval remains 19–20.

Suppose two donors attain three. The [finite-clock theorem](../erk12-late-surplus-one-adjoint-two-gauss-clocks/README.md) gives exactly fourteen reflected clocks: the seven Lobatto nodes, the half clock of the first interior compensated node, and two disjoint three-point Gauss rules. The forward stage-two clock is nonzero. Except on a single clock fibre, all Butcher weight vectors through grade six are constant on each fibre; write \(\eta\) for the exceptional **label**, not a selected physical stage. The invariant row space on a label of multiplicity \(m\) has dimension \(m-1\), except on \(\eta\) where it has dimension \(m-2\). We show that the forward tableau must use a third physical occurrence of \(\eta\) before its last compensated output there, while the adjoint tableau permits only two.

## A repeated forward clock must change its cubic defect

Scale the actual matrix and clocks by the nonzero forward stage-two clock: in this proof \(A\) denotes the scaled matrix, \(\mathbf x\coloneqq A\mathbf1\), and \(X\coloneqq\operatorname{diag}(\mathbf x)\), so \(x_2=1\). Powers in vector polynomial evaluations are entrywise. Normalize the actual forward defects as
\[
 \mathbf d\coloneqq A\mathbf x-\tfrac12\mathbf x^{\odot2},
 \qquad \mathbf w\coloneqq A\mathbf d.                             \tag{1}
\]
The finite-clock theorem gives \(\mathbf d=-\tfrac12\mathbf1_{x=1}\). Here \(x=1\) is the reflected half-clock fibre, **not** the terminal Lobatto endpoint. The spaces of differences from the scalar polynomial model are unchanged by this scaling.

We first need \(\mathbf w\) to vanish on the whole fibre \(x=1\). In fact this fibre cannot be \(\eta\). Otherwise, for either of the two minimal donors, the order-six extracted output from the [prefix theorem](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md) kills \(\mathbf d\odot\mathbf f\) for every \(\mathbf f\in F_3\): this is a scalar-model-zero input of grade at most five. Since \(\mathbf d\) is constant nonzero only on \(x=1\), the contribution of that fibre to its evaluation of \(\mathbf f\) vanishes. Elsewhere \(\mathbf f\) is fibrewise constant, so only that donor's three Gauss targets can contribute. The three moments obtained by marking \(\mathbf f\) by \(1,x,x^2\) force all three values to vanish. The seven fixed clocks likewise have zero \(F_3\)-values by their nonzero localized compensated masses. The two triples and the fixed clocks account for all labels except \(x=1\). Thus \(F_3\) would be supported on a single clock and hence clock-invariant, contrary to the finite-clock theorem. Therefore \(\eta\ne1\) in these normalized forward coordinates, and \(\mathbf w\) is constant at \(x=1\). Its second physical entry is zero by strictness, proving the claim.

Let \(s,t\) be the first two distinct new values of \(x\) outside \(\{0,1\}\), in **forward physical order**. At the first \(s\) all predecessors have clock zero or one. From \(A\mathbf x=\mathbf x^{\odot2}/2+\mathbf d\), the sum of its entries on earlier clock-one columns is \(s^2/2\). Hence \(w_s=-s^2/4\), while \(\mathbf w\) was zero before it: on the earlier zero-or-one prefix, \(w_i=-(x_i^2/2+d_i)/2=0\). Here a subscript \(s\) or \(t\) denotes the first indicated occurrence, not a pooled value.

Thus \(\mathbf d,\mathbf w\) span \(F_3\), which has dimension two. Since \(X\mathbf d=\mathbf d\) and \(F_3\) is not clock-invariant, they and \(X\mathbf w\) span the three-dimensional \(F_4\). Comparing the second physical entry and first \(s\) entry of the indicated defects gives
\[
\begin{aligned}
 A\mathbf x^{\odot2}&=\mathbf x^{\odot3}/3+2\mathbf d/3+\beta\mathbf w,\\
 A\mathbf x^{\odot3}&=\mathbf x^{\odot4}/4+\mathbf d/2+(\gamma I+\lambda X)\mathbf w,\\
 A\mathbf w&=h(X-sI)\mathbf w,\\
 \beta&=4s/3-2,\qquad \gamma+\lambda s=s^2-2 .                  \tag{2}
\end{aligned}
\]
Indeed the first difference belongs to \(F_3\), the next two to \(F_4\); both \(A\mathbf x^{\odot2}\) and \(A\mathbf x^{\odot3}\) equal \(s^2/2\) on that first \(s\), and \(A\mathbf w\) is zero there.

For any row whose predecessors all have labels in \(\{0,1,s\}\), the predecessor values satisfy \(x^2=sx+(1-s)\mathbf1_{x=1}\). Apply \(A\), use (1)–(2), and obtain
\[
 w_i=P(x_i)+2P(1)d_i,\qquad
 P(X)\coloneqq X^3/(2s)-3X^2/4 .                                 \tag{3}
\]
In particular this holds through the first \(t\), with \(w_t=t^2(2t-3s)/(4s)\). On that row the sum of entries at clock one is \(-2w_t\) and the sum at clock \(s\) is \(t^2(t-s)/s^2\), by (1). Since all earlier \(w\)-values are zero or \(-s^2/4\), it follows that \((A\mathbf w)_t=-t^2(t-s)/4\ne0\). Thus \(2t-3s\ne0\) before division. Using also \((A\mathbf x^{\odot3})_t=-2w_t+s t^2(t-s)\), (2) gives
\[
 h=-s/(2t-3s),\qquad \lambda=h(t-s),\qquad
 \gamma=s^2-2-\lambda s .                                        \tag{4}
\]

The next goal is to determine how the first new clock after \(t\) can occur. As long as all predecessors still obey (3), applying \(A\) to that equality gives, on a row of clean clock \(z\ne1\),
\[
 D(z)w_i=H(z),\quad
 D(z)\coloneqq\frac{-st+(3s-t)z}{2(3s-2t)},\qquad
 H(z)\coloneqq\frac{z^3(z-2s)}{8s}.                              \tag{5}
\]
This uses the actual identities (2), not an assumed stage-order rule. Independently, the polynomial \(Q(X)\coloneqq X(X-s)(X-t)\) satisfies \(Q(\mathbf x)+2Q(1)\mathbf d=0\) on **every** predecessor in \(\{0,1,s,t\}\), regardless of \(\mathbf w\). Applying \(A\) and (2) gives
\[
 0=(JQ)(z)+T(z)w_i,\qquad
 T(z)\coloneqq-(s+t)\beta+\gamma+\lambda z+2(1-s)(1-t),          \tag{6}
\]
where \((JQ)(z)=\int_0^z Q(y)\,dy\). Eliminating \(w_i\), without dividing by \(D(z)\), gives the exact identity
\[
 D(z)(JQ)(z)+T(z)H(z)=\frac{s z^2(z-s)(z-t)^2}{4(3s-2t)} .       \tag{7}
\]
The right side is nonzero at a third distinct new clock \(z\notin\{0,1,s,t\}\). Consequently (3) must already have failed at a **repeat** before that clock occurs. Take the first failure. At clock one the identity cannot fail, since there \(w_i=0=P(1)+2P(1)d_i\). At clocks \(0,s,t\) the initial values satisfy (3) and (5), and the new row satisfies (5) because no predecessor failed. Thus a change can occur only where \(D\) vanishes. We have
\[
 D(0)=\frac{-st}{2(3s-2t)},\qquad D(s)=s/2,\qquad
 D(t)=\frac{t(2s-t)}{2(3s-2t)} .                                  \tag{8}
\]
It follows that **\(t=2s\), and the change is on a second physical occurrence of \(t\), before any third new clock**. In particular \(t=\eta\): two entries of the same \(E_6\) vector \(\mathbf w\) disagree at that clock.

## The Gauss donor has already spent both available stages

It remains to identify the possible doubling \(t=2s\). In each of the fifty finite grids from the finite-clock theorem, discard \(0,1\) in normalized forward coordinates and test all \(12\cdot11\) ordered pairs of remaining labels. There are just two types:
* two fixed labels; or
* \(s\) is the middle Gauss recipient of one minimal donor, and \(t\) is that very fixed donor.

For exactness, \(10{,}000{,}019\) is prime; the fixed quintic splits with five distinct roots there, as does the square root in the Gauss triples. The replay tests all \(6{,}600\) pairs in all marked grids, verifies all fourteen labels remain distinct and every normalization denominator is a unit. The 150 doubled pairs consist of fifty fixed/fixed and one hundred midpoint/own-donor pairs. Any characteristic-zero equality reduces at a place of the finite splitting field to such an equality, with the same labels up to permutation of the five roots and exchange of the two outer Gauss points. The fixed/fixed type is impossible: \(s\ne t=\eta\) would be a nonexceptional fixed clock, where \(\mathbf w\) is constant and its nonzero compensated mass forces it to be zero. But \(w_s=-s^2/4\ne0\).

We are left with the midpoint and its donor \(t\). Let \(j\) be the last **forward** physical occurrence of \(t\) with nonzero compensated output. Its two other Gauss targets are different from \(0,1,s,t\). They can appear only after the second \(t\) stage just proved. Both have nonzero pooled transfer from donor \(t\); strictness of the original tableau therefore requires a \(t\)-stage with nonzero compensated output **after** those earlier target occurrences. In particular at least three occurrences of \(t\) are at or before \(j\): the original \(t\), its repeat where (3) failed, and stage \(j\).

This conflicts with the exact multiplicity of its fibre. Write \(k_t\) for its dimension in the invariant adjoint row space. Since \(t=\eta\), the finite-clock theorem gives precisely \(2+k_t\) physical occurrences. The \(k_t\) original localized adjoint pivot stages at this label all occur **after** \(j\) in forward order. To see the strict inequality, return momentarily to reverse order: any second-adjoint pivot precedes the first nonzero third-adjoint pivot by strictness, and hence precedes the first compensated interior score. At either of the first two compensated interior labels, its own third-adjoint pivot strictly precedes its first compensated score on that label, by the [single-head support theorem](../erk12-nineteen-aligned-resonant-adjoint-support/README.md). The third remaining such pivot is on the nonfixed half clock and cannot be at \(t\). These are all the localized pivots; if two share \(t\), they are distinct original stages. Thus at most two physical occurrences of \(t\) are at or before \(j\), the contradiction.

Run `python3 check.py` for the symbolic proof identities and the finite arithmetic. This is a mathematical exclusion with exact arithmetic replay, not a new native Lean certificate.
