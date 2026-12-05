# Thirteen clocks: the two mixed recipients cannot both be fixed

**Theorem.** In the real nineteen-stage neutral, aligned late-surplus, full-spread, single-escape-length-one case with single-clock second adjoint, suppose there are thirteen distinct numerical clocks and an interior compensated donor has exactly three recipient-clock pools. If the forward quadratic defect is nonzero on more than one numerical clock, then:

1. Its three Gauss recipient labels are **entirely dirty**. There are exactly two other labels with both clean and dirty stages. Each carries nonzero and opposite clean and dirty transfers from the minimal donor. **At least one of these two mixed labels is nonfixed.**
2. There are five or six dirty numerical labels in total. If there are six, the one beyond the Gauss triple and the two mixed labels is nonfixed and entirely dirty.
3. The first positive clean fixed stage is preceded by at least two distinct **nonzero** clean nonfixed clock values, whose signs are unrestricted.

Here dirty refers to an actual stage where \(\mathbf d=A\mathbf c-\mathbf c^{\odot2}/2\) is nonzero. A mixed label is a single clock shared by stages of both statuses, not two independent donor nodes. The solitary-defect case at thirteen clocks and the possible nonfixed mixed labels remain open. There is no unrestricted stage-bound change.

**Clarification to the fourteen-clock resonance statement (manifest `5ab88bb9ba299c4ba8474a363bde1b7ca56cff6b3dbba03bfeb0c00e8fdea227`).** Its opening phrase “positive/nonzero clean clocks” means **the first two distinct nonzero clean clocks in forward order, of either sign**. Only the nonzero *fixed* Lobatto clocks are known in this argument to be positive. The proof, determinant and receipts of that earlier packet are unchanged.

## The physical statuses and the first honest fixed stage

Use the [mixed-transfer theorem](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md). It gives at least five dirty labels, a nonzero polynomial \(P\) of degree at most two with \(d_i=P(c_i)\) on all dirty stages, and at least two mixed off-Gauss labels carrying canceling nonzero transfers. At thirteen clocks these two mixed fibres exhaust the fifteen local feature dimensions: \(13+2=15\). Every \(E_6\) vector is constant per clock and status. The minimal donor must have nonzero dirty transfer at five or more labels by its four moments; the only possibilities are the two mixed off-triple labels and the three Gauss labels. All five must occur. Since no further mixed fibre is possible, all three Gauss labels are purely dirty.

Every fixed clock has a clean stage. The compensated mass of its dirty part is zero by testing \(\mathbf d\); hence all \(F_6\) values on every clean fixed stage are zero. The forward terminal clock one occurs as a clean stage only at physical stage nineteen, since \(\mathbf e_{19}\in E_6\); thus the first positive clean fixed stage has an interior Lobatto clock \(w\in(0,1)\).

Define \(I_k(z)\coloneqq\int_0^z x^kP(x)\,dx\). For \(k=1,2,3\), the actual stage sum from \(C^k(P(\mathbf c)-\mathbf d)\) equals \(I_k(w)\) on the fixed clean stage: the difference is in \(F_{k+3}\). Only clean nonzero predecessor clocks contribute. On *any* clean stage of clock \(z\), its first sum equals \(I_1(z)\) because \(F_4=\mathbf d\mathcal P_2(C)\). With no nonzero clean predecessor before the first clean fixed row, all three \(I_k(w)\) vanish; this contradicts \(\int_0^w xP(x)^2\,dx>0\).

If only one nonzero clean clock \(v\) occurs before that fixed row, applying the first moment to its first physical occurrence and the three moments to the fixed row yields
\[
 I_1(v)=0,qquad I_2(w)-vI_1(w)=0,qquad I_3(w)-vI_2(w)=0.         \tag{1}
\]
These equations cannot hold for real \(v\ne0\), even outside \([0,w]\). Scale the fixed positive \(w\) to one and set \(q=v/w\). Their determinant on the coefficients of the nonzero quadratic-or-lower polynomial \(P(wX)\) is
\[
 \frac{q^2}{43200}(150q^4-420q^3+435q^2-200q+36).
\]
The exact Sturm sequence has two variations at each infinity, so the quartic has no real root. At least two distinct nonfixed nonzero clean clocks therefore precede the first clean fixed one. All seven fixed labels have clean stages, giving at least nine clean labels in total. There are only fifteen physical feature cells (the two mixed clocks each contribute two statuses), so at most six labels are dirty. If six, the nine clean labels comprise seven fixed and two nonfixed; any additional dirty label outside the five mandatory dirty-transfer sites must be nonfixed and purely dirty.

## If both mixed labels were fixed, all dirty abscissae would be known

Assume now that the mixed labels \(a,b\) are both fixed Lobatto nodes. The three Gauss recipient labels of the minimal donor of forward clock \(t\) have exactly their Gauss weights on the dirty part. Multiply the four extracted dirty moments by polynomials divisible by \((X-a)(X-b)\) to remove the two unknown mixed transfers. Gauss exactness on \([0,t]\) gives
\[
 \int_0^t (x-a)(x-b)P(x)\,dx=0,qquad
 \int_0^t x(x-a)(x-b)P(x)\,dx=0.                                  \tag{2}
\]
These determine the projective coefficient vector of \(P\). Concretely take the cross product of the two moment rows in the monomial basis. Its quadratic leading coefficient is a unit at the split prime below in all 105 choices \((t,\{a,b\})\); the true \(P\) differs only by a nonzero scale.

If there are five dirty labels, their values are already the three Gauss nodes and \(a,b\). Suppose there are six. In addition to the seven fixed and three Gauss labels, the thirteen clocks contain just three further labels. One of these is known: the reflected half clock is half an interior fixed root \(u\), so its **forward** value is \(z_0=1-u/2\). Of those three labels, two are clean and one is purely dirty. We claim the purely dirty one must be \(z_0\).

Let \(v_1,v_2\) be the two nonzero clean nonfixed labels in forward order of first occurrence. They precede \(w\). We have
\[
 I_1(v_1)=0,qquad
 I_3(w)-(v_1+v_2)I_2(w)+v_1v_2 I_1(w)=0.                          \tag{3}
\]
Writing \(P=P_0+P_1X+P_2X^2\), set \(K(X)\coloneqq P_0/2+P_1X/3+P_2X^2/4\). The first equation gives \(K(v_1)=0\); in all 525 choices of \(t,a,b,u\) one has \(K(z_0)\ne0\). If \(v_2=z_0\), the second equation in (3) gives a linear equation \(L v_1+N=0\) with
\[
          L=z_0 I_1(w)-I_2(w),\qquad N=I_3(w)-z_0I_2(w).
\]
Its homogeneous resultant with \(K=k_2X^2+k_1X+k_0\) is \(k_2N^2-k_1NL+k_0L^2\), nonzero in all 2,625 choices including \(w\). This avoids dividing by \(L\). The leading coefficient of \(K\) is a unit at the good place. Thus neither clean nonfixed clock equals \(z_0\). In either the five- or six-dirty case, all dirty values are now among the six explicit possibilities: the Gauss triple, \(a,b,z_0\).

## The first three distinct dirty clocks contradict their actual incoming rows

Let \(\theta,\sigma,y\) be the first three distinct dirty numerical labels in forward order. They precede the first nonzero clean stage. Indeed at such a clean stage both \(A\mathbf d\in F_3\) and \(AC\mathbf d\in F_4\) vanish. With at most two distinct dirty predecessor groups these two moments force both their grouped incoming coefficients to vanish; previous clean zero-clock stages cannot contribute to \(A\mathbf c\). This would give \((A\mathbf c)_i=0\ne c_i^2/2\). The first dirty label is \(\theta=c_2\ne0\), and hence the true scale of the polynomial in (2) is set by \(P(\theta)=-\theta^2/2\). The second or third dirty clock may be zero.

The two-dimensional \(F_3=\mathbf d\mathcal P_1(C)\) supplies constants \(h,l\) with
\[
 A\mathbf d=h(C-\theta I)\mathbf d,\qquad
 A\mathbf c^{\odot2}=\mathbf c^{\odot3}/3+
       (2\theta I/3+l(C-\theta I))\mathbf d.                       \tag{4}
\]
Both intercepts follow from the true stage-two values. The first \(\sigma\)-row has only the earlier dirty group \(\theta\) and clean zeros available. Put \(U=P(\sigma)+\sigma^2/2\). Its grouped \(\theta\)-tap is \(U/\theta\), so
\[
 h=\frac{P(\theta)U}{\theta(\sigma-\theta)P(\sigma)},\qquad
 l=\frac{\theta U-\sigma^3/3-2\theta P(\sigma)/3}
                {(\sigma-\theta)P(\sigma)}.                         \tag{5}
\]
At the first \(y\), strictly earlier dirty clocks are \(\theta,\sigma\); all previous clean clocks are zero. Thus the three true features \(A\mathbf c,A\mathbf d,A\mathbf c^{\odot2}\) imply
\[
 \begin{pmatrix}P(y)+y^2/2\\h(y-\theta)P(y)\\y^3/3+(2\theta/3+l(y-\theta))P(y)\end{pmatrix}
 \in\operatorname{span}\left\{
 \begin{pmatrix}\theta\\P(\theta)\\\theta^2\end{pmatrix},
 \begin{pmatrix}\sigma\\P(\sigma)\\\sigma^2\end{pmatrix}\right\}.       \tag{6}
\]
The 60,000 exact determinants over the superset of all three distinct ordered dirty labels among the six candidates with \(\theta\ne0\) are **all nonzero**. Hence the two mixed recipient labels cannot both be fixed.

The computation uses the prime \(10{,}000{,}019\), where the Lobatto quintic and Gauss quadratic split without collisions. All possible label choices, both roots of the Gaussian radical through the pair of outer nodes, all required nonzero \(P\)-values and every denominator in (5) are checked. The labels, projectively reconstructed quadratic and stage-two scale are algebraic with unit denominators at the selected place. A real solution would reduce to one of the rejected cases; no other free stage coefficients are specialized. Run the versioned shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -`. This is not a native Lean certificate.
