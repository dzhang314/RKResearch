# Invariant \(f_6=6\): the two-ghost four-head mask and the only remaining mixed quartic entrance

**Scope.** Assume a real strict eighteen-stage tableau of genuine ordinary rooted
order at least twelve with exactly two physical zero output weights.
Use grade = tree size minus one, the actual numerical banks \(E_j\),
their genuine zero-model spaces \(F_j\), and the genuine backward rows \(L_j\).
This note treats the invariant alternative
\[
      f_6=6,\qquad CF_6\subset F_6,\qquad F_6\cap\ker B=\ker B
\]
where \(C=\operatorname{diag}(c)\), \(c=A1\), \(B=\operatorname{diag}(b)\).
It assumes \(\dim BF_4=3\) and \(Bd\ne0\), where \(d=Ac-c^2/2\).
These last two hypotheses are automatic if \(f_4=3\) and \(F_4\cap\ker B=0\).
All such quartic-rank-three cases are excluded, even if the actual
grade-five ghost line is a mixed line at a repeated clock.
Also excluded under the same main hypotheses are a literal grade-four
ghost axis, or two ghosts both silent in \(d\).
The remaining mixed grade-four case has the exact physical entrance in
section 4. No statement about unrestricted width eighteen follows.

## 1. The four living head labels and the actual pure reads

Here \(G=\ker B\) is the actual two-coordinate ghost plane and
\(H_j=F_j\cap G\). We use the
[global \(f_6=6\) rank split](../erk12-eighteen-two-ghost-f6six-ingress/README.md).
The hypothesis \(H_6=G\) forces both ghosts to be internal, since
every true pure read at physical origin is zero. The cited invariant
alternative gives
\[
 \begin{gathered}
 f_5=5,\quad F_6=F_5+CF_5,\quad bA=b(I-C),\quad c_{18}=1,\\
 h=2b(I-C)A-b(I-C)^2,\quad
 L_j=hP_{j-2}(c)\quad(2\le j\le5),\\
 L_4=\operatorname{Ann}(E_7),\quad
 L_3=\operatorname{Ann}(E_8),\quad
 L_2=\operatorname{Ann}(E_9),\qquad
 \dim L_j=j-1 .
 \end{gathered}
\]
As usual \(P_j\) is the polynomial space of degree at most \(j\);
rows and columns are identified for weighted pure reads.
The endpoint is living by trimming and the width floor and its literal
axis lies in \(E_7\); \(F_4\) therefore vanishes at physical 18 by the
paid product with that axis. The ordinary output at the physical
origin is nonzero because both ghosts are internal.

The true weighted products give \(BF_4=L_4\) by rank and
\(Bd\parallel h\) with nonzero factor. Indeed \(Bd\in\operatorname{Ann}(E_9)\)
by grade two; physical 2 has \(c_2\ne0\) by origin nonduplication
and \(d_2=-c_2^2/2\ne0\). Thus \(Bd\ne0\) when \(H_4=0\).
Now \(BF_6\) is invariant of rank four, contains \(L_4\), and
contains its first genuine marks. In fact
\[
 BF_5=BF_6=L_5,\qquad \dim H_5=1,\qquad
 \dim H_4=f_4-3\in\{0,1\}.
\]
For the first equality, \(F_5\) contains \(F_4+CF_4\), whose weighted
image already contains \(L_4+C L_4=hP_3(c)\) of rank four; it lies
inside the rank-four \(BF_6\). Invariance of the four-dimensional
cyclic span \(hP_3(c)\) implies that \(h\) has exactly four distinct
active numerical labels: diagonal interpolation gives one independent
localized row at each active clock and none elsewhere. These are all
living labels, since \(Bd\) vanishes at the ghosts.

Call a living physical row a head if \(d_i\ne0\), dormant otherwise.
The head hull \(H(X)=\prod_{\lambda}(X-\lambda)\) is monic degree four,
taken over these four living head labels. No disjointness of numerical
head clocks and dormant clocks is required. Every \(F_6\) pure vanishes
on each living dormant by \(BF_6=L_5\). The consecutive actual clock
marks of \(d\) are independent on the four head labels, so
\[
      F_4=H_4+dP_2(c),\qquad
      F_5=H_5+dP_3(c),\qquad
      d^2-P(c)d\in H_4
\]
for a nonzero \(P\in P_2\): the square is a genuine product through
grade four. On each living head, \(d_i=P(c_i)\ne0\). In particular
\((P,H)=1\), even if the degree of \(P\) drops.
The four first pools \(\sum_{c_i=\lambda}b_id_i\) vanish by the paid
ordinary moments of \(d\) and Vandermonde separation. Thus on each
head label the ordinary head pool vanishes, and there are at least two
living head rows per label. The living dormant rows alone carry the
ordinary moments through degree eleven. They include the actual 0 and
1. With at most six distinct dormant labels, the polynomial
\(X(1-X)\prod_{\xi\notin\{0,1\}}(X-\xi)^2\) over their distinct
nonendpoint clocks would have degree at most ten, vanish on all
dormants, and have strictly positive integral. There are at least
seven distinct living dormant clocks. This argument makes no assertion
about the signs of individual weights or the interval containing any
clock.

## 2. A complete exit with no quartic ghost room or a literal axis

If \(H_4=0\), the identity \(d^2=P(c)d\) holds on **all actual rows**.
If instead \(H_4\) is a literal axis \(\mathbb R e_g\), the identity
holds at every physical row other than \(g\), and \(H_5=H_4\).
Clear the actual \(g\)-read of every input in this section by subtracting
its value times this genuinely grade-four \(e_g\).
With \(H_4=0\) there is no such correction.
The correction changes no scalar model, is supported at exactly that
row, and raises the grade to at most four or to the nominal larger
grade if there is one. In particular it never assumes this axis has
true grade two or three.

Write \(s=P(c)-d\), a genuine model \(P\) of grade at most two.
Call an uncorrected ghost mismatching if \(c_i s_i\ne0\).
At any such ghost \(d_i=0\), because \(d^2=P(c)d\) holds there.
All actual head reads of \(s\) are zero.
If the first nonzero read of the corrected \(X s\) were living,
its clock \(u\) would be nonzero and the corrected inputs \(X^j s\),
\(j=1,2,3\), would all be zero at all strict predecessors. The
correction at the literal axis, if any, is made separately for each
power. The three advances have grade at most six, so all their
pure errors vanish at this dormant receiver. This would give
\(J[X^jP](u)=0\) for \(j=1,2,3\), where \(J\) is primitive from zero.
Scaling \(X=ux\) gives three zero \(x\,dx\) moments of the nonzero
quadratic-or-lower \(P(ux)\); its positive Gram rules this out.
Such a first nonzero read exists: at least seven distinct living
dormant clocks cannot all be among the roots of \(XP\).
This disposes of zero mismatches, and with one mismatch the first
must occur at its actual ghost clock \(\rho\ne0\).

For one mismatch, the corrected \(Xs\) has strict advance zero
there. Without correction its grade after advance is four and
\(F_4=dP_2(c)\) is zero at that ghost. With the literal correction
its grade after advance is **five**, but
\(F_5=\mathbb R e_g+dP_3(c)\) still vanishes at this *different*
ghost. Thus the actual first primitive is \(J[XP](\rho)=0\).
The corrected inputs \(X(X-\rho)s\), \(X^2(X-\rho)s\) then
both vanish on all ghosts and at every head. Take the first living
dormant clock \(u\notin\{0,\rho\}\), which exists by the distinct
dormant count; it need not have \(P(u)\ne0\). Their strict advances
give
\[
        J[X(X-\rho)P](u)=J[X^2(X-\rho)P](u)=0.
\]
As in the [positive-quartic gate](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends),
scale \(X=ux\) and put \(a=\rho/u\ne0\). The three conditions
have the coefficient determinant
\[
             a^2(150a^4-420a^3+435a^2-200a+36)/43200.
\]
With \(Z=10a-7\), the quartic times 1800 is
\(27(Z^2-5)^2+2(9Z-13)^2+976>0\).
Hence \(P=0\), impossible. This exact test includes negative clocks
and \(u,\rho\) both exterior to the ordinary quadrature interval.

With a literal correction only zero or one mismatches were possible.
Without correction, two mismatches imply both actual ghost \(d\)
reads vanish; section 3 covers this, without distinct clocks.

## 3. Two silent ghosts, including a common numerical clock

In this section both actual ghost \(d\) reads are zero; \(H_4=0\)
is not needed. The head hull gives the exact direct sum
\[
                         P_5=P\,P_3\ \oplus\ H\,P_1 .
\]
Indeed the degrees give containment and dimensions four and two.
An equality \(Pq=Hr\) requires \(H\mid q\) by coprimeness, but
\(\deg q\le3<4\). This works without any degree-two or monicity
assumption on \(P\).

For \(K=Pq+Hr\) the numerical profile
\(q(c)(P(c)-d)+H(c)r(c)\) is an actual grade-five input with model \(K\).
It is separately zero on every head row and equals \(K(c_i)\) on
each dormant and each actual ghost. Write \(\rho,\sigma\) for the two
ghost clocks, possibly equal, and take
\[
                       K=X(X-\rho)^2(X-\sigma)^2 .
\]
At the first physical living dormant with nonzero clock \(u\), all
strict predecessors are separately zero in this input: earlier
dormants have clock zero, and each ghost is individually killed by
its factor. The grade-six advance pays \(JK(u)=0\). This contradicts
\[
        JK(u)=u^2\int_0^1 x(ux-\rho)^2(ux-\sigma)^2\,dx>0 .
\]
The fixed positive quadratic Gram works even with equal or zero
ghost clocks. Thus no merging of either physical ghost tap, nor any
hypothesis about the grade-five ghost-line clock action, is involved.

## 4. Remaining mixed quartic line: one clock and two literal rank-one cuts

Suppose none of the preceding exits applies and still \(\dim BF_4=3\),
\(Bd\ne0\). Necessarily \(f_4=4\), \(H_4=H_5=\mathbb R\chi\)
with both ghost coordinates nonzero. Its true \(C\)-mark lies in
\(H_5\), so the two ghost clocks agree, at \(\rho\).
Since \(F_6=F_5+CF_5=\mathbb R\chi+dP_4(c)\), its new ghost
direction is \(H(c)d\). Thus \(H(\rho)\ne0\) and the vectors
\(d_G,\chi_G\) on the *two actual ghost coordinates* are independent.
In particular the ghost clock is not a living head label.
If \(\rho=0\), the three uncorrected inputs \(X^j s\), \(1\le j\le3\),
clear both ghosts; the same first living dormant argument contradicts
their common positive Gram. If their defect amplitudes are equal,
then either both are zero (impossible by independence), or they
both fit \(P(\rho)\): otherwise \(d^2-P(c)d\) would be a nonzero
multiple of \(d_G\) in \(H_4\). Again the three inputs clear both
ghosts, a contradiction. Hence \(\rho\ne0\) and their amplitudes
are unequal. Also \(f_3=2\), \(F_3=dP_1(c)\):
\(BF_3=L_3\) because \(Bd,BCd\) are independent and paid,
and if \(f_3>2\) then \(\chi\in F_3\). Its product with
\(d\in F_2\) would be in \(H_5\), but is independent of \(\chi\)
on the two unequal amplitudes.

Here the living dormant census is exactly eight distinct singleton
clocks and the four head labels exactly four literal pairs.
To show this, use only the true living reverse \(T=B_L^{-1}A_{LL}^{\mathsf T}B_L\)
in decreasing physical order. It is strict with row clock \(y=1-c_L\).
There is no ordinary rooted-order assertion about it.
For scalar powers \(p\in P_4\), the actual backward residuals
\(bY^iA-bY^{i+1}/(i+1)\in L_{i+1}\) show the difference
\(Tp(y)-Jp(y)\) is supported at heads. For \(q\in P_2\),
the genuine \(hY^j A\in L_{j+3}\) show \(T(d_Lq(y))\)
is supported there as well. No lost ghost input occurs to either
row: both \(b\) and \(h\) are zero at both ghost coordinates.
Let \(a\ne0\) be the first nonzero reverse dormant clock.
The two true fits \(Y(P(1-Y)-d_L),Y^2(P(1-Y)-d_L)\)
at it have zero predecessor inputs and exact advances.
With \(P(1-Y)\) rescaled by a nonzero coefficient they force
\(Q_a(Y)=Y^2-6aY/5+3a^2/10\); at most linear degree is excluded
by the nonsingular two-moment Gram. At the next different nonzero
reverse dormant use \(Y(Y-a)(P(1-Y)-d_L)\). Its scalar primitive,
up to that same coefficient, is
\(Y^2(Y-a)^2(4Y-3a)/20\), so the next clock is \(3a/4\).
If there were exactly seven distinct dormant labels, the ordinary
eleven moments with actual endpoints force the seven-node Lobatto
grid, even if some numerical labels are repeated. Its interior
hull is the unique degree-five monic orthogonal polynomial
for \(X(1-X)\), using the degree-four moment tests. The
[exact Lobatto ratio gate](../erk12-eighteen-sole-ghost-seven-live-defect/README.md#3-the-exact-small-and-large-head-exits)
excludes two interior nodes in ratio 3/4. If one of the two
nonzero clocks is 1, the other would be 3/4 or 4/3. For the
interior hull \(D=[-1,20,-120,300,-330,132]\) in ascending
coefficients, \(4^5D(3/4)=-28\) and \(3^5D(4/3)=8925\), so
neither endpoint case is possible. Thus at least eight
distinct living dormants and at least eight living head rows use
all sixteen living slots. The head weights in each pair are
opposite. Each pair has identical actual \(E_6\) reads: its
opposite-weight contrast is proportional to a single localized
row of \(hP_3\subset\operatorname{Ann}(E_6)\).

Let \(u\ne0\) be the first forward physical living dormant other
than the origin. Both ghosts must precede it. If at most one did,
its individual tap into \(u\) would vanish from the true
\(A\chi\in F_5\); the initial masked primitives \(X^j s\),
\(j=1,2,3\), would give the positive Gram contradiction as before.
All four living head labels must also have a copy strictly preceding
\(u\). On its actual row the four advances \(A(dC^j),0\le j\le3\),
are zero because they lie in \(F_6\). If at most three head labels
were available, Vandermonde at those labels and \(\rho\) would
kill their grouped \(d\)-taps and the combined \(d\)-tap at the
two ghosts. The latter together with \(A\chi=0\) forces **both**
individual ghost taps zero by independence of \(d_G,\chi_G\).
The head amplitudes are uniform and nonzero at each label, so their
grouped scalar taps are also zero. Previous dormant clocks are zero,
forcing \(Ac=0\) at \(u\), contrary to \(u^2/2\).
At the first nonzero reverse dormant the same reasoning with
\(T(d_LY^j)\), \(0\le j\le2\), and no ghost input shows
all four distinct head labels already occurred in the true living
reverse.

These two causal ends locate every physical slot:
\[
 \begin{array}{c|c}
  1&\text{origin}\\
  2,\ldots,7&\text{one copy of each of the four heads, and both ghosts}\\
  8,\ldots,13&\text{six actual nonendpoint living dormants}\\
  14,\ldots,17&\text{the four other actual head copies}\\
  18&\text{terminal}.
 \end{array}
\]
No numerical position ordering of their clocks is used.
On the rectangular block of taps from rows \(2,\ldots,7\)
into \(8,\ldots,13\), the same four \(dC^j\) conditions and
\(A\chi=0\) hold on every receiver. The linear change from its
six taps to the four head \(d\)-taps, the summed ghost \(d\)-tap,
and the \(\chi\)-tap is invertible. The four Vandermonde
constraints on the five distinct clocks leave dimension one,
so this actual block has rank at most one; it has rank one
because the first dormant has \(Ac=u^2/2\ne0\).
Similarly the block from rows \(8,\ldots,13\) into \(14,\ldots,17\)
has rank one, by the \(3\times4\) Vandermonde from the living reverse
and the invertible living weight multipliers. The two blocks are
not zero and the two equal ghost clocks have not been merged.
These are necessary reductions, not exclusions of this last case.

The standalone exact Python and module-style Lean checks concern the
quadratic Gram and the quartic determinant and square decomposition,
not the rooted flags or a full nineteen-stage lower bound.

