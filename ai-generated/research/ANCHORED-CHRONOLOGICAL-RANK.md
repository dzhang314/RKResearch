# A sharper triangular rank estimate from one more coefficient

At a rank jump \(j\to j+1\), compress only the first \(N\le j+1\)
divided powers, keeping the next power available for the residuals.
The key is that both residuals lie in the **same** space. On an
interval of constant rank, the dimensions already paid before the
interval limit the number of new rows that can use the old prefix.

**Local lemma.** Over a field let \(h_0,\ldots,h_{N-1}\) be a basis,
\(X\) diagonal, \(B\) lower triangular, and \(\dim W\le g\). Assume
\[
 h_{i+1}-Bh_i,\ (i+1)h_{i+1}-Xh_i\in W\qquad(0\le i<N)
\]
for some additional vector \(h_N\), not required to be independent,
and suppose every vector in \(W\) has zero first entry.
Use \(\epsilon=0\) for arbitrary lower triangular \(B\), or \(\epsilon=1\)
if strictly lower triangular. For \(k\ge1\), the following widths
force \(g\ge k\):
\[
 N\ge\begin{cases}
 2k^2+k & \epsilon=0,\\
 2k^2-k+1 & \epsilon=1 .
 \end{cases}
\]
No restriction on the diagonal of a weak \(B\) or on the characteristic
is needed. Only \(N Bh_{N-1}-Xh_{N-1}\in W\) is used at the last index.
This argument uses one increasing family of row spaces for strict and
weak triangularity and works over the base field. The
[Lean verification](anchored-chronological-rank/REPLAY.md#counting-prefix-rank)
covers these local thresholds and their causal compression wrapper.
The [two-sided word stage bounds](anchored-chronological-rank/REPLAY.md#two-sided-rungekutta-stage-bounds)
and [rooted ERK surplus](anchored-chronological-rank/REPLAY.md#ordinary-rooted-erk-surplus)
are also checked. The repeated-clock refinement remains a written argument.

**Work with rows only.** Write \(P_a\) for rows supported on the
first \(a\) coordinates, numbered from zero. Let \(T h_0=0\),
\(T h_i=h_{i-1}\) for \(1\le i<N\). Use the following row spaces:
\[
 R\coloneqq(W+\langle h_0\rangle)^\perp,\qquad C\coloneqq RB,\qquad E\coloneqq C\cap W^\perp.
\]
The two residual identities give
\[
 \mu BT=\mu\quad(\mu\in R),\qquad
 (\lambda X)T=(\lambda T)X-\lambda\quad(\lambda\in E).         \tag{A}
\]
Indeed the first identity follows on the basis, including \(h_0\).
For the second, write \(\lambda=\mu B\), so \(\lambda T=\mu\).
The two sides agree on \(h_i\) since
\((\lambda X)T h_i=i\lambda h_i\) and
\(\mu X h_i=(i+1)\lambda h_i\); at \(i=N-1\) the latter is exactly
the last residual combination tested by \(\mu\).

**The row flag.** Suppose \(g<k\), set \(r=k-\epsilon\), and assume
\(N\ge\epsilon\) since smaller widths are trivial. For
\(\epsilon\le a\le N\) define
\[
 L_a\coloneqq\{\lambda\in P_{a-\epsilon}:\lambda T\in P_a\},\qquad
 d_a=\dim L_a.
\]
Let \(f_a\) be the dimension of \(L_a\) modulo \(E\), that is, the
dimension of its image in the row space modulo \(E\). Likewise let
\(\eta_a\) be the dimension of \(P_{a-\epsilon}\) modulo \(C\).
Both are nondecreasing. We count a third dimension
\[
 \kappa_a\coloneqq\dim(L_a\cap C)=\dim(P_a\cap R).
\]
Indeed right multiplication by \(B\) sends \(P_a\cap R\) into
\(L_a\cap C\) by triangularity and (A), and right multiplication by
\(T\) is its inverse there: for \(\lambda=\mu B\in L_a\cap C\)
with \(\mu\in R\), one has \(\mu=\lambda T\in P_a\).
Thus \(\kappa_a\) increases by at most one per cut. We have
\[
 \dim(L_a\cap C)\ge a-g-1,\qquad \eta_a\le r,\qquad
 f_a\le g+\eta_a\le 2k-1-\epsilon=:M.                           \tag{B}
\]
The first two bounds follow from the codimension of \(R\), at most
\(g+1\). The last follows from \(\dim C-\dim E\le g\).
For a nonempty \(P_{a-\epsilon}\), also \(\eta_a\ge1\): the first
coordinate row annihilates \(W\), but cannot belong to \(E\)
by the second identity in (A) at its first coordinate.

**A constant rank forces an inclusion.** Suppose \(a\le c\) and
\(f_a=f_c\). Put \(S=L_c\cap P_{a-\epsilon}\). Then
\[
                         L_c\subseteq P_a+ST.                \tag{C}
\]
Indeed every \(\lambda\in L_c\) can be changed by an element of
\(L_a\) to lie in \(E\). For this representative, (A) gives
\(\lambda X\in L_c\). In particular both
\[
                  U=P_{a-\epsilon}+L_c,\qquad V=P_a+ST
\]
are invariant under \(X\): for \(V\) take \(\lambda\in S\); the
change preserves \(S\) and affects \(\lambda T\) only by a row in
\(P_a\), while \((\lambda T)X=(\lambda X)T+\lambda\in V\).

Any space invariant under a diagonal matrix is closed under projection
onto a single clock \(t\): multiply by \((X-zI)/(t-z)\) successively
over the other distinct clocks \(z\). Thus to prove \(U\subseteq V\)
it suffices to consider \(u\in U\) supported on one clock \(t\).
Write \(u=\lambda+y\), with \(\lambda\in L_c\cap E\) and
\(y\in P_{a-\epsilon}\). Then \(\lambda(X-tI)\in S\), hence
\[
        \lambda(X-tI)T=(\lambda T)(X-tI)-\lambda\in V.
\]
Projection to clock \(t\) gives minus the projection of \(\lambda\)
in \(V\), and the projection of \(y\) is already in \(P_a\).
This proves (C), without extending the field or separating repeated
coordinates.

**Cost of a constant rank.** Write \(s=\dim S\). The image of
\(ST\) modulo \(P_a\) has dimension \(s-d_a\), since the kernel
on \(S\) is precisely \(L_a\). From (C) and
\(\dim(L_c\cap P_a)\le s+\epsilon\), we get
\[
                        d_c-2s+d_a\le\epsilon.
\]
Also \(S\subseteq L_a+E\), and both \(S\) and \(L_a\) are supported
on \(P_{a-\epsilon}\). Thus \(S\subseteq L_a+(P_{a-\epsilon}\cap C)\), giving
\[
 s-d_a\le\dim(P_{a-\epsilon}\cap C)-\dim(L_a\cap C)
      \le r-\eta_a .
\]

There is a second bound on \(s-d_a\). Now take \(a\) to be the **first**
cut of a positive level \(f_a=i\), so \(a>\epsilon\). Write
\(b=a-\epsilon\). The first coordinate row belongs to
\(P_b\cap W^\perp\) but not to \(E\). Consequently
\[
 \dim(S\cap E)+1\le\dim(P_b\cap W^\perp)
       \le\dim(P_b\cap R)+1=\kappa_b+1 .
\]
The middle inequality costs only the one test against \(h_0\).
This is where using the same \(W\) for both residuals matters.
Since \(L_a\subseteq S\subseteq L_a+E\), their images modulo \(E\)
coincide, and \(L_b\subseteq L_a\). Hence
\[
 s-d_a=\dim(S\cap E)-\dim(L_a\cap E)
      \le\kappa_b-\dim(L_b\cap E)\le f_b\le i-\epsilon .
\]
The last inequality uses the preceding cut in the strict case;
in the weak case it is equality. Put
\(u_i=\min(i-\epsilon,r-1,M-i)\). By (B),
\(\eta_a\ge\max(1,i-k+1)\), hence \(s-d_a\le u_i\).
Since \(E\subseteq C\), the images of \(L_a\) and \(L_c\) modulo
\(C\) coincide as well. Thus \(d_a-\kappa_a=d_c-\kappa_c\) and
\[
 \kappa_c-\kappa_a=d_c-d_a=(d_c-s)+(s-d_a)
      \le 2u_i+\epsilon.                                      \tag{D}
\]

**Sum the ranks.** At level zero, \(L_c\subseteq E\) makes \(L_c\)
invariant under \(X\) by (A). Its projection to any single clock is
zero by (A) restricted to that clock, so \(L_c=0\) and \(\kappa_c=0\).
This level occurs since \(L_\epsilon=0\).

Apply (D) to the first and last cuts of each positive level.
Each strict increase of \(f\) costs at most one in \(\kappa\);
there are at most \(M\) such increases. Including skipped levels at
their nonnegative upper costs gives
\[
 N-k\le\dim R=\kappa_N\le M+\sum_{i=1}^{M}(2u_i+\epsilon)
       =(1+\epsilon)M+2r(r-1).
\]
Indeed for \(1\le h\le r-1\) the indices with \(u_i\ge h\)
range from \(h+\epsilon\) through \(M-h\), a total of
\(2r-2h\). Thus \(\sum_i u_i=r(r-1)\), also when \(r\le1\)
and the sum is zero. Substituting \(r=k-\epsilon\) and
\(M=2k-1-\epsilon\) proves both thresholds.

The [preceding row-flag bound](https://github.com/dzhang314/RKResearch/blob/e9cdda4c0f1e87fe60291b05011fd9635bf82d78/ai-generated/research/ANCHORED-CHRONOLOGICAL-RANK.md)
counted the cut lengths rather than the growth of \(\kappa\).

[Application to Runge–Kutta stage bounds](DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends).

### How much can repeated clocks cost?

One of the two copies of \(u_i\) in (D) can be dropped if each interval of constant
rank uses distinct clocks. More generally, only **disjoint pairs of
equal clocks** can contribute to its second charge. Write \(m_t\)
for the multiplicity of clock \(t\) among the \(N\) retained rows
*excluding row zero*. Under the same hypotheses, if \(g<k\), then
\[
 N\le k^2+2k-1-\epsilon+\sum_t\lfloor m_t/2\rfloor.    \tag{E}
\]
As before this is a written argument, with no assertion of Lean verification.

Consider a positive level with first and last cuts \(a,c\). Let
\(I=[a,c)\) and \(B_I=B[I,I]\). We claim
\[
 V|_I\subseteq\ker(\cdot B_I).
\]
Indeed \(P_aB\subseteq P_{a-\epsilon}\). For \(s'\in S\) choose
\(\nu\in L_a\) with \(s'-\nu\in E\). Since \(\lambda TB=\lambda\)
on \(C\) by (A), \(s'TB=s'-\nu+\nu TB\in P_{a-\epsilon}\).
Every row of \(V=P_a+ST\) is supported on \(P_c\), so the claim follows
by lower triangularity.

Fix a clock \(t\), and let \(F_t\) be the coordinate row space on its
fiber within \(I\). For \(u\in U\) supported on clock \(t\), take
the representative \(u=\lambda+y\) from (C), and set \(\mu=\lambda T\).
Both \(\lambda\) and \(\lambda(X-tI_N)T\) lie in \(V\), hence
\(\mu(X-tI_N)\in V\) by (A). Projecting onto every clock other
than \(t\) shows that the off-\(t\) part of \(\mu\) belongs to
\(V\). As \(\mu B=\lambda\), the preceding kernel claim gives
\[
 u|_I=(\mu_t|_I)B_I,
\]
where \(\mu_t\) is the projection onto clock \(t\).
Thus the \(t\)-part of \(U|_I\) is contained in both the kernel
and the image of the map \(F_t\to K^I,\ v\mapsto vB_I\).
Its dimension is at most \(\lfloor\dim F_t/2\rfloor\) by rank-nullity.
Here \(U\) and \(V\) are the clock-invariant spaces in (C); the argument
does not assume that \(B_I\) itself preserves clock fibers.

Consequently \(d_c-s\le\epsilon+\sum_t\lfloor\dim F_t/2\rfloor\):
restricting to \(I\) loses at most the skipped coordinate beyond \(S\).
In (D) use this for \(d_c-s\), retaining \(s-d_a\le u_i\).
The intervals of positive levels are disjoint, and none contains
row zero, so the pair counts sum to at most \(\sum_t\lfloor m_t/2\rfloor\).
The remaining budget is
\[
 k+(1+\epsilon)M+\sum_{i=1}^M u_i=k+(1+\epsilon)M+r(r-1)=k^2+2k-1-\epsilon.
\]
This proves (E).

**Application to stage counts.** For the two-sided word bound, let
\(n_t\) be the multiplicity of an original stage clock \(t\) in the
field used for the proof (for a ring, the chosen residue field).
Reversing clocks preserves these multiplicities. The isolated virtual
coordinate is always the first retained row. Every other retained row
is physical, and on any one fiber the restricted columns \(h_i\)
belong to the span of \(h_0\) and \(W\) restricted there: use the clock
recursion and invert the positive integers below \(N\), units because
\(p!\) is a unit. The columns form a basis, so any retained fiber has
size at most \(1+g\le k\) under the contradiction hypothesis.

Thus the first eligible grade for each \(k\) may be lowered to the
minimum of the earlier threshold and
\[
 k^2+2k-\epsilon+
 \sum_t\min\{\lfloor n_t/2\rfloor,\lfloor k/2\rfloor\}.      \tag{F}
\]
The first thresholds at \(k=1\) are unchanged, as is \(d_2=6\) for ERK.
The same central dimension count and the same single rooted ERK surplus apply.
If the number of stages beyond first occurrences is \(o(p)\),
or just the number of *distinct values occurring more than once* is
\(o(\sqrt p)\), the summand total in (F) is \(o(p)\) uniformly for
\(k=O(\sqrt p)\). Summing the layers through
\(k\le\lfloor\sqrt{p/2}\rfloor\), with negative summands replaced by
zero, gives
\[
 \liminf_{p\to\infty}s/p^{3/2}\ge \sqrt2/3.
\]
Indeed the positive-part sum differs from
\(\sum_{k\le\sqrt{p/2}}(p-2k^2)\) by at most \(o(p^{3/2})\).
For example, at order 256 with distinct physical clocks the resulting
lower bounds are 1,709 DIRK and 1,731 ERK stages from the linear tests,
or 1,732 ERK stages with full rooted order. These figures and the leading
coefficient above are conditional; the unconditional bounds are unchanged.

### Quantitative asymptotic tradeoff for repeated abscissae

The preceding estimate gives a structural necessary condition for
a family approaching the unrestricted leading lower coefficient
\(1/3\). It is not necessary to assume all abscissae distinct.

For each tableau, let
\[
 P\coloneqq\sum_t\lfloor n_t/2\rfloor,\qquad
 M\coloneqq\#\{t:n_t\ge2\}.
\]
Thus \(P\) counts disjoint pairs of equal abscissae and \(M\)
counts the distinct repeated abscissae. Suppose along a sequence
of orders tending to infinity,
\(P/p\to\rho\) and \(M/\sqrt p\to\eta\), allowing either
limit to be infinite. For ERK and DIRK alike,
\[
 \liminf\frac{s}{p^{3/2}}\ge
 \int_0^\infty
 \max\{0,1-4u^2,1-2u^2-2\rho,1-2u^2-\eta u\}\,du .
\]
An infinite parameter means its corresponding term is omitted.
This follows directly from (F): the pair sum is at most
\(\min(P,M\lfloor k/2\rfloor)\). In the two-sided count, replace
the eligible grade by the minimum of the unrestricted
\(2k^2+O(k)\) and \(k^2+\min(P,M\lfloor k/2\rfloor)+O(k)\).
Divide the positive-part charges by \(p\) and set
\(u=k/\sqrt p\). Only \(O(\sqrt p)\) charges are nonzero,
and the terms of order \(k\) contribute \(O(p)\) in total.
The Riemann sum gives precisely the displayed integral.
The small fixed thresholds do not alter the leading term.

The pair-count-only bound integrates explicitly to
\[
 \liminf\frac{s}{p^{3/2}}\ge
 \begin{cases}
 \dfrac43\bigl(\rho^{3/2}+(1/2-\rho)^{3/2}\bigr),
       &0\le\rho\le1/4,\\
 1/3,&\rho\ge1/4.
 \end{cases}
\]
Indeed the two positive quadratics cross at \(u=\sqrt\rho\);
when \(\rho<1/4\), integrate the first up to this point and
the second up to \(\sqrt{1/2-\rho}\). The first expression
is strictly greater than \(1/3\) for \(\rho<1/4\), by strict
convexity. Similarly the abscissa-count term strictly improves
\(1/3\) whenever \(\eta<1\): it is positive and above
\(1-4u^2\) on an interval immediately before \(u=1/2\).

In particular, for a family satisfying
\(s\le(1/3+o(1))p^{3/2}\), necessarily
\[
 P\ge(1/4-o(1))p,\qquad M\ge(1-o(1))\sqrt p .
\]
If either inequality fails along a subsequence, take a further
subsequence on which the corresponding normalized count has
a finite limit strictly below the threshold, and use the
corresponding one-parameter bound. Thus neither a paucity of
repeated abscissae nor concentrating all repetitions into
a bounded number of abscissae can approach the existing
unrestricted lower coefficient. These are necessary conditions,
not assertions that the leading lower coefficient is attained.
The argument is over the field used in the chronological
rank proof; for rings the multiplicities are those after
reduction to a maximal residue field. It is a written
consequence of (F), whose repeated-clock refinement is not
yet Lean-certified.


### A truncated multiplicity condition for near-minimal families

The two scalar requirements on \(P\) and \(M\) can be strengthened
to a joint condition on the multiplicity distribution. Define

\[
 \Gamma_p\coloneqq\frac1p\sum_t
     \min\{\lfloor n_t/2\rfloor,\lfloor\sqrt p/4\rfloor\}.
\]

If \(\Gamma_p\to\gamma\) along a sequence of tableaux with orders
tending to infinity, the repeated-clock estimate (F) gives

\[
 \liminf s/p^{3/2}\ \ge\ \frac13+
 \begin{cases}
 \frac1{12}-\gamma+\frac43\gamma^{3/2},&0\le\gamma\le1/4,\\
 0,&\gamma\ge1/4.
 \end{cases}
\]

For every \(k\le\lfloor\sqrt p/2\rfloor\), the additional pair
charge in (F) is at most \(p\Gamma_p\). Relative to the
unconditional layer, the improvement at this index is at least
\((2k^2-2p\Gamma_p-O(k))_+\) while \(k/\sqrt p<1/2\).
The \(O(k)\) terms and rounding cost \(O(p)\) in the sum.
Integrating \(2(u^2-\gamma)_+\) on \([0,1/2]\) gives the claim;
outside this interval we only use the unconditional count.
This proves, in particular, the necessary condition

\[
 \sum_t\min\{\lfloor n_t/2\rfloor,\lfloor\sqrt p/4\rfloor\}
                  \ \ge\ (1/4-o(1))p
\]

for any family with \(s\le(1/3+o(1))p^{3/2}\). It implies both
earlier necessary conditions, but also forbids a family in which
the repeated labels and the repeated stages are concentrated
in different multiplicity ranges. For instance, one clock
of multiplicity \(p\) together with \(\lceil\sqrt p\rceil\)
clocks of multiplicity two satisfies the two earlier numerical
requirements but has \(\Gamma_p=o(1)\), and hence leading
stage cost at least \(5/12\), not \(1/3\).
The statement is conditional on the multiplicities in the
field of the rank argument, not an unrestricted bound or an
existence claim for such a distribution.

### Vanishing diagonal entries pay for the weak plateaus

In the weak case, let \\(z\\) count the zero diagonal entries of
\\(B\\) other than the leading anchor. The kernel and image inclusions
just proved give a second threshold: \\(N\\ge3k+z\\) forces
\\(g\\ge k\\). Indeed on a positive plateau, restriction of
\\(V=P_a+ST\\) to \\(I=[a,c)\\) has kernel \\(P_a\\), so its image
has dimension \\(s-d_a\\), where \\(s=\\dim S\\). Restriction of
\\(L_c\\) has kernel \\(S\\), and its image belongs to
\\(U|_I\\), which the preceding fiber argument puts in both the
kernel and image of right multiplication by \\(B_I\\). Thus, with
\\(D_I\\) denoting that multiplication,
\\[
 d_c-d_a=(d_c-s)+(s-d_a)
 \\le \\dim(\\ker D_I\\cap\\operatorname{im}D_I)+\\dim\\ker D_I
 =\\dim\\ker D_I^2\\le z_I .
\\]
The equality is rank-nullity on \\(D_I:\\ker D_I^2\\to
\\ker D_I\\cap\\operatorname{im}D_I\\). The final bound follows by
taking the triangular minor of \\(B_I^2\\) on the nonzero diagonal
positions. The intervals are disjoint and do not contain the anchor.
Add at most \\(2k-1\\) unit charges from strict increases in \\(f\\)
and use (D) to identify the plateau changes in \\(\\kappa\\). If
\\(g<k\\), this gives \\(N-k\\le\\kappa_N\\le2k-1+z\\).
This refinement is a written argument.

## A rank bound on taps from dirty to clean stages

For an explicit tableau, let \\(F_h\\) be the span of differences of
normalized Butcher weight vectors of the same order, through order
\\(h+1\\). Fix \\(\mathbf w\in F_g\\), where \\(g<h\\), and call a stage
clean if \\(w_i=0\\). Let \\(m\\) count the distinct abscissae of the
remaining, dirty stages, and let \\(n\\) count distinct nonzero clean
abscissae. An abscissa can occur in both sets.

Suppose \\(F_h\\) vanishes on the clean stages and \\(w_i\\) is constant
among the dirty stages at any one abscissa. Form the matrix \\(T\\) with
one row per clean recipient and one column per dirty abscissa; sum the
taps from that abscissa's dirty stages in each entry. Over any field
in which \\(1,\ldots,h\\) are nonzero,
\\[
 \min(n,\lfloor h/2\rfloor)\le \operatorname{rank} T
 \le m-\min(m,h-g).
\\]
For the upper bound, \\(AC^k\mathbf w\in F_h\\) for \\(k<h-g\\). Its
clean coordinates vanish, so \\(T\\) kills the corresponding
Vandermonde columns scaled by the nonzero dirty amplitudes.

For the lower bound, write \\(a_1,a_2,\ldots\\) for the distinct nonzero
clean abscissae in order of first appearance among the clean stages.
For each \\(j\le\min(n,\lfloor h/2\rfloor)\\), use the polynomial
\\begin{equation}
 H_j(X)\coloneqq X^2\prod_{k<j}(X-a_k)^2.
\\end{equation}
The genuine defect \\(A H'_j(\mathbf c)-H_j(\mathbf c)\\) lies in
\\(F_h\\); here polynomials are evaluated coordinatewise. This follows
on monomials from the normalized unary bush minus the normalized
next bush. At the first clean stage at \\(a_i\\), for \\(i\le j\\),
every preceding clean abscissa is a root of \\(H'_j\\). The tap sum
therefore uses only dirty inputs and equals \\(H_j(a_i)\\). These
reads form a lower triangular matrix with nonzero diagonal.

**Consequence for ordinary order.** Suppose the method has order
\\(p\\), \\(h\ge 2g\\), \\(h-g+1\le m\le p-g\\), and
\\(\dim F_h\le h-g+1\\). The independent vectors \\(C^k\mathbf w\\)
for \\(0\le k\le h-g\\) span \\(F_h\\). This gives vanishing at clean
stages, and expressing \\(\mathbf w^{\odot2}\in F_h\\) in this basis
gives the shared dirty amplitude at each label. The output conditions
\\(\mathbf b^\mathsf{T}C^k\mathbf w=0\\), for \\(0\le k<m\\), force
zero total weight on the dirty stages at each label. All quadrature
moments thus come from clean stages.

With \\(r=\lfloor p/2\rfloor\\), the shifted moment matrix
\\((1/(i+j+2))_{0\le i,j<r}\\) is a nonsingular Cauchy matrix.
Its factorization through the nonzero clean abscissae gives \\(n\ge r\\).
The inverses used here exist because the tall-tree condition makes
\\(p!\\) a unit. The rank bounds above now give
\\[
                    m\ge h-g+\lfloor h/2\rfloor.
\\]
For \\(g=2,h=4\\), take \\(\mathbf w=A\mathbf c-\mathbf c^{\odot2}/2\\).
An order-five or higher ERK tableau with three dirty abscissae
therefore has \\(\dim F_4\ge4\\), over every field admitting the
stated order. This excludes a rank case at every width, not a whole
stage count. The shared [Lean rank lemma](../lean/RKCert/ReviewedNative/CleanDirtyHermiteRank.lean)
checks on 4.34.1 and 4.36.0 with the primitive membership supplied as an input.
The same module now also checks the three-dirty-abscissa consequence,
using the paid incoming Hermite bound on the saturated clock band.
The general clean-clock estimate above is stated as a written argument.
